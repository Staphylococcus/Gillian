open Gil_syntax
open Utils
module C = Config.Verification
module Parser = Gil_parsing.Make (Annot.Basic)

(* Use the real symbolic interpreter with a resource-free heap. *)
module Memory = struct
  include Engine.SMemory.Dummy

  let is_action_total action arity = action = "probe" && arity = 0
  let mem_constraints _ = []
  let get_print_info variables _ = (variables, Containers.SS.empty)

  let substitution_in_place ~pfs:_ ~gamma:_ _ heap =
    [ (heap, Expr.Set.empty, []) ]

  let assertions ?to_keep:_ _ = []
  let lvars _ = Containers.SS.empty
  let alocs _ = Containers.SS.empty
  let clean_up ?keep:_ _ = (Expr.Set.empty, Expr.Set.empty)
  let sure_is_nonempty _ = false
end

module State = Engine.SState.Make (Memory)

(* Inject only at the two boundaries where valid source cannot force an
   unexplained loss or deterministically exhaust a required query. *)
module PState = struct
  include Engine.PState.Make (State)

  let fault : (int * [ `Empty | `Budget | `Unsupported ]) option ref = ref None

  let matches ?on_model state subst mp kind =
    match !fault with
    | Some (0, `Empty) ->
        fault := None;
        None
    | Some (0, `Budget) ->
        fault := None;
        raise Smt.SMT_unknown
    | Some (0, `Unsupported) ->
        fault := None;
        Engine.Totality.unsupported "unresolved proof obligation"
    | f ->
        Option.iter (fun (n, event) -> fault := Some (n - 1, event)) f;
        matches ?on_model state subst mp kind

  let simplification_fault :
      [ `Normalization | `Final | `Budget | `Action ] option ref =
    ref None

  let simplify ?save ?kill_new_lvars ?matching state =
    let subst, states = simplify ?save ?kill_new_lvars ?matching state in
    match (!simplification_fault, matching) with
    | Some `Action, _ when save = Some true && kill_new_lvars = Some true ->
        simplification_fault := None;
        (subst, [])
    | Some `Budget, Some true ->
        simplification_fault := None;
        raise Smt.SMT_unknown
    | (Some `Normalization, Some true | Some `Final, None)
      when matching = Some true
           || Option.is_some
                (Engine.SStore.get (get_store state) Names.return_variable) ->
        simplification_fault := None;
        (subst, [])
    | _ -> (subst, states)
end

module PC = ParserAndCompiler.Dummy

module V =
  Engine.Verifier.Make (State) (PState) (PC) (Engine.External.Dummy (PC.Annot))

let program text =
  let parsed = Result.get_ok (Parser.parse_eprog_from_string text) in
  Result.get_ok (Parser.eprog_to_prog ~other_imports:[] parsed.labeled_prog)

let with_total ?(lemmas = []) procs f =
  let total, selection = (!C.total, !C.things_to_verify) in
  let ps, ls = (!C.procs_to_verify, !C.lemmas_to_verify) in
  let dir, mode = (Config.results_dir (), !Config.current_exec_mode) in
  Closed_entry.with_temp_directory @@ fun root ->
  Fun.protect ~finally:(fun () ->
      V.reset ();
      PState.fault := None;
      PState.simplification_fault := None;
      C.total := total;
      C.things_to_verify := selection;
      C.procs_to_verify := ps;
      C.lemmas_to_verify := ls;
      Config.current_exec_mode := mode;
      Config.set_result_dir dir)
  @@ fun () ->
  Config.set_result_dir (Filename.concat root "results");
  Config.current_exec_mode := Verification;
  C.total := true;
  C.things_to_verify := Specific;
  C.procs_to_verify := procs;
  C.lemmas_to_verify := lemmas;
  f ()

let answer =
  {|
spec answer()
[[ emp ]] [[ (ret == 0i) ]] normal
proc answer() { ret := 0i; return };
|}

let missing lemma () =
  let procs, lemmas =
    if lemma then ([ "answer" ], [ "absent" ]) else ([ "answer"; "absent" ], [])
  in
  with_total ~lemmas procs @@ fun () ->
  let prog = Engine.LogicPreprocessing.preprocess (program answer) true in
  let result =
    Gillian_result.try_ @@ fun () ->
    Prog_env.using_prog prog @@ fun () ->
    V.verify_prog ~init_data:() prog false None
  in
  match result with
  | Error (OperationError msg) ->
      Alcotest.(check bool)
        "name the missing target" true
        (String.ends_with ~suffix:"absent." msg)
  | Ok () -> Alcotest.fail "total verification silently dropped absent"
  | Error error -> Alcotest.failf "%a" Gillian_result.Error.pp error

module Cases = Engine.Total_cases

let run ?(unfold = true) prog =
  let cases = Cases.create prog in
  let result =
    Gillian_result.try_ @@ fun () ->
    let prog = Engine.LogicPreprocessing.preprocess ~cases prog unfold in
    Prog_env.using_prog prog @@ fun () ->
    V.verify_prog ~cases ~init_data:() prog false None
  in
  (Cases.slots cases, result)

let expect_success result =
  match result with
  | Ok () -> ()
  | Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e

let split () =
  with_total [ "answer" ] @@ fun () ->
  let prog =
    program
      {|
pure pred Choice(n : Int) : (n == 0i), (n == 1i);
spec answer(n)
[[ (n == #n) * Choice(#n) ]] [[ (ret == 0i) ]] normal;
[[ (n == #n) * (#n == 2i) ]] [[ (ret == 0i) ]] normal
proc answer(n) { ret := 0i; return };
|}
  in
  let slots, result = run prog in
  expect_success result;
  Alcotest.(check (list (pair int int)))
    "two tests from the first original case"
    [ (0, 2); (1, 1) ]
    (List.map
       (fun (s : Cases.slot) -> (s.identity.index, List.length s.checks))
       slots)

let skipped () =
  with_total [ "answer" ] @@ fun () ->
  let prog =
    program
      {|
spec answer()
[[ emp ]] [[ (ret == 0i) ]] normal;
trusted [[ emp ]] [[ (ret == 0i) ]] normal;
[[ emp ]] [[ (ret == 0i) ]] normal
proc answer() { ret := 0i; return };
|}
  in
  let slots, result = run prog in
  Alcotest.(check bool)
    "totality still rejects unchecked support" true (Result.is_error result);
  (match List.map Cases.verdict slots with
  | [ _; Unknown why; _ ] when why <> "" -> ()
  | _ -> Alcotest.fail "skipped case lacks a reason");
  Alcotest.(check (list (pair int bool)))
    "preserve indexes even on rejection"
    [ (0, false); (1, true); (2, false) ]
    (List.map (fun (s : Cases.slot) -> (s.identity.index, s.skipped)) slots)

let lemma_cases unfold =
  with_total ~lemmas:[ "claim" ] [ "answer" ] @@ fun () ->
  let prog =
    program
      (answer
     ^ {|
lemma claim(n)
[[ types(#n : Int) ]]
[[ (#n == #n) ]]
[* *]
|})
  in
  (* GIL accepts a single lemma case in source. Supply two originals directly. *)
  let lemma = Prog.get_lemma_exn prog "claim" in
  let good = List.hd lemma.lemma_specs in
  let bad =
    {
      good with
      Lemma.lemma_concs =
        [
          ( [ Asrt.Pure (Expr.BinOp (Expr.LVar "#n", ILessThan, Expr.int 10)) ],
            None );
        ];
    }
  in
  Hashtbl.replace prog.lemmas "claim" { lemma with lemma_specs = [ good; bad ] };
  let slots, result = run ~unfold prog in
  (match result with
  | Error (AnalysisFailures [ _ ]) -> ()
  | Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
  | Ok () -> Alcotest.fail "bad lemma succeeded");
  match slots with
  | [
   {
     identity = { kind = Procedure; name = "answer"; index = 0 };
     checks = [ { result = Some (Ok ()); _ } ];
     _;
   };
   {
     identity = { kind = Lemma; name = "claim"; index = 0 };
     checks = [ { result = Some (Ok ()); _ } ];
     _;
   };
   {
     identity = { kind = Lemma; name = "claim"; index = 1 };
     checks =
       [
         {
           result = Some (Error (AnalysisFailures [ diagnostic ]));
           outcomes;
           _;
         };
       ];
     _;
   };
  ] -> (
      match outcomes with
      | [ Failed { diagnostic = d; model = Some _ } ] when d = diagnostic -> ()
      | _ -> Alcotest.fail "missing diagnostic or associated countermodel")
  | _ -> Alcotest.fail "case results changed with execution order"

let contradiction unfold () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run ~unfold
      (program
         {|
spec answer()
[[ emp ]] [[ (ret == 0i) ]] normal;
[[ (0i == 1i) ]] [[ (ret == 1i) ]] normal;
[[ emp ]] [[ (ret == 0i) ]] normal
proc answer() { ret := 0i; return };
|})
  in
  expect_success result;
  match List.map Cases.verdict slots with
  | [ Proved; Vacuously_proved why; Proved ] when why <> "" -> ()
  | _ ->
      Alcotest.fail
        "lost a feasible sibling or treated contradiction as an error"

let support pre () =
  with_total [ "helper"; "caller"; "a_independent" ] @@ fun () ->
  (* Schedule the independent proof after the rejected caller. *)
  let previous = !C.proof_dependencies in
  Fun.protect ~finally:(fun () -> C.proof_dependencies := previous) @@ fun () ->
  C.proof_dependencies := [ ("a_independent", "caller") ];
  let slots, result =
    run
      (program
         (Fmt.str
            {|
spec helper()
[[ %s ]] [[ (ret == 1i) ]] normal
proc helper() { ret := 0i; return };
spec caller()
[[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { ret := "helper"(); return };
spec a_independent()
[[ emp ]] [[ (ret == 0i) ]] normal
proc a_independent() { ret := 0i; return };
|}
            pre))
  in
  Alcotest.(check bool) "reject unsupported call" true (Result.is_error result);
  match List.map Cases.verdict slots with
  | [ Proved; Unknown why; Unproved _ ] when why <> "" && pre = "emp" -> ()
  | [ Proved; Unknown why; Vacuously_proved _ ] when why <> "" && pre <> "emp"
    -> ()
  | _ -> Alcotest.fail "unsupported call or unrelated proof misclassified"

let imported_predicate_clauses () =
  with_total [ "answer" ] @@ fun () ->
  Closed_entry.with_temp_directory @@ fun root ->
  let check file clauses expected =
    let path = Filename.concat root file in
    Closed_entry.write_file path clauses;
    let prog = program (Fmt.str "import verify %S;\n%s" path answer) in
    let names (p : Pred.t) =
      List.concat_map (fun (_, a) -> Containers.SS.elements (Asrt.pvars a))
        p.pred_definitions
    in
    Alcotest.(check (list (list string))) "all clauses in source order"
      expected (List.map names (Hashtbl.find_all prog.preds "P"));
    (* Check visibility at the linking boundary, before PRE validation. *)
    Alcotest.check_raises "the predicate checker sees the free variable"
      (Failure "Undefined variable x in the definition of predicate P.")
      (fun () -> Pred.check_pvars prog.preds)
  in
  check "first.gil" "pred P(): (x == 1i); pred P(): emp;" [ [ "x" ]; [] ];
  check "last.gil" "pred P(): emp; pred P(): (x == 1i);" [ []; [ "x" ] ]

let sibling_source_order () =
  with_total [ "answer" ] @@ fun () ->
  Closed_entry.with_temp_directory @@ fun root ->
  let values (p : Pred.t) =
    List.map
      (fun (_, a) ->
        match List.find_opt (function Asrt.Pure _ -> true | _ -> false) a with
        | Some (Pure (BinOp (PVar _, Equal, Lit (Int i)))) -> Z.to_int i
        | _ -> Alcotest.fail "missing predicate alternative")
      p.pred_definitions
  in
  let check source expected =
    let path = Filename.concat root "local.gil" in
    Closed_entry.write_file path source;
    let parsed = Result.get_ok (Parser.parse_eprog_from_file path) in
    let file =
      Result.get_ok (Parser.eprog_to_prog ~other_imports:[] parsed.labeled_prog)
    in
    List.iter
      (fun (kind, prog) ->
        Alcotest.(check (list int)) (kind ^ " before joining") expected
          (Hashtbl.find_all prog.Prog.preds "P" |> List.concat_map values);
        let joined = Engine.LogicPreprocessing.preprocess prog false in
        Alcotest.(check (list int)) (kind ^ " after joining") expected
          (values (Prog.get_pred_exn joined "P")))
      [ ("file", file); ("string", program source) ]
  in
  let a = "pred P(x): (x == 0i), (x == 1i);\n" in
  let b = "pred P(y): (y == 2i);\n" in
  check (a ^ b ^ answer) [ 0; 1; 2 ];
  check (b ^ a ^ answer) [ 2; 0; 1 ]

let direct_sibling_proofs () =
  let a = "pred P(x): (x == 1i);\n" and b = "pred P(y): (y == 0i);\n" in
  let verify clauses claim =
    with_total [ "answer" ] @@ fun () ->
    Closed_entry.with_temp_directory @@ fun root ->
    let path = Filename.concat root "library.gil" in
    Closed_entry.write_file path clauses;
    let prog =
      program (Fmt.str {|
import verify %S;
spec answer(x) [[ P(x) ]] [[ (ret == %s) ]] normal
proc answer(x) { unfold P(x); ret := x; return };
|} path claim)
    in
    let result =
      Gillian_result.try_ @@ fun () ->
      Prog_env.using_prog prog @@ fun () ->
      V.verify_prog ~init_data:() prog false None
    in
    match (claim, result) with
    | "x", Ok () -> ()
    | "x", Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
    | _, Error (AnalysisFailures [ diagnostic ]) ->
        Alcotest.(check string) "both alternatives contribute"
          "Couldn't satisfy postcondition" diagnostic.msg
    | _, Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
    | _, Ok () -> Alcotest.failf "falsely proved ret == %s" claim
  in
  List.iter
    (fun clauses -> List.iter (verify clauses) [ "0i"; "1i"; "x" ])
    [ a ^ b; b ^ a ]

let direct_sibling_plans () =
  with_total [ "answer" ] @@ fun () ->
  let a = "pure pred P(x): (x == 1i);" and b = "nounfold pred P(y): (y == 0i);" in
  let plans prog = Result.get_ok (Engine.MP.init_preds prog.Prog.preds) in
  let check table =
    let p = (Engine.MP.get_pred_def table "P").pred in
    Alcotest.(check bool) "keep nounfold" true p.pred_nounfold;
    Alcotest.(check bool) "require unanimous purity" false p.pred_pure;
    Alcotest.(check int) "one plan covers both clauses" 2
      (List.length p.pred_definitions)
  in
  List.iter
    (fun (first, last) ->
      let prog = program (first ^ last ^ answer) in
      check (plans prog);
      List.iter
        (fun preds_tbl ->
          let planned = Engine.MP.init_prog ?preds_tbl prog in
          check planned.preds;
          Alcotest.(check int) "runtime sees the same alternatives" 2
            (List.length (Prog.get_pred_exn planned.prog "P").pred_definitions))
        [ None; Some (plans (program first)) ];
      Alcotest.(check int) "preserve caller's raw table" 2
        (List.length (Hashtbl.find_all prog.preds "P")))
    [ (a, b); (b, a) ]

let undeclared_input () =
  with_total [ "answer" ] @@ fun () ->
  let prog =
    program
      {|
spec answer()
[[ (x == 1i) ]] [[ (ret == 1i) ]] normal
proc answer() { ret := x; return };
|}
  in
  (* Deliberately bypass both the CLI and logic preprocessing. *)
  let result =
    Gillian_result.try_ @@ fun () ->
    Prog_env.using_prog prog @@ fun () ->
    V.verify_prog ~init_data:() prog false None
  in
  match result with
  | Error (AnalysisFailures
      [{ is_preprocessing = true; in_target = Some "answer"; loc = Some _; msg }]) ->
      Alcotest.(check string) "source error"
        "answer case 0 PRE: undeclared input x" msg
  | Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
  | Ok () -> Alcotest.fail "undeclared input entered the store"

let duplicate_axioms () =
  with_total [ "answer" ] @@ fun () ->
  let prog =
    program ("axiomatic spec answer() [[ emp ]] [[ emp ]] normal\n" ^ answer)
  in
  Hashtbl.add prog.only_specs "answer" (Hashtbl.find prog.only_specs "answer");
  let reject f =
    match Gillian_result.try_ f with
    | Error (CompilationError { msg; _ }) ->
        Alcotest.(check string) "duplicate declaration"
          "Duplicate axiomatic specification for answer" msg
    | Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
    | Ok () -> Alcotest.fail "accepted ambiguous axiom"
  in
  let before f = reject (fun () -> ignore (f ()); Ok ()) in
  before (fun () -> Cases.create prog);
  before (fun () -> V.Debug.prepare_tests_for_prog ~init_data:() prog);
  before (fun () -> V.Debug.get_tests_for_prog ~init_data:() prog);
  before (fun () -> V.init_proc ~init_data:() prog "answer");
  reject (fun () ->
      Prog_env.using_prog prog @@ fun () ->
      V.verify_prog ~init_data:() prog false None)

let conflicting_predicate_arities () =
  with_total [ "answer" ] @@ fun () ->
  let prog = program ("pred P(): emp;\n" ^ answer) in
  let other = program "pred P(x): (x == 0i);" in
  let located = Prog.get_pred_exn other "P" in
  let unlocated = { (Prog.get_pred_exn prog "P") with pred_loc = None } in
  Hashtbl.replace prog.preds "P" unlocated;
  let prog = Prog.add_pred prog located in
  let reject f =
    match Gillian_result.try_ (fun () -> ignore (f ()); Ok ()) with
    | Error (CompilationError { msg; loc; _ }) ->
        Alcotest.(check bool) "use the available sibling location" true
          (Option.is_some loc && loc = located.pred_loc);
        Alcotest.(check string) "conflicting predicate declarations"
          "Incompatible arities for predicate P: 0 and 1" msg
    | Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
    | Ok () -> Alcotest.fail "accepted incompatible predicate arities"
  in
  reject (fun () -> Cases.create prog);
  reject (fun () -> Engine.MP.init_preds prog.preds);
  reject (fun () -> Engine.MP.init_prog prog);
  reject (fun () -> Engine.LogicPreprocessing.preprocess prog true)

let sibling_modifiers () =
  with_total [ "answer" ] @@ fun () ->
  let a = "pure pred P(x): (x == 0i);" in
  let b = "nounfold pred P(y): (y == 1i);" in
  List.iter
    (fun source ->
      let raw = program source in
      Hashtbl.filter_map_inplace
        (fun _ (p : Pred.t) ->
          Some { p with pred_internal = p.pred_pure; pred_normalised = p.pred_pure })
        raw.preds;
      let prog = Engine.LogicPreprocessing.preprocess raw false in
      let p = Prog.get_pred_exn prog "P" in
      Alcotest.(check bool) "retain nounfold" true p.pred_nounfold;
      Alcotest.(check bool) "require unanimous purity" false p.pred_pure;
      Alcotest.(check bool) "track public dependencies" false p.pred_internal;
      Alcotest.(check bool) "retain scope checks" false p.pred_normalised;
      Alcotest.(check int) "both clauses" 2 (List.length p.pred_definitions))
    [ a ^ b; b ^ a ]

let direct_input_scope () =
  with_total [ "answer" ] @@ fun () ->
  let prog = program answer in
  let proc = Prog.get_proc_exn prog "answer" in
  let spec = Option.get proc.proc_spec in
  let case = List.hd spec.spec_sspecs in
  (* The AST constructor determines identity, independent of spelling. *)
  let value = Expr.EList [ Expr.ALoc "opaque" ] in
  let pre = [ Asrt.Pure (BinOp (value, Equal, LVar "#loc_0")) ] in
  let bad = { case with ss_pre = (pre, snd case.ss_pre) } in
  let proc_spec = Some { spec with spec_sspecs = [ case; bad ] } in
  Hashtbl.replace prog.procs "answer" { proc with proc_spec };
  let reject expected f =
    match Gillian_result.try_ (fun () -> ignore (f ()); Ok ()) with
    | Error (AnalysisFailures
        [{ is_preprocessing = true; in_target = Some "answer"; loc = Some _; msg }]) ->
        Alcotest.(check string) "reject malformed direct input at source" expected msg
    | Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
    | Ok () -> Alcotest.fail "accepted malformed direct input"
  in
  let loc = "answer case 1 PRE: explicit abstract location opaque" in
  reject loc (fun () -> V.init_proc ~init_data:() prog "answer");
  reject loc (fun () -> V.Debug.prepare_tests_for_prog ~init_data:() prog);
  reject loc (fun () -> V.Debug.get_tests_for_prog ~init_data:() prog);
  Hashtbl.replace prog.procs "answer" { proc with proc_name = "other" };
  reject "answer case 0 PRE: contract name differs from procedure: answer vs other"
    (fun () -> V.Debug.prepare_tests_for_prog ~init_data:() prog)

let cyclic_input_scope () =
  with_total [ "answer" ] @@ fun () ->
  let prog = program {|
pred P(a,b): Q(a), (a == b);
pred Q(y): P(y,y);
spec answer(x) [[ P(x,x) ]] [[ (ret == x) ]] normal
proc answer(x) { ret := x; return };
|} in
  (* Test source validation independently of recursive proof search. *)
  ignore (Engine.LogicPreprocessing.validate_inputs prog)

let source_validation () =
  with_total [ "helper"; "caller" ] @@ fun () ->
  let prog = program {|
pred P(a): Q(a);
pred Q(b): P(b);
axiomatic spec helper(x)
[[ emp ]] [[ emp ]] normal;
[[ emp ]] [[ emp ]] normal;
[[ emp ]] [[ emp ]] normal
spec helper(x)
[[ P(x) ]] [[ (ret == x) ]] normal;
[[ (hidden == x) ]] [[ emp ]] normal
proc helper(x) { ret := x; return };
spec caller() [[ emp ]] [[ emp ]] normal
proc caller() { ret := 1i; return };
|} in
  let module Source = Engine.Procedure_input_validation in
  let helper facts =
    List.filter (fun (c : Source.contract) -> c.owner = "helper") facts
  in
  let inspect ~total =
    let before =
      (Hashtbl.copy prog.procs, Hashtbl.copy prog.only_specs, Hashtbl.copy prog.preds)
    in
    let facts = Source.inspect ~total prog in
    Alcotest.(check bool) "preserve source tables" true
      (before = (prog.procs, prog.only_specs, prog.preds));
    facts
  in
  let check_helper facts origin has_body bad_index =
    match helper facts with
    | [ c ] ->
        Alcotest.(check bool) "effective contract" true (c.origin = origin);
        Alcotest.(check bool) "body presence" has_body c.has_body;
        Alcotest.(check (list string)) "ordered inputs" [ "x" ] c.inputs;
        Alcotest.(check int) "original cases" 2 (List.length c.cases);
        List.iteri (fun i (case : Source.case) ->
            let pre = (List.nth c.spec.spec_sspecs i).ss_pre in
            Alcotest.(check int) "source index" i case.index;
            Alcotest.(check bool) "source location" true
              (Option.is_some case.location && case.location = snd pre);
            Alcotest.(check (option string)) "case diagnostic"
              (if i = bad_index then Some "undeclared input hidden" else None)
              case.error)
          c.cases
    | _ -> Alcotest.fail "expected one effective helper contract"
  in
  let baseline = inspect ~total:true in
  check_helper baseline Attached true 1;
  Alcotest.(check (list int)) "partial mode keeps both contracts" [ 2; 3 ]
    (List.map (fun (c : Source.contract) -> List.length c.cases)
       (helper (inspect ~total:false)));
  List.iter (fun all ->
      C.things_to_verify := (if all then All else Specific);
      C.procs_to_verify := [ "caller" ];
      List.iter (fun observe ->
          let cases = Cases.create prog in
          let cases =
            if observe then
              Cases.observe cases (fun _ -> Alcotest.fail "validation emitted a verdict")
            else cases
          in
          Alcotest.(check bool) "selection and observer independent" true
            (baseline = inspect ~total:true);
          Alcotest.(check bool) "inspection leaves proof slots untouched" false
            (Cases.rejected_inputs (Some cases) "helper");
          let view = Engine.LogicPreprocessing.validate_inputs ~cases prog in
          Alcotest.(check bool) "adapter reports selected failures only" all
            (Cases.rejected_inputs (Some cases) "helper");
          Alcotest.(check bool) "adapter removes fallback only in its view" true
            (Hashtbl.mem prog.only_specs "helper"
             && not (Hashtbl.mem view.only_specs "helper")))
        [ false; true ])
    [ false; true ];
  let proc = Prog.get_proc_exn prog "helper" in
  let spec = Option.get proc.proc_spec in
  let reversed = { spec with spec_sspecs = List.rev spec.spec_sspecs } in
  Hashtbl.replace prog.procs "helper" { proc with proc_spec = Some reversed };
  check_helper (inspect ~total:true) Attached true 0;
  Hashtbl.replace prog.only_specs "helper" reversed;
  Hashtbl.replace prog.procs "helper" { proc with proc_spec = None };
  check_helper (inspect ~total:true) Axiomatic true 0;
  Hashtbl.remove prog.procs "helper";
  check_helper (inspect ~total:true) Axiomatic false 0

let recheck_source_owner () =
  with_total [ "answer" ] @@ fun () ->
  let prog = program {|
spec answer()
[[ (false) ]] [[ emp ]] normal;
[[ emp ]] [[ emp ]] normal
proc answer() { ret := 0i; return };
|} in
  let proc = Prog.get_proc_exn prog "answer" in
  let spec = Option.get proc.proc_spec in
  let cases = Cases.create prog in
  (* Expanded position zero belongs to source case one. *)
  let expand index (s : Spec.st) =
    if index = 0 then []
    else
      let pre = [ Asrt.Types [ (PVar "hidden", IntType) ] ] in
      [ { s with ss_pre = (pre, snd s.ss_pre) }; s ]
  in
  let spec_sspecs = Cases.expand (Some cases) Procedure "answer" expand spec.spec_sspecs in
  let proc_spec = Some { spec with spec_sspecs } in
  Hashtbl.replace prog.procs "answer" { proc with proc_spec };
  ignore (Engine.LogicPreprocessing.validate_inputs ~cases prog);
  match Cases.slots cases with
  | [ { input_error = None; _ }; { input_error = Some error; _ } ] ->
      Alcotest.(check string) "source case after an empty expansion"
        "answer case 1 PRE: undeclared input hidden" error.msg
  | _ -> Alcotest.fail "recheck attributed the error to the wrong original case"

let restricted_store () =
  with_total [ "answer" ] @@ fun () ->
  let module N = Engine.Normaliser.Make (PState) in
  let check pre =
    match N.normalise_assertion ~init_data:() ~pred_defs:(Engine.MP.init_pred_defs ())
            ~pvars:Containers.SS.empty pre with
    | Error msg -> Alcotest.(check string) "input domain" "Undeclared input x" msg
    | Ok _ -> Alcotest.fail "normalization accepted an undeclared name"
  in
  check [ Asrt.Pure (BinOp (PVar "x", Equal, Expr.int 1)) ];
  check [ Asrt.Pure (BinOp (PVar "x", ValueEqual, PVar "x")) ];
  check [ Asrt.Pure Expr.false_; Asrt.Types [ (PVar "x", IntType) ] ]

let instantiated_input () =
  with_total [ "answer" ] @@ fun () ->
  (* Bypass source validation. Only the infeasible second alternative uses
     the second actual. Check the instantiation before pruning that branch. *)
  let prog = program {|
pure pred InputBranch(a,b): (a == 0i), (a == 1i) * (b == 1i);
spec answer() [[ InputBranch(0i,hidden) ]] [[ (ret == 0i) ]] normal
proc answer() { ret := 0i; return };
|} in
  let module LP = Engine.LogicPreprocessing in
  let spec = Option.get (Prog.get_proc_exn prog "answer").proc_spec in
  let rec_info = LP.find_recursive_preds prog.preds in
  let result =
    Gillian_result.try_ @@ fun () ->
    Ok (LP.unfold_spec prog.preds rec_info spec)
  in
  let expected = "answer case 0 PRE: undeclared input hidden" in
  (match result with
  | Error (AnalysisFailures
      [{ is_preprocessing = true; in_target = Some "answer"; loc = Some _; msg }]) ->
      Alcotest.(check string) "report the rejected expansion" expected msg
  | Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
  | Ok _ -> Alcotest.fail "lost an illegal input in one alternative");
  (* Repeat through the cached path with a total-verification inventory. *)
  let cases = Cases.create prog in
  Hashtbl.add LP.unfolded_preds "InputBranch" (Prog.get_pred_exn prog "InputBranch");
  Fun.protect ~finally:(fun () -> Hashtbl.remove LP.unfolded_preds "InputBranch")
  @@ fun () ->
  ignore (LP.unfold_spec ~cases prog.preds rec_info spec);
  match List.map Cases.verdict (Cases.slots cases) with
  | [ Unproved { diagnostic; _ } ] ->
      Alcotest.(check string) "retain the original case" expected diagnostic.msg
  | _ -> Alcotest.fail "lost the rejected cached expansion"

let expanded_verifier_input () =
  with_total [ "answer" ] @@ fun () ->
  (* Start from a legal source and supply the expanded program directly. *)
  let prog = program answer in
  let cases = Cases.create prog in
  let proc = Prog.get_proc_exn prog "answer" in
  let spec = Option.get proc.proc_spec in
  let expand _ (s : Spec.st) =
    let pre = [ Asrt.Pure (BinOp (PVar "hidden", ValueEqual, PVar "hidden")) ] in
    [ s; { s with ss_pre = (pre, snd s.ss_pre) } ]
  in
  let spec_sspecs = Cases.expand (Some cases) Procedure "answer" expand spec.spec_sspecs in
  let proc_spec = Some { spec with spec_sspecs } in
  Hashtbl.replace prog.procs "answer" { proc with proc_spec };
  let result =
    Gillian_result.try_ @@ fun () ->
    Prog_env.using_prog prog @@ fun () ->
    V.verify_prog ~cases ~init_data:() prog false None
  in
  match result, List.map Cases.verdict (Cases.slots cases) with
  | Error (AnalysisFailures _), [ Unproved { diagnostic; _ } ] ->
      Alcotest.(check string) "second expansion belongs to the source case"
        "answer case 0 PRE: undeclared input hidden" diagnostic.msg
  | _ -> Alcotest.fail "lost an invalid expansion at verifier entry"

let normalized_inputs () =
  with_total [ "answer" ] @@ fun () ->
  let module SS = Containers.SS in
  let module Store = Engine.SStore in
  let prog = program {|
spec answer(formal, unused, obj) raw_args("formal", "unused", "obj", "extra")
[[ emp ]] [[ (ret == formal) ]] normal
proc answer(formal, unused, obj) { ret := formal; return };
|} in
  let spec = Option.get (Prog.get_proc_exn prog "answer").proc_spec in
  let allowed = SS.of_list (Spec.input_params spec) in
  let inputs = SS.of_list [ "#w"; "#lvar_unused" ] in
  let loc = Expr.ALoc "#loc_internal" in
  let inspect state =
    let store = PState.get_store state in
    Alcotest.(check (list string)) "only declared slots" (SS.elements allowed)
      (SS.elements (Store.domain store));
    let value name = Option.get (Store.get store name) in
    let expr = Alcotest.testable Expr.pp Expr.equal in
    Alcotest.check expr "formal keeps its witness" (Expr.LVar "#w") (value "formal");
    Alcotest.check expr "surplus slot stays constrained" (Expr.int 7) (value "extra");
    Alcotest.check expr "internal location stays abstract" loc (value "obj");
    Alcotest.(check bool) "unused formal cannot capture an original witness"
      false (Expr.equal (value "unused") (Expr.LVar "#lvar_unused"))
  in
  let module Observed = struct
    include PState
    let simplify ?save ?kill_new_lvars ?matching state =
      inspect state;
      simplify ?save ?kill_new_lvars ?matching state
  end in
  let module N = Engine.Normaliser.Make (Observed) in
  let bind x value = Asrt.Pure (BinOp (PVar x, ValueEqual, value)) in
  let pre = [ bind "formal" (LVar "#w"); bind "extra" (Expr.int 7); bind "obj" loc ] in
  match N.normalise_assertion ~init_data:() ~pred_defs:(Engine.MP.init_pred_defs ())
          ~inputs ~pvars:allowed pre with
  | Ok [ (state, _) ] -> inspect state
  | Error msg -> Alcotest.fail msg
  | Ok _ -> Alcotest.fail "expected one entry state"

let altered_entry_store () =
  with_total [ "answer" ] @@ fun () ->
  let module Changed = struct
    include PState
    let simplify ?save ?kill_new_lvars ?matching state =
      let subst, states = simplify ?save ?kill_new_lvars ?matching state in
      match matching, states with
      | Some true, [ state ] ->
          let other = copy state in
          Engine.SStore.put (get_store other) "leaked" (Expr.int 0);
          (subst, [ state; other ])
      | _ -> (subst, states)
  end in
  let module Check =
    Engine.Verifier.Make (State) (Changed) (PC) (Engine.External.Dummy (PC.Annot))
  in
  let prog = program answer in
  let result =
    Gillian_result.try_ @@ fun () ->
    Prog_env.using_prog prog @@ fun () ->
    Check.verify_prog ~init_data:() prog false None
  in
  match result with
  | Error (AnalysisFailures
      [{ is_preprocessing = true; in_target = Some "answer"; loc = Some _; msg }]) ->
      Alcotest.(check string) "inspect every state before execution"
        "Undeclared input leaked in normalized store" msg
  | Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
  | Ok () -> Alcotest.fail "accepted a second state with an extra store binding"

let failed_normalization () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run ~unfold:false
      (program
         {|
spec answer(xs)
[[ (xs == #xs) * types(#xs : List) ]] [[ (ret == 0i) ]] normal;
[[ (xs == #xs) * types(#xs : List) * (l-nth(#xs, 0i) == 1i) ]] [[ (ret == 0i) ]] normal;
[[ (xs == #xs) * types(#xs : List) ]] [[ (ret == 0i) ]] normal
proc answer(xs) { ret := 0i; return };
|})
  in
  match (slots, result) with
  | ( [
        { checks = [ { result = None; _ } ]; preparation_errors = []; _ };
        { checks = []; preparation_errors = [ reason ]; _ };
        { checks = []; preparation_errors = []; _ };
      ],
      Error (AnalysisFailures _ as error) ) ->
      Alcotest.(check string)
        "normalization error"
        (Gillian_result.Error.show_brief error)
        reason
  | _, Error e ->
      Alcotest.failf "lost normalization error: %a" Gillian_result.Error.pp e
  | _ -> Alcotest.fail "undefined precondition succeeded"

let failed_final_local () =
  with_total [ "answer" ] @@ fun () ->
  let saved = !C.proof_final_locals in
  Fun.protect ~finally:(fun () -> C.proof_final_locals := saved) @@ fun () ->
  C.proof_final_locals := [ ("answer", "x", "#w") ];
  match run (program answer) with
  | ( [ { checks = []; preparation_errors = [ reason ]; _ } ],
      Error (OperationError _ as error) ) ->
      Alcotest.(check string)
        "final-local error"
        (Gillian_result.Error.show_brief error)
        reason
  | _, Error e ->
      Alcotest.failf "lost final-local error: %a" Gillian_result.Error.pp e
  | _ -> Alcotest.fail "absent POST witness succeeded"

let failed_plan () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run ~unfold:false
      (program
         {|
spec answer()
[[ emp ]] [[ (ret == 0i) ]] normal;
[[ emp ]] [[ (#missing i< 10i) ]] normal;
[[ emp ]] [[ (ret == 0i) ]] normal
proc answer() { ret := 0i; return };
|})
  in
  match (slots, result) with
  | ( [
        first;
        ({ identity = { index = 1; _ };
           preparation_errors = [];
           checks = [ { outcomes = [ Incomplete (OperationError _ as error) ]; _ } ];
           _ } as middle);
        last;
      ],
      Error (OperationError _) ) ->
      Alcotest.(check bool) "only the middle case lacks a plan" true
        (Cases.verdict first = Proved
        && Cases.verdict middle = Unknown (Gillian_result.Error.show_brief error)
        && Cases.verdict last = Proved)
  | _ -> Alcotest.fail "an unresolved plan should affect only the middle case"

let failed_rank () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         {|
spec answer(xs)
[[ (xs == #xs) * types(#xs : List) ]] [[ (ret == 0i) ]] variant(l-nth(xs, 0i)) normal
proc answer(xs) { ret := 0i; return };
|})
  in
  match (slots, result) with
  | ( [
        {
          checks = [ { outcomes = [ Incomplete cause ]; _ } ];
          preparation_errors = [ _ ];
          _;
        };
      ],
      Error (AnalysisFailures [ _ ] as error) )
    when cause = error -> ()
  | _, Error e ->
      Alcotest.failf "lost entry variant error: %a" Gillian_result.Error.pp e
  | _ -> Alcotest.fail "undefined entry variant succeeded"

let later_failure with_model () =
  with_total [ "answer" ] @@ fun () ->
  let cases = Some (Cases.create (program answer)) in
  Cases.prepare cases Procedure "answer" 0 1;
  let check = Cases.find cases Procedure "answer" (0, 0) in
  let first =
    if with_model then
      Cases.Failed
        {
          diagnostic = Gillian_result.Error.make_analysis_failure "first";
          model =
            Some (Option.get (Smt.exec_sat Expr.Set.empty (Hashtbl.create 0)));
        }
    else Cases.Passed
  in
  let error = Gillian_result.Error.make_analysis_failures "later" in
  let result =
    Gillian_result.try_ @@ fun () ->
    Cases.run check @@ fun () ->
    Cases.record check first;
    raise (Gillian_result.Exc.Gillian_error error)
  in
  let generated = Option.get check in
  Alcotest.(check bool)
    "propagate the same failure" true
    (result = Error error && generated.result = Some result);
  match generated.outcomes with
  | [ Failed { diagnostic; model = None }; earlier ]
    when earlier == first && error = AnalysisFailures [ diagnostic ] -> ()
  | _ -> Alcotest.fail "lost an outcome or associated the wrong model"

let reorder reverse =
  with_total ~lemmas:[ "answer" ] [ "answer" ] @@ fun () ->
  let prog =
    program
      {|
lemma answer()
[[ emp ]] [[ emp ]] [* *]
spec answer()
[[ emp ]] [[ (ret == 0i) ]] normal;
[[ emp ]] [[ (ret == 0i) ]] normal;
[[ emp ]] [[ (ret == 0i) ]] normal
proc answer() { ret := 0i; return };
|}
  in
  let cases = Cases.create prog in
  (* Identical originals. The first expands twice and the second disappears.
     Both normalized states of the third still belong to original index 2. *)
  let expand i () =
    match i with
    | 0 -> [ (); () ]
    | 1 -> []
    | _ -> [ () ]
  in
  ignore (Cases.expand (Some cases) Procedure "answer" expand [ (); (); () ]);
  let cases_opt = Some cases in
  Cases.prepare cases_opt Lemma "answer" 0 1;
  List.iteri (Cases.prepare cases_opt Procedure "answer") [ 1; 1; 2 ];
  (match List.map Cases.verdict (Cases.slots cases) with
  | [ Unknown _; Unknown _; Unknown _; Unknown _ ] -> ()
  | _ -> Alcotest.fail "pending and disappearing checks cannot prove a case");
  let jobs =
    [
      (Cases.Procedure, (0, 0));
      (Procedure, (1, 0));
      (Procedure, (2, 0));
      (Procedure, (2, 1));
      (Lemma, (0, 0));
    ]
    |> List.mapi (fun n (kind, id) ->
           let diagnostic =
             Gillian_result.Error.make_analysis_failure (string_of_int n)
           in
           let model =
             if n = 2 then None
             else
               Some
                 (Option.get (Smt.exec_sat Expr.Set.empty (Hashtbl.create 0)))
           in
           let check = Cases.find cases_opt kind "answer" id in
           let execute () =
             ignore
               (Cases.run check (fun () ->
                    Cases.record check (Failed { diagnostic; model });
                    Error (AnalysisFailures [ diagnostic ])))
           in
           (model, execute))
  in
  List.iter
    (fun (_, execute) -> execute ())
    (if reverse then List.rev jobs else jobs);
  let inspect (generated : Cases.check) =
    match generated.outcomes with
    | [ Failed { diagnostic; model } ] ->
        let n = int_of_string diagnostic.msg in
        Alcotest.(check bool)
          "same native model reference" true
          (model == fst (List.nth jobs n));
        n
    | _ -> Alcotest.fail "lost a failure"
  in
  Alcotest.(check (list (list int)))
    "original slots in kind and index order"
    [ [ 0; 1 ]; []; [ 2; 3 ]; [ 4 ] ]
    (Cases.slots cases
    |> List.map (fun (s : Cases.slot) ->
           List.map inspect s.checks |> List.sort Int.compare))

let excluded () =
  with_total [ "answer" ] @@ fun () ->
  let saved = !C.things_to_exclude in
  Fun.protect ~finally:(fun () -> C.things_to_exclude := saved) @@ fun () ->
  C.things_to_exclude := Containers.SS.singleton "answer";
  match Cases.slots (Cases.create (program answer)) with
  | [
   {
     identity = { kind = Procedure; name = "answer"; index = 0 };
     skipped = true;
     _;
   };
  ] -> ()
  | _ -> Alcotest.fail "excluded target disappeared"

let postconditions () =
  with_total [ "answer" ] @@ fun () ->
  let prog =
    program
      {|
spec answer(n)
[[ (n == #n) * types(#n : Int) ]] [[ (ret i< 10i) ]] normal;
[[ (n == #n) * types(#n : Int) ]] [[ (ret i< 10i); (ret == ret) ]] normal;
[[ (n == #n) * types(#n : Int) ]] [[ (0i == 1i) ]] normal
proc answer(n) { ret := n; return };
|}
  in
  let slots, result = run prog in
  match (slots, result) with
  | ( [
        { checks = [ { outcomes = [ Failed { model = Some _; _ } ]; _ } ]; _ };
        { checks = [ { outcomes = [ Passed ]; _ } ]; _ };
        { checks = [ { outcomes = [ Failed { model = None; _ } ]; _ } ]; _ };
      ],
      Error (AnalysisFailures [ _; _ ]) ) -> ()
  | _, Error e ->
      Alcotest.failf "unexpected failure/model association: %a"
        Gillian_result.Error.pp e
  | _ -> Alcotest.fail "missing failed postconditions"

let branches ~split post =
  program
    (Fmt.str
       {|
spec answer(n, x)
[[ (n == #n) * types(#n : Int) * (x == #x) * types(#x : Int) ]]
[[ %s ]] normal
proc answer(n, x) {
  goto [n i> 0i] left right;
left: ret := %s; return;
right: ret := x; return
};
|}
       post
       (if split then "0i" else "x"))

let mixed fault post expected () =
  with_total [ "answer" ] @@ fun () ->
  PState.fault := fault;
  let slots, result = run (branches ~split:(fault = None) post) in
  Alcotest.(check bool) "no overall success" true (Result.is_error result);
  match slots with
  | [ slot ] -> (
      let outcomes =
        List.concat_map (fun (c : Cases.check) -> c.outcomes) slot.checks
      in
      let passed =
        List.exists
          (function
            | Cases.Passed -> true
            | _ -> false)
          outcomes
      in
      match (expected, Cases.verdict slot) with
      | `Unknown, Unknown why when why <> "" && passed -> ()
      | `Failed, Unproved { model = Some model; diagnostic } ->
          Alcotest.(check bool)
            "same diagnostic and model" true
            (List.exists
               (function
                 | Cases.Failed f -> (
                     f.diagnostic == diagnostic
                     &&
                     match f.model with
                     | Some m -> m == model
                     | _ -> false)
                 | _ -> false)
               outcomes);
          Alcotest.(check bool)
            "also observed sibling" true
            (if fault = None then passed
             else
               List.exists
                 (function
                   | Cases.Incomplete _ -> true
                   | _ -> false)
                 outcomes)
      | _ -> Alcotest.fail "missing branch, verdict or model")
  | _ -> Alcotest.fail "lost original case"

let simplification_loss fault () =
  with_total [ "answer" ] @@ fun () ->
  PState.simplification_fault := Some fault;
  let slots, result = run (program answer) in
  match (List.map Cases.verdict slots, result) with
  | [ Unknown why ], Error _
    when why <> "" && Option.is_none !PState.simplification_fault -> ()
  | _ -> Alcotest.fail "unexplained loss cannot prove vacuity"

let vacuous_lemma () =
  with_total ~lemmas:[ "Identity" ] [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         {|
lemma Identity(n)
[[ (false) ]] [[ (#n == #n) ]] [* assert (#n == #n) *]
spec answer(n)
[[ (n == #n) * types(#n : Int) ]] [[ (ret == #n) ]] normal
proc answer(n) { apply Identity(n); ret := n; return };
|})
  in
  match (List.map Cases.verdict slots, result) with
  | [ Unknown _; Vacuously_proved why ], Error (OperationError _) when why <> ""
    -> ()
  | _ -> Alcotest.fail "vacuous lemma cannot support a feasible call"

let pruned () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         {|
pure pred Choice(n : Int) : (n == 0i), (n == 1i);
spec answer(n)
[[ (n == #n) * Choice(#n) * (#n == 0i) ]] [[ (ret == 0i) ]] normal
proc answer(n) { ret := n; return };
|})
  in
  expect_success result;
  match List.map Cases.verdict slots with
  | [ Proved ] -> ()
  | _ -> Alcotest.fail "checked pruning must preserve a feasible proof"

let lost_sibling fault () =
  with_total [ "answer" ] @@ fun () ->
  PState.simplification_fault := Some fault;
  let slots, result =
    run
      (program
         {|
pure pred Choice(n : Int) : (n == 0i), (n == 1i);
spec answer(n)
[[ (n == #n) * Choice(#n) ]] [[ (ret == 0i) ]] normal
proc answer(n) { ret := 0i; return };
|})
  in
  match (slots, result) with
  | ( [ ({ checks = [ { outcomes = [ Passed ]; _ } ]; _ } as slot) ],
      Error (OperationError _) ) -> (
      match Cases.verdict slot with
      | Unknown _ -> ()
      | _ -> Alcotest.fail "lost sibling proved")
  | _ -> Alcotest.fail "lost or silently dropped a sibling"

let empty_group () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run ~unfold:false
      (program
         {|
spec answer()
[[ (0i == 1i) ]] [[ (ret == 42i) ]] normal
proc answer() { ret := 42i; return };
|})
  in
  match (List.map Cases.verdict slots, result) with
  | [ Vacuously_proved _ ], Error (OperationError _) -> ()
  | _ ->
      Alcotest.fail
        "empty group should retain its verdict and reject native success"

let explicit_unfold n () =
  with_total ~lemmas:[ "CheckChoice" ] [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         (Fmt.str
            {|
pure nounfold pred Choice(n : Int) : (n == 0i), (n == 1i);
lemma CheckChoice(n)
[[ types(#n : Int) * Choice(#n) * (#n == %di) ]]
[[ (#n == %di) ]]
[* unfold Choice(#n) *]
spec answer(n)
[[ (n == #n) * types(#n : Int) * Choice(#n) * (#n == %di) ]]
[[ (ret == %di) ]] normal
proc answer(n) { apply CheckChoice(n); ret := n; return };
|}
            n n n n))
  in
  match (List.map Cases.verdict slots, result) with
  | [ Proved; Proved ], Ok () when n = 0 -> ()
  | [ Unknown _; Unknown _ ], Error (OperationError _) when n = 2 -> ()
  | _ ->
      Alcotest.fail
        "explicit unfold conflated checked pruning with no completed proof"

let scoped_summary () =
  with_total [ "helper"; "outside"; "inside" ] @@ fun () ->
  let slots, result =
    run
      (program
         {|
spec helper(n)
[[ (n == #n) * (#n == 0i) ]] [[ (ret == 0i) ]] normal;
[[ (n == #n) * (#n == 0i) * (#n == 1i) ]] [[ (ret == 0i) ]] normal
proc helper(n) { ret := n; return };
spec outside()
[[ emp ]] [[ (ret == 0i) ]] normal
proc outside() { ret := "helper"(1i); return };
spec inside()
[[ emp ]] [[ (ret == 0i) ]] normal
proc inside() { ret := "helper"(0i); return };
|})
  in
  match (List.map Cases.verdict slots, result) with
  | [ Proved; Vacuously_proved _; Proved; Unproved _ ], Error _ -> ()
  | _ ->
      Alcotest.fail
        "summary escaped its feasible precondition or lost a valid call"

let exhaustion () =
  with_total [ "answer" ] @@ fun () ->
  let saved = !Config.max_branching in
  Fun.protect ~finally:(fun () -> Config.max_branching := saved) @@ fun () ->
  Config.max_branching := 1;
  let slots, result = run (branches ~split:false "(ret == #x)") in
  match (List.map Cases.verdict slots, result) with
  | [ Unknown why ], Error (OperationError message)
    when why = message
         && String.starts_with
              ~prefix:"Unsupported totality proof: exploration budget" why -> ()
  | _ -> Alcotest.fail "exploration exhaustion must leave an inconclusive case"

let recursive_cases reverse () =
  with_total [ "answer" ] @@ fun () ->
  let first = if reverse then 1 else 0 in
  let slots, result =
    run
      (program
         (Fmt.str
            {|
spec answer(n)
[[ (n == #n) * types(#n : Int) * (#n == %di) ]] [[ (ret == 1i) ]] variant(n) normal;
[[ (n == #n) * types(#n : Int) * (#n == %di) ]] [[ (ret == 1i) ]] variant(n) normal;
[[ (n == #n) * types(#n : Int) * (#n == 2i) ]] [[ (ret == 2i) ]] variant(n) normal
proc answer(n) {
  goto [n == 2i] direct other;
direct: ret := 2i; return;
other: goto [n i> 0i] step base;
step: ret := "answer"(0i); return;
base: ret := 0i; return
};
|}
            first (1 - first)))
  in
  match (List.map Cases.verdict slots, result) with
  | [ Unproved _; Unknown _; Proved ], Error _ when not reverse -> ()
  | [ Unknown _; Unproved _; Proved ], Error _ when reverse -> ()
  | _ ->
      Alcotest.fail
        "only the step that used the failed induction hypothesis must lose \
         proof"

let mixed_execution reverse assertion () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         (Fmt.str
            {|
spec answer(n, x, y)
[[ (n == #n) * types(#n : Int) * (x == #x) * types(#x : Num) * (is_int(#x)) * (0.0 <= #x) * (y == #y) * types(#y : Int) ]]
[[ (ret i< 10i) ]] normal
proc answer(n, x, y) {
  goto [n i> 0i] %s;
left: %s ret := y; return;
right: unused := s-nth("abc", x); ret := 0i; return
};
|}
            (if reverse then "right left" else "left right")
            (if assertion then "assert (false);" else "")))
  in
  match (slots, result) with
  | [ ({ checks = [ { outcomes; _ } ]; _ } as slot) ], Error (OperationError _)
    -> (
      let open Cases in
      Alcotest.(check bool)
        "unresolved execution path" true
        (List.exists
           (function
             | Incomplete _ -> true
             | _ -> false)
           outcomes);
      match verdict slot with
      | Unproved { diagnostic; model } ->
          if assertion then
            Alcotest.(check bool)
              "assertion diagnostic" true
              (String.starts_with ~prefix:"Pure assertion failed" diagnostic.msg)
          else (
            Alcotest.(check string)
              "postcondition diagnostic" "Couldn't satisfy postcondition"
              diagnostic.msg;
            Alcotest.(check bool)
              "postcondition model" true (Option.is_some model))
      | _ ->
          Alcotest.fail "an unsupported execution path hid the failed sibling")
  | _ -> Alcotest.fail "missing mixed execution result"

let empty_plans () =
  with_total ~lemmas:[ "impossible" ] [ "absurd"; "independent" ] @@ fun () ->
  let slots, result =
    run
      (program
         {|
lemma impossible()
[[ (#x i< 10i) * (#x i> 12i) * types(#x : Int) ]] [[ emp ]] [* *]
spec absurd()
[[ (#x i< 10i) * (#x i> 12i) * types(#x : Int) ]] [[ (ret == 0i) ]] normal
proc absurd() { ret := 1i; return };
spec independent()
[[ emp ]] [[ (ret == 0i) ]] normal
proc independent() { ret := 0i; return };
|})
  in
  match (List.map Cases.verdict slots, result) with
  | [ Vacuously_proved _; Proved; Vacuously_proved _ ], Error (OperationError _)
    -> ()
  | _, Error e ->
      Alcotest.failf "unusable plan blocked independent work: %a"
        Gillian_result.Error.pp e
  | _ -> Alcotest.fail "unexpected empty summary success"

let recursive_lemma () =
  with_total ~lemmas:[ "claim" ] [ "answer" ] @@ fun () ->
  let source n =
    program
      (answer
      ^ Fmt.str
          {|
lemma claim(n) variant(#n)
[[ types(#n : Int) * (#n == %di) ]]
[[ (#n == #n) ]]
[* if (#n i> 0i) then { apply claim(0i) } else { assert (false) } *]
|}
          n)
  in
  let prog = source 0 in
  let base = Prog.get_lemma_exn prog "claim" in
  let step = Prog.get_lemma_exn (source 1) "claim" in
  Hashtbl.replace prog.lemmas "claim"
    { base with lemma_specs = base.lemma_specs @ step.lemma_specs };
  let slots, result = run prog in
  match (List.map Cases.verdict slots, result) with
  | [ Proved; Unproved _; Unknown _ ], Error (AnalysisFailures _) -> (
      match (List.nth slots 2).checks with
      | [ { uses_induction = true; result = Some (Ok ()); _ } ] -> ()
      | _ -> Alcotest.fail "expected a locally successful inductive step")
  | _, Error e ->
      Alcotest.failf "recursive lemma escaped failed induction: %a"
        Gillian_result.Error.pp e
  | _ -> Alcotest.fail "false base case succeeded"

let mixed_lemma () =
  with_total ~lemmas:[ "claim" ] [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         (answer
        ^ {|
lemma other(n)
[[ types(#n : Int) ]] [[ (#n == #n) ]] [* *]
lemma claim(n)
[[ types(#n : Int) ]]
[[ (#n i> 0i) ]]
[* if (#n i> 0i) then { apply other(#n) } else { assert (#n i<= 0i) } *]
|}
         ))
  in
  match (List.map Cases.verdict slots, result) with
  | [ Proved; Unproved _ ], Error (OperationError _) -> ()
  | _, Error e ->
      Alcotest.failf "lost sibling in logical branch: %a"
        Gillian_result.Error.pp e
  | _ -> Alcotest.fail "partial lemma succeeded"

let incomplete_execution () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         {|
spec answer(n, x)
[[ (n == #n) * types(#n : Int) * (x == #x) * types(#x : Num) * (is_int(#x)) * (0.0 <= #x) ]]
[[ (ret == 0i) ]] normal
proc answer(n,x) {
  goto [n i> 0i] left right;
left: ret := 0i; return;
right: unused := s-nth("abc", x); ret := 0i; return
};
|})
  in
  match (slots, result) with
  | ( [
        ({ checks = [ { outcomes = [ Passed; Incomplete _ ]; _ } ]; _ } as slot);
      ],
      Error (OperationError _) ) -> (
      match Cases.verdict slot with
      | Unknown _ -> ()
      | _ -> Alcotest.fail "partial proof")
  | _ -> Alcotest.fail "lost a successful or inconclusive execution path"

(* Each second precondition is feasible. A spurious contradiction would
   admit the entire summary based on the first case alone. *)
let expect_second_failure source =
  with_total [ "answer" ] @@ fun () ->
  let slots, result = run (program source) in
  match (List.map Cases.verdict slots, result) with
  | [ Proved; Unproved { diagnostic; _ } ], Error (AnalysisFailures _) ->
      Alcotest.(check string)
        "second postcondition" "Couldn't satisfy postcondition" diagnostic.msg
  | [ Proved; Vacuously_proved why ], _ ->
      Alcotest.failf "discarded a feasible case: %s" why
  | _, Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
  | _ -> Alcotest.fail "admitted a failing specification"

let predicate_arguments pre () =
  expect_second_failure
    (Fmt.str
       {|
pure nounfold pred P(x : Int, y : Bool) : emp;
spec answer(y)
[[ (y == 0i) ]] [[ (ret == 0i) ]] normal;
[[ %s ]] [[ (ret == 1i) ]] normal
proc answer(y) { ret := 0i; return };
|}
       pre)

let distinct_store_variable name () =
  expect_second_failure
    (Fmt.str
       {|
spec answer(x,y)
[[ (x == 0i) * (y == 0i) ]] [[ (ret == 0i) ]] normal;
[[ (not (x == %s)) * (y == %s) * types(%s : Int) ]] [[ (ret == 1i) ]] normal
proc answer(x,y) { ret := 0i; return };
|}
       name name name)

let cyclic_store_variable () =
  expect_second_failure
    {|
spec answer(x,y,z)
[[ (x == 0i) * (y == 0i) * (z == 0i) ]] [[ (ret == 0i) ]] normal;
[[ (x v== y) * (y v== x) * (not (y == #lvar_y)) *
   (z == #lvar_y) * types(#lvar_y : Int) ]] [[ (ret == 1i) ]] normal
proc answer(x,y,z) { ret := 0i; return };
|}

let unfolding_avoids_input () =
  (* Start from the same allocator state as a fresh CLI process. *)
  LVar.reset ();
  expect_second_failure
    {|
pure pred P(x : Int) : types(#z : Int) * (#z == 0i);
spec answer(y)
[[ (y == 0i) ]] [[ (ret == 0i) ]] normal;
[[ (y == #lvar_0) * types(#lvar_0 : Int) * (#lvar_0 == 1i) * P(y) ]]
[[ (ret == 1i) ]] normal
proc answer(y) { ret := 0i; return };
|}

let signed_zero_precondition reverse () =
  expect_second_failure
    (Fmt.str
       {|
pure pred P(x : Num) : types(#z : Num) * (%s) * (not (x v== #z));
spec answer(y)
[[ (y == 0i) ]] [[ (ret == 0i) ]] normal;
[[ (y v== #a) * types(#a : Num) * P(#a) ]] [[ (ret == 1i) ]] normal
proc answer(y) { ret := 0i; return };
|}
       (if reverse then "#z == x" else "x == #z"))

let scoped_names () =
  let open Containers in
  let outer = "#lvar_outer" and inner = "#lvar_inner" in
  let check name expected =
    Alcotest.(check bool) name expected (LVar.is_reserved name)
  in
  LVar.with_reserved (SS.singleton outer) (fun () ->
      (try
         LVar.with_reserved (SS.singleton inner) (fun () ->
             check outer true;
             check inner true;
             raise Exit)
       with Exit -> ());
      check outer true;
      check inner false);
  check outer false

let wildcard before () =
  LVar.reset ();
  let named = "(y == #lvar_0) * types(#lvar_0 : Int) * (#lvar_0 == 1i)" in
  let anonymous = "(_ == 0i) * (_ == 2i)" in
  let left, right = if before then (anonymous, named) else (named, anonymous) in
  expect_second_failure
    (Fmt.str
       {|
spec answer(y)
[[ (y == 0i) ]] [[ (ret == 0i) ]] normal;
[[ %s * %s ]] [[ (ret == 1i) ]] normal
proc answer(y) { ret := 0i; return };
|}
       left right)

let vanished_before_action reverse fails () =
  with_total [ "answer" ] @@ fun () ->
  PState.simplification_fault := Some `Action;
  let slots, result =
    run
      (program
         (Fmt.str
            {|
spec answer(n)
[[ (n == #n) * types(#n : Int) ]] [[ (ret == 0i) ]] normal
proc answer(n) {
 goto [n i> 0i] %s;
 left: tmp := [probe](); ret := 1i; return;
 right: ret := %di; return
};
|}
            (if reverse then "right left" else "left right")
            (if fails then 1 else 0)))
  in
  Alcotest.(check bool)
    "reached action" true
    (Option.is_none !PState.simplification_fault);
  match (List.map Cases.verdict slots, result) with
  | [ Unknown reason ], Error (OperationError _)
    when (not fails) && reason <> "" -> ()
  | [ Unproved _ ], Error _ when fails -> ()
  | _ -> Alcotest.fail "pre-action simplification hid a feasible path"

let nan_substitution pre () =
  expect_second_failure
    (Fmt.str
       {|
pure pred P(x : Num) : types(#z : Num) * (#z v== nan);
spec answer(y)
[[ (y == 0i) ]] [[ (ret == 0i) ]] normal;
[[ %s ]] [[ (ret == 1i) ]] normal
proc answer(y) { ret := 0i; return };
|}
       pre)

let unfolding_avoids_lemma_param () =
  LVar.reset ();
  with_total ~lemmas:[ "L" ] [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         ({|
pure pred P(x : Int, y : Int) :
  types(#z : Int) * (#z == 0i) * (x == 0i) * (y == 0i),
  types(#z : Int) * (#z == 0i) * (x == 1i) * (y == 1i);
lemma L(lvar_0)
[[ P(lvar_0,#a) ]] [[ (#a == 0i) ]] [* *]
|}
        ^ answer))
  in
  match (List.map Cases.verdict slots, result) with
  | [ Proved; Unproved _ ], Error (AnalysisFailures _) -> ()
  | _, Error e -> Alcotest.failf "%a" Gillian_result.Error.pp e
  | _ -> Alcotest.fail "predicate local captured the implicit lemma binding"

let wildcard_expression () =
  LVar.reset ();
  let expression text =
    Result.get_ok
      (Parser.parse_expression (Lexing.from_string ~with_positions:false text))
  in
  (match expression "{{ _, #lvar_0, _ }}" with
  | EList [ LVar x; LVar "#lvar_0"; LVar y ] ->
      Alcotest.(check bool)
        "unique wildcard names" true
        (x <> y && x <> "#lvar_0" && y <> "#lvar_0")
  | _ -> Alcotest.fail "expected three logical variables");
  LVar.reset ();
  match expression "(exists #lvar_0 : Int. (_ == 1i))" with
  | Exists (_, BinOp (LVar x, Equal, _)) ->
      Alcotest.(check bool)
        "avoid capturing an anonymous input" true (x <> "#lvar_0")
  | _ -> Alcotest.fail "expected quantified expression"

let rigid_identity ~unfold ~correct () =
  with_total [ "answer"; "identity" ] @@ fun () ->
  let slots, result =
    run ~unfold
      (program
         (Fmt.str
            {|
spec identity(y)
[[ (y v== #lvar_0) * types(#lvar_0 : Int) ]] [[ (ret == #lvar_0) ]] normal
proc identity(y) { ret := %s; return };
spec answer()
[[ emp ]] [[ (ret == 1i) ]] normal
proc answer() { ret := "identity"(1i); return };
|}
            (if correct then "y" else "0i")))
  in
  match (List.map Cases.verdict slots, result) with
  | [ Proved; Proved ], Ok () when correct -> ()
  | [ Unknown _; Unproved f ], Error _ when not correct ->
      Alcotest.(check string)
        "helper postcondition" "Couldn't satisfy postcondition" f.diagnostic.msg
  | _ -> Alcotest.fail "caller must depend on the original input value"

let rigid_lemma ~unfold ~correct () =
  with_total ~lemmas:[ "L" ] [ "answer" ] @@ fun () ->
  let slots, result =
    run ~unfold
      (program
         (Fmt.str
            {|
lemma L(lvar_0)
[[ types(lvar_0 : Int) ]] [[ (#lvar_0 == %s) ]] [* *]
|}
            (if correct then "#lvar_0" else "0i")
         ^ answer))
  in
  match (List.map Cases.verdict slots, result) with
  | [ Proved; Proved ], Ok () when correct -> ()
  | [ Proved; Unproved _ ], Error _ when not correct -> ()
  | _ -> Alcotest.fail "implicit lemma input changed during matching"

let rigid_constraint ~unfold () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run ~unfold
      (program
         {|
spec answer(y)
[[ (y v== #lvar_x) * types(#lvar_x : Int) ]] [[ (#lvar_x == 0i) ]] normal
proc answer(y) { ret := 0i; return };
|})
  in
  match (List.map Cases.verdict slots, result) with
  | [ Unproved _ ], Error _ -> ()
  | _ -> Alcotest.fail "postcondition constrained a previously arbitrary input"

let input_scope () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         {|
spec answer(y)
[[ (y v== #lvar_x) * types(#lvar_x : Int) * (#lvar_x == 0i) ]] [[ (ret == #lvar_x) ]] normal;
[[ (y == 1i) ]] [[ (ret == #lvar_x) ]] normal
proc answer(y) { ret := y; return };
|})
  in
  expect_success result;
  match List.map Cases.verdict slots with
  | [ Proved; Proved ] -> ()
  | _ -> Alcotest.fail "only names bound in this precondition are inputs"

let expanded_inputs () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         {|
pure pred Choice(x : Int) : (x == 0i), (x == 1i);
spec answer(y)
[[ (y v== #lvar_0) * Choice(#lvar_0) ]] [[ (ret == #lvar_0) ]] normal
proc answer(y) { ret := 0i; return };
|})
  in
  match (slots, result) with
  | [ ({ checks = [ _; _ ]; _ } as slot) ], Error (AnalysisFailures _) -> (
      match Cases.verdict slot with
      | Unproved _ -> ()
      | _ -> Alcotest.fail "lost a failing expansion")
  | _ -> Alcotest.fail "expected two expansions of the same input"

let unused_predicate_input () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         {|
pure pred Ignore(x) : emp;
spec answer(y)
[[ (y == 0i) * Ignore(#lvar_0) ]] [[ (#lvar_0 == 1i) ]] normal
proc answer(y) { ret := y; return };
|})
  in
  match (List.map Cases.verdict slots, result) with
  | [ Unproved _ ], Error (AnalysisFailures _) -> ()
  | _ ->
      Alcotest.fail "unfolding forgot the input of an unused predicate argument"

let boolean_input ~unfold ~constrained () =
  with_total [ "answer" ] @@ fun () ->
  let slots, result =
    run ~unfold
      (program
         (Fmt.str
            {|
spec answer(y)
[[ (y v== #lvar_0) * types(#lvar_0 : Bool) %s ]]
[[ (#lvar_0 == true) * (#lvar_0 == (1i == 1i)) ]] normal
proc answer(y) { ret := 0i; return };
|}
            (if constrained then "* (#lvar_0 == true)" else "")))
  in
  match (List.map Cases.verdict slots, result) with
  | [ Unproved _ ], Error (AnalysisFailures _) when not constrained -> ()
  | [ Proved ], Ok () when constrained -> ()
  | _ -> Alcotest.fail "boolean simplification dropped an input constraint"

let pick =
  {|
lemma Pick() [[ emp ]] [[ (#w == 0i) ]] [existentials: #w] [* *]
|}

let check_call ?(lemmas = []) ?(procs = [ "answer" ]) source expected () =
  with_total ~lemmas procs @@ fun () ->
  let slots, result = run (program source) in
  match (expected, List.map Cases.verdict slots, result) with
  | `Valid, _, Ok () -> ()
  | `Unsupported, verdicts, Error (OperationError _)
    when List.for_all
           (function
             | Cases.Unknown _ | Proved -> true
             | _ -> false)
           verdicts
         && List.exists
              (function
                | Cases.Unknown _ -> true
                | _ -> false)
              verdicts -> ()
  | `Wrong, [ Unproved _ ], Error (AnalysisFailures _) -> ()
  | `Mismatch, [ Unproved _; Proved; Proved ], Error (AnalysisFailures _) -> ()
  | _, _, Error e ->
      Alcotest.failf "unexpected verdict: %a" Gillian_result.Error.pp e
  | _, _, Ok () -> Alcotest.fail "accepted invalid proof"

let lemma_output target ret expected =
  check_call ~lemmas:[ "Pick" ] ~procs:[ "answer"; "identity" ]
    (pick
    ^ Fmt.str
        {|
spec identity(y)
[[ (y v== #lvar_0) * types(#lvar_0 : Int) ]] [[ (ret == #lvar_0) ]] normal
proc identity(y) { apply Pick() [bind: %s]; ret := %s; return };
spec answer() [[ emp ]] [[ (ret == 1i) ]] normal
proc answer() { ret := "identity"(1i); return };
|}
        target ret)
    expected

let unfold_output target ret expected =
  check_call
    (Fmt.str
       {|
pure nounfold pred P(y : Int) : (#w == 0i);
spec answer(y)
[[ (y v== #lvar_0) * types(#lvar_0 : Int) * P(#lvar_0) ]]
[[ (ret == #lvar_0) ]] normal
proc answer(y) { unfold P(y) [bind: (%s := #w)]; ret := %s; return };
|}
       target ret)
    expected

let substitution cases call expected =
  check_call ~procs:[ "answer"; "helper" ]
    (Fmt.str
       {|
spec helper(x) %s
proc helper(x) { ret := x; return };
spec answer() [[ emp ]] [[ (ret == 1i) ]] normal
proc answer() { ret := "helper"%s; return };
|}
       cases call)
    expected

let labelled =
  "<chosen: #w> [[ (x v== #w) * types(#w : Int) ]] [[ (ret == #w) ]] normal"

let witness equal exact expected =
  check_call
    (Fmt.str
       {|
spec answer(y) [[ (y == 0i) ]] [[ (%s) * (%s) ]] normal
proc answer(y) { ret := 0.0; return };
|}
       equal exact)
    expected

let omitted_witness call expected =
  check_call ~lemmas:[ "Pick" ] ~procs:[ "helper"; "answer" ]
    (pick
    ^ Fmt.str
        {|
spec helper() <chosen: #w, #u> [[ emp ]] [[ (ret == #w) ]] normal
proc helper() { apply Pick() [bind: #w]; ret := 0i; return };
spec answer() [[ (#w == 1i) ]] [[ (ret == 1i) ]] normal
proc answer() { ret := "helper"() %s; return };
|}
        call)
    expected

let bound_witness value ret post expected () =
  with_total ~lemmas:[ "Pick" ] [ "answer" ] @@ fun () ->
  let slots, result =
    run
      (program
         (Fmt.str
            {|
lemma Pick() [[ emp ]] [[ (#neg v== %s) ]] [existentials: #neg] [* *]
spec answer() [[ emp ]] [[ %s ]] normal
proc answer() { apply Pick() [bind: #w]; ret := %s; return };
|}
            value post ret))
  in
  match (expected, List.map Cases.verdict slots, result) with
  | `Valid, [ Proved; Proved ], Ok () -> ()
  | `Wrong, [ Unproved failure; Proved ], Error (AnalysisFailures _) ->
      Alcotest.(check string)
        "caller postcondition" "Couldn't satisfy postcondition"
        failure.diagnostic.msg
  | _, _, Error error -> Alcotest.failf "%a" Gillian_result.Error.pp error
  | _, _, Ok () ->
      Alcotest.fail "accepted a false comparison with a lemma witness"

let rounded_witness constraint_ expected =
  check_call
    (Fmt.str
       {|
spec answer() [[ emp ]] [[ (ret == #x) * (%s) ]] normal
proc answer() { ret := 0.1; return };
|}
       constraint_)
    expected

let mixed_post constraints =
  Fmt.str
    "spec answer() [[ emp ]] [[ %s ]] normal proc answer() { ret := 0.0; return };"
    (String.concat " * " constraints)

let zero_witness name =
  [ Fmt.str "(ret == #%s)" name; Fmt.str "(0.0 v== -0.0 - #%s)" name ]

let decimal_witness name =
  [ Fmt.str "(0.1 == #%s)" name; Fmt.str "(#%s + 1.0 v== 1.1)" name ]

let mixed_constraints = zero_witness "x" @ decimal_witness "y"

let mixed_orders () =
  let rec permute prefix = function
    | [] -> check_call (mixed_post prefix) `Valid ()
    | rest ->
        List.iter
          (fun atom ->
            permute (atom :: prefix) (List.filter (( <> ) atom) rest))
          rest
  in
  permute [] mixed_constraints

let mixed_budget () =
  (* A valid assignment exists beyond the search limit. *)
  let constraints =
    List.init 7 (fun i -> zero_witness ("x" ^ string_of_int i))
    |> List.concat
  in
  check_call (mixed_post (constraints @ decimal_witness "y")) `Unsupported ()

let guarded_witness extra expected =
  check_call
    (Fmt.str
       {|
spec answer(xs) [[ (xs == #xs) * types(#xs : List) ]]
[[ (ret == #x) * (0.0 == -0.0 - #x) *
   ((#x v== -0.0) or (l-len(l-sub(#xs, 1i, 0i)) == 0i)) %s ]] normal
proc answer(xs) { ret := 0.0; return };
|}
       extra)
    expected

let lemma_argument ~nested ~unfold target expected () =
  with_total ~lemmas:[ "Pick" ] [ "answer"; "caller" ] @@ fun () ->
  let lemma, args =
    if nested then ("Pick(a) [[ emp ]] [[ (#neg v== #a) ]]", "(#w v== y)")
    else ("Pick(a,b) [[ emp ]] [[ (#neg v== (#a v== #b)) ]]", "y, #w")
  in
  let slots, result =
    run ~unfold
      (program
         (Fmt.str
            {|
lemma %s [existentials: #neg] [* *]
spec answer(y) [[ (y v== #y) * types(#y : Bool) ]] [[ (ret v== %s) ]] normal
proc answer(y) { apply Pick(%s) [bind: %s]; ret := y; return };
spec caller() [[ emp ]] [[ (ret v== %s) ]] normal
proc caller() { ret := "answer"(false); return };
|}
            lemma
            (if expected = `Valid then "#y" else "true")
            args target
            (if expected = `Valid then "false" else "true")))
  in
  match (expected, List.map Cases.verdict slots, result) with
  | `Capture, [ Unknown why; Unknown _; Proved ], Error (OperationError _) ->
      Alcotest.(check string)
        "reject the output before applying the lemma"
        "Unsupported totality proof: lemma application binders must be fresh."
        why
  | `Wrong, [ Unproved failure; Unknown _; Proved ], Error (OperationError _) ->
      Alcotest.(check string)
        "a fresh binder exposes the false postcondition"
        "Couldn't satisfy postcondition" failure.diagnostic.msg
  | `Valid, [ Proved; Proved; Proved ], Ok () -> ()
  | _, _, Error error -> Alcotest.failf "%a" Gillian_result.Error.pp error
  | _ -> Alcotest.fail "lemma argument capture changed the caller's verdict"

let unfold_argument target expected =
  check_call
    (Fmt.str
       {|
pure nounfold pred P(a : Bool) : (#neg v== a);
spec answer() [[ P(true) ]] [[ (ret v== true) ]] normal
proc answer() { unfold P((#w v== #w)) [bind: (%s := #neg)]; ret := true; return };
|}
       target)
    expected

let tests =
  List.map
    (fun (name, f) -> Alcotest.test_case name `Quick f)
    [
      ( "lemma output cannot capture a new argument",
        lemma_argument ~nested:false ~unfold:true "#w" `Capture );
      ( "lemma output cannot capture a nested argument",
        lemma_argument ~nested:true ~unfold:true "#w" `Capture );
      ( "nested argument stays fresh without unfolding",
        lemma_argument ~nested:true ~unfold:false "#w" `Capture );
      ( "fresh output leaves the false caller unsupported",
        lemma_argument ~nested:false ~unfold:true "#fresh" `Wrong );
      ( "fresh output preserves the true caller proof",
        lemma_argument ~nested:true ~unfold:true "#fresh" `Valid );
      ( "check unfold arguments before reduction",
        unfold_argument "#w" `Unsupported );
      ( "fresh unfold target accepts a reducible argument",
        unfold_argument "#fresh" `Valid );
      ( "negated exact comparison can require the original arithmetic witness",
        check_call
          {|
spec answer() [[ emp ]] [[ (ret == #x) * (0.0 == -0.0 - #x) * (not (#x v== 0.0)) ]] normal
proc answer() { ret := 0.0; return };
|}
          `Valid );
      ( "every candidate must satisfy the negated comparison",
        check_call
          {|
spec answer() [[ emp ]] [[ (ret == #x) * (0.0 == -0.0 - #x) * (not (#x v== 0.0)) * (not (#x v== -0.0)) ]] normal
proc answer() { ret := 0.0; return };
|}
          `Wrong );
      ( "exact arithmetic through an alias",
        check_call
          {|
spec answer() [[ emp ]] [[ (ret == #x) * (#x v== #y) * (-0.0 - #y v== 0.0) ]] normal
proc answer() { ret := 0.0; return };
|}
          `Valid );
      ( "reversed exact arithmetic through an alias",
        check_call
          {|
spec answer() [[ emp ]] [[ (ret == #x) * (#x v== #y) * (0.0 v== -0.0 - #y) ]] normal
proc answer() { ret := 0.0; return };
|}
          `Valid );
      ( "arithmetic determines the zero sign",
        witness "ret == #w" "-0.0 - #w v== 0.0" `Valid );
      ( "reversed arithmetic determines the zero sign",
        witness "ret == #w" "0.0 v== -0.0 - #w" `Valid );
      ( "both sign choices must respect exact constraints",
        witness "ret v== #w" "0.0 v== -0.0 - #w" `Wrong );
      ( "both choices must check the return value",
        witness "ret == #w" "1.0 v== -0.0 - #w" `Wrong );
      ( "direct witness before floating inverse",
        rounded_witness "#x + 1.0 v== 1.1" `Valid );
      ( "direct witness before reversed floating inverse",
        rounded_witness "1.1 v== #x + 1.0" `Valid );
      ( "check floating equality after binding",
        rounded_witness "#x + 1.0 v== 1.2" `Wrong );
      ("independent witness orders in all permutations", mixed_orders);
      ( "a shared comparison waits for both witnesses",
        check_call (mixed_post ("(#x < #y)" :: mixed_constraints)) `Valid );
      ( "mixed orders check a false relation between groups",
        check_call (mixed_post ("(#y < #x)" :: mixed_constraints)) `Wrong );
      ( "mixed orders preserve exact aliases",
        check_call
          (mixed_post
             ([ "(ret == #a)"; "(#a v== #x)"; "(0.0 v== -0.0 - #x)" ]
             @ decimal_witness "y"))
          `Valid );
      ( "mixed orders still check the sign",
        check_call (mixed_post ("(#x v== 0.0)" :: mixed_constraints)) `Wrong );
      ( "mixed orders still check the decimal",
        check_call (mixed_post ("(#y v== 0.3)" :: mixed_constraints)) `Wrong );
      ( "mixed orders cannot assign a shared witness twice",
        check_call (mixed_post (zero_witness "x" @ decimal_witness "x")) `Wrong );
      ("mixed witness search limit", mixed_budget);
      ( "a witness can short-circuit an undefined expression",
        guarded_witness "" `Valid );
      ( "mixed orders can short-circuit an undefined expression",
        guarded_witness "* (0.1 == #y) * (#y + 1.0 v== 1.1)" `Valid );
      ( "a mandatory undefined expression still fails",
        guarded_witness "* (#x v== 0.0)" `Wrong );
      ( "lemma supplies the only postcondition witness",
        bound_witness "1i" "0i" "(ret i< #w)" `Valid );
      ( "late lemma witness constrains the result",
        bound_witness "1i" "2i" "(ret i< #w)" `Wrong );
      ( "explicit unfold supplies a witness through an alias",
        check_call
          {|
pure nounfold pred P(a : Int) : (#n v== a);
spec answer() [[ P(1i) ]] [[ (#w v== #x) * (ret i< #x) ]] normal
proc answer() { unfold P(1i) [bind: (#w := #n)]; ret := 0i; return };
|}
          `Valid );
      ( "intermediate witness keeps a lemma binding",
        bound_witness "-0.0" "0.0" "(ret == #x) * (#x v== #w)" `Valid );
      ( "intermediate witness keeps a reversed lemma binding",
        bound_witness "-0.0" "0.0" "(ret == #x) * (#w v== #x)" `Valid );
      ( "exact comparison through a witness still checks the sign",
        bound_witness "-0.0" "0.0" "(ret v== #x) * (#x v== #w)" `Wrong );
      ( "numeric comparison keeps a lemma witness",
        bound_witness "-0.0" "0.0" "(ret == #w)" `Valid );
      ( "numeric comparison with the witness on the left",
        bound_witness "-0.0" "0.0" "(#w == ret)" `Valid );
      ( "numeric comparison with a positive zero witness",
        bound_witness "0.0" "-0.0" "(ret == #w)" `Valid );
      ( "exact comparison distinguishes the two zeros",
        bound_witness "-0.0" "0.0" "(ret v== #w)" `Wrong );
      ( "numeric comparison still checks the witness",
        bound_witness "-0.0" "1.0" "(ret == #w)" `Wrong );
      ( "numeric comparison rejects a NaN witness",
        bound_witness "nan" "nan" "(ret == #w)" `Wrong );
      ( "exact comparison accepts a NaN witness",
        bound_witness "nan" "nan" "(ret v== #w)" `Valid );
      ( "label keeps a post-only witness local during verification",
        check_call
          {|
spec answer() <chosen: #w> [[ emp ]] [[ (ret == #w) ]] normal
proc answer() { ret := 0i; return };
|}
          `Valid );
      ( "label retains a precondition witness during verification",
        check_call
          {|
spec answer(y) <chosen: #w> [[ (y v== #w) * types(#w : Int) ]] [[ (ret == #w) ]] normal
proc answer(y) { ret := 0i; return };
|}
          `Wrong );
      ( "no substitution keeps a post-only witness local",
        omitted_witness "" `Mismatch );
      ( "partial substitution keeps a post-only witness local",
        omitted_witness "use_subst [chosen - #u: 1i]" `Mismatch );
      ( "direct post-only substitution is unsupported",
        omitted_witness "use_subst [chosen - #w: 1i]" `Unsupported );
      ( "unused label witness cannot capture a helper argument",
        check_call ~procs:[ "answer"; "helper" ]
          {|
spec helper(y) <chosen: #lvar_y> [[ emp ]] [[ (ret == 0i) ]] normal
proc helper(y) { ret := 0i; return };
spec answer() [[ emp ]] [[ (ret == 0i) ]] normal
proc answer() { ret := "helper"(1i) use_subst [chosen - #lvar_y: 0i]; return };
|}
          `Valid );
      ( "lemma output cannot change an input or its caller",
        lemma_output "#lvar_0" "0i" `Unsupported );
      ("fresh lemma output", lemma_output "#fresh" "y" `Valid);
      ( "lemma output cannot overwrite an implicit parameter",
        check_call ~lemmas:[ "Pick"; "Claim" ]
          (pick
         ^ {|
lemma Claim(lvar_0) [[ types(lvar_0 : Int) ]] [[ (#lvar_0 == 0i) ]]
[* apply Pick() [bind: #lvar_0] *]
|}
         ^ answer)
          `Unsupported );
      ( "duplicate lemma output",
        check_call ~lemmas:[ "Pair" ]
          {|
lemma Pair() [[ emp ]] [[ (#u == 0i) * (#v == 0i) ]] [existentials: #u, #v] [* *]
spec answer() [[ emp ]] [[ (ret == 0i) ]] normal
proc answer() { apply Pair() [bind: #z, #z]; ret := 0i; return };
|}
          `Unsupported );
      ( "unfold output cannot change an input",
        unfold_output "#lvar_0" "0i" `Unsupported );
      ("fresh unfold output", unfold_output "#fresh" "y" `Valid);
      ( "summary substitution cannot choose a post-only witness",
        substitution "[[ (x == 0i) ]] [[ (ret == #w) ]] normal"
          "(0i) use_subst [foo - #w: 1i]" `Unsupported );
      ( "summary substitution requires the right label",
        substitution labelled "(1i) use_subst [other - #w: 1i]" `Unsupported );
      ( "declared precondition substitution",
        substitution labelled "(1i) use_subst [chosen - #w: 1i]" `Valid );
      ( "summary substitution stays in its own case",
        substitution
          ("[[ (x == 0i) ]] [[ (ret == #w) ]] normal; " ^ labelled)
          "(0i) use_subst [chosen - #w: 1i]" `Mismatch );
      ( "declared label cannot supply an undeclared witness",
        substitution
          "<chosen: #unused> [[ (x == 0i) ]] [[ (ret == #w) ]] normal"
          "(0i) use_subst [chosen - #w: 1i]" `Unsupported );
      ( "duplicate substitution",
        substitution labelled "(1i) use_subst [chosen - #w: 1i, #w: 1i]"
          `Unsupported );
      ( "declared unused substitution",
        substitution
          "<chosen: #unused> [[ (x == 1i) ]] [[ (ret == 1i) ]] normal"
          "(1i) use_subst [chosen - #unused: 0i]" `Valid );
      ( "matching labelled case with unrelated alternative",
        substitution
          ("[[ (x == 0i) ]] [[ (ret == #w) ]] normal; " ^ labelled)
          "(1i) use_subst [chosen - #w: 1i]" `Valid );
      ( "duplicate unfold output",
        check_call
          {|
pure nounfold pred P(y : Int) : (#u == 0i) * (#v == 0i);
spec answer(y) [[ (y == 0i) * P(y) ]] [[ (ret == 0i) ]] normal
proc answer(y) { unfold P(y) [bind: (#z := #u) and (#z := #v)]; ret := 0i; return };
|}
          `Unsupported );
      ( "binder-only names stay reserved",
        fun () ->
          let vars =
            Prog.internal_lvars
              (program
                 {|
proc answer(y) {
  apply Pick() [bind: #lvar_0];
  unfold P(y) [bind: (#lvar_1 := #w)];
  ret := 0i; return
};
|})
          in
          List.iter
            (fun name ->
              Alcotest.(check bool) name true (Containers.SS.mem name vars))
            [ "#lvar_0"; "#lvar_1" ] );
      ( "location-like logical input retains its equality",
        check_call
          {|
spec answer(y) [[ (y v== #loc_0) * types(#loc_0 : Int) * (#loc_0 == 0i) ]]
[[ (ret == 0i) ]] normal
proc answer(y) { ret := y; return };
|}
          `Valid );
      ( "exact witness after numeric equality",
        witness "ret == #w" "#w v== -0.0" `Valid );
      ("numeric equality reversed", witness "#w == ret" "#w v== -0.0" `Valid);
      ("exact witness reversed", witness "ret == #w" "-0.0 v== #w" `Valid);
      ( "exact witness must still satisfy numeric equality",
        witness "ret == #w" "#w v== 1.0" `Wrong );
      ( "unfolded local on left of numeric equality",
        signed_zero_precondition true );
      ( "boolean input remains arbitrary",
        boolean_input ~unfold:true ~constrained:false );
      ( "folded boolean input remains arbitrary",
        boolean_input ~unfold:false ~constrained:false );
      ( "known true input proves redundant post",
        boolean_input ~unfold:true ~constrained:true );
      ("all expansions share the original input", expanded_inputs);
      ("unused predicate argument stays fixed", unused_predicate_input);
      ( "invalid identity blocks caller",
        rigid_identity ~unfold:true ~correct:false );
      ( "invalid folded identity blocks caller",
        rigid_identity ~unfold:false ~correct:false );
      ( "valid identity supports caller",
        rigid_identity ~unfold:true ~correct:true );
      ("implicit lemma input is fixed", rigid_lemma ~unfold:true ~correct:false);
      ( "implicit folded lemma input is fixed",
        rigid_lemma ~unfold:false ~correct:false );
      ("valid lemma keeps its input", rigid_lemma ~unfold:true ~correct:true);
      ("post reduction preserves input", rigid_constraint ~unfold:true);
      ("folded post reduction preserves input", rigid_constraint ~unfold:false);
      ("only precondition bindings are inputs", input_scope);
      ("anonymous variables without source positions", wildcard_expression);
      ("wildcards after an explicit name", wildcard false);
      ("wildcards before an explicit name", wildcard true);
      ("empty action simplification first", vanished_before_action false false);
      ("empty action simplification last", vanished_before_action true false);
      ( "empty action simplification alongside failure",
        vanished_before_action true true );
      ( "exact NaN binding",
        nan_substitution
          "(y v== #lvar_0) * types(#lvar_0 : Num) * (#lvar_0 v== nan)" );
      ( "unfolded NaN binding",
        nan_substitution "(y v== #a) * types(#a : Num) * P(#a)" );
      ("unfolding avoids implicit lemma binding", unfolding_avoids_lemma_param);
      ( "predicate argument shadows a later formal",
        predicate_arguments "P(y,true)" );
      ( "predicate argument via logical variable",
        predicate_arguments "(y == #n) * types(#n : Int) * P(#n,true)" );
      ("store name already in precondition", distinct_store_variable "#lvar_x");
      ("store name control", distinct_store_variable "#j");
      ("restore allocated names after interruption", scoped_names);
      ("predicate unfolding avoids an input name", unfolding_avoids_input);
      ( "unfolding preserves opposite signed zeros",
        signed_zero_precondition false );
      ("cycle breaker avoids an input name", cyclic_store_variable);
      ("recursive lemma support", recursive_lemma);
      ("logical sibling after unsupported command", mixed_lemma);
      ("successful and unsupported paths", incomplete_execution);
      ("induction depends on failed base", recursive_cases false);
      ("reordered induction depends on failed base", recursive_cases true);
      ("failed post alongside unsupported path", mixed_execution false false);
      ("unsupported path alongside failed post", mixed_execution true false);
      ("failed assertion alongside unsupported path", mixed_execution false true);
      ("unsupported path alongside failed assertion", mixed_execution true true);
      ("no plans for wholly vacuous summaries", empty_plans);
      ("missing requested procedure", missing false);
      ("missing requested lemma", missing true);
      ("procedure expansion", split);
      ("explicit unfold with live alternative", explicit_unfold 0);
      ("explicit unfold without outcomes", explicit_unfold 2);
      ("vacuous lemma", vacuous_lemma);
      ("summary scope after pruning", scoped_summary);
      ("empty group", empty_group);
      ("checked pruning", pruned);
      ("lost normalization sibling", lost_sibling `Normalization);
      ("required precondition query unresolved", lost_sibling `Budget);
      ("normalization loss", simplification_loss `Normalization);
      ("final simplification loss", simplification_loss `Final);
      ("exploration budget", exhaustion);
      ("pass with empty match", mixed (Some (0, `Empty)) "(ret == #x)" `Unknown);
      ( "pass with unsupported sibling",
        mixed (Some (1, `Unsupported)) "(ret == #x)" `Unknown );
      ("pass with failure", mixed None "(ret i< 10i)" `Failed);
      ( "failure before solver exhaustion",
        mixed (Some (1, `Budget)) "(ret i< 10i)" `Failed );
      ( "failure after solver exhaustion",
        mixed (Some (0, `Budget)) "(ret i< 10i)" `Failed );
      ("contradiction", contradiction true);
      ("contradiction without unfolding", contradiction false);
      ("unproved support", support "emp");
      ("vacuous support", support "(0i == 1i)");
      ("imported predicate clauses retain source order", imported_predicate_clauses);
      ("duplicate axioms before case selection", duplicate_axioms);
      ("conflicting predicate arities in direct input", conflicting_predicate_arities);
      ("sibling predicate modifiers", sibling_modifiers);
      ("local sibling source order", sibling_source_order);
      ("direct verification covers imported siblings", direct_sibling_proofs);
      ("direct plans cover all siblings", direct_sibling_plans);
      ("undeclared input at verifier entry", undeclared_input);
      ("direct AST input scope", direct_input_scope);
      ("cyclic predicate input scope", cyclic_input_scope);
      ("source validation without policy", source_validation);
      ("recheck after an empty expansion", recheck_source_owner);
      ("restricted normalization store", restricted_store);
      ("instantiated input before pruning", instantiated_input);
      ("normalized procedure input identities", normalized_inputs);
      ("altered procedure entry store", altered_entry_store);
      ("expanded inputs at verifier entry", expanded_verifier_input);
      ("raised normalization failure", failed_normalization);
      ("invalid final local", failed_final_local);
      ("failed middle matching plan", failed_plan);
      ("undefined entry variant", failed_rank);
      ("exception after passing state", later_failure false);
      ("exception after failure with model", later_failure true);
      ("skipped middle case", skipped);
      ("explicit exclusion", excluded);
      ("failed and recovered postconditions", postconditions);
      ("forward execution", fun () -> reorder false);
      ("reverse execution", fun () -> reorder true);
      ("two lemma cases", fun () -> lemma_cases true);
      ("two lemma cases without unfolding", fun () -> lemma_cases false);
      ( "exact variants track nested iterations independently",
        check_call
          {|
spec answer()
[[ emp ]] [[ (ret == 4i) ]] normal
proc answer() {
  ret := 0i; n := 2i;
outer: variant(n); goto [n i> 0i] start done;
start: m := 2i;
inner: variant(m); goto [m i> 0i] step next;
step: ret := ret i+ 1i; m := m i- 1i; goto inner;
next: n := n i- 1i; goto outer;
done: return
};
|}
          `Valid );
      ( "exact variants reject a negative final rank",
        check_call
          {|
spec answer()
[[ emp ]] [[ (ret == 1i) ]] normal
proc answer() {
  n := 1i;
head: variant(n); goto [n i> 0i] step done;
step: n := n i- 2i; goto head;
done: ret := 1i; return
};
|}
          `Wrong );
      ( "symbolic iteration counts require an inductive proof",
        check_call
          {|
spec answer(n)
[[ (n == #n) * types(#n : Int) ]] [[ (ret == 0i) ]] normal
proc answer(n) {
head: variant(n); goto [n i> 0i] step done;
step: n := n i- 1i; goto head;
done: ret := 0i; return
};
|}
          `Unsupported );
      ( "a standalone variant must head a loop",
        check_call
          {|
spec answer()
[[ emp ]] [[ (ret == 0i) ]] normal
proc answer() { variant(1i); ret := 0i; return };
|}
          `Unsupported );
      ( "inductive frames restore inside exact iterations",
        check_call
          {|
spec answer()
[[ emp ]] [[ (ret == 2i) ]] normal
proc answer() {
  ret := 0i; n := 2i;
outer: variant(n); goto [n i> 0i] start done;
start: m := 2i;
inner: invariant ((0i i<= m) * types(m : Int)) [bind: m] variant(m);
  goto [m i> 0i] step next;
step: m := m i- 1i; goto inner;
next: ret := ret i+ 1i; n := n i- 1i; goto outer;
done: return
};
|}
          `Valid );
    ]
