open Gillian.Gil_syntax
module Gamma = Gillian.Symbolic.Type_env
module Solver = Gillian.Logic.FOSolver
module Reduction = Gillian.Logic.Reduction
module Totality = Engine.Totality
module Config = Gillian.Utils.Config

exception Required_unknown

let with_total f () =
  let saved = !Config.Verification.total in
  Config.Verification.total := true;
  Fun.protect ~finally:(fun () -> Config.Verification.total := saved) f

let index = Expr.LVar "#domain_index"
let xs = Expr.LVar "#domain_xs"
let unrelated = Expr.LVar "#domain_unrelated"
let fact e = Asrt.definedness ~fact:true e
let value e = Asrt.definedness ~fact:false e
let typ e t = Expr.BinOp (Expr.UnOp (TypeOf, e), Equal, Expr.Lit (Type t))
let at = Expr.BinOp (xs, LstNth, Expr.int 0)

let check ?(unknown = false) ?(unknown_before_type = false)
    ?(observe_assertion = fun _ _ -> ())
    ?(observe_assume = fun _ _ _ -> ()) bindings facts obligations =
  let gamma = Gamma.init () in
  List.iter (fun (n, t) -> Gamma.update gamma n t) bindings;
  let calls = ref 0 in
  let evaluate facts e =
    Reduction.reduce_lexpr ~gamma ~pfs:(Engine.PFS.of_list facts) e
  in
  let assertion facts e =
    observe_assertion facts e;
    if unknown_before_type && Expr.equal e (typ index Type.NumberType)
       && not (List.exists (Expr.equal (typ index Type.NumberType)) facts) then
      raise Required_unknown;
    Solver.check_entailment Utils.Containers.SS.empty (Engine.PFS.of_list facts)
      [e] gamma
  in
  let assume facts ready =
    incr calls;
    if unknown then raise Required_unknown;
    let next =
      if Solver.check_satisfiability (ready @ facts) gamma then
        Some (ready @ facts)
      else None
    in
    observe_assume facts ready next;
    next
  in
  Totality.check_assertion_production ~evaluate ~assertion ~assume facts obligations;
  !calls

let already_defined () =
  let calls = check ~unknown:true
    ["#domain_index", Type.NumberType; "#domain_unrelated", Type.BooleanType]
    [] [fact unrelated; value (Expr.UnOp (NumberToUtf16, index))] in
  Alcotest.(check int) "already defined conversion needs no consistency query" 0 calls

let needs_fact () =
  let calls = check [] []
    [fact (typ index Type.NumberType); value (Expr.UnOp (NumberToUtf16, index))] in
  Alcotest.(check int) "new checked type fact is still established" 1 calls

let expect_domain_rejection label run =
  match run () with
  | _ -> Alcotest.fail "undefined expression was accepted"
  | exception Gillian.Utils.Gillian_result.Exc.Gillian_error (AnalysisFailures [{msg; _}]) ->
      Alcotest.(check bool) label true
        (String.starts_with ~prefix:"Produced assertion is not proved defined:" msg)

let missing_domain () =
  expect_domain_rejection "missing Number domain is rejected" (fun () ->
    check [] [] [value (Expr.UnOp (NumberToUtf16, index))])

let no_self_justification () =
  expect_domain_rejection "unchecked indexing cannot justify its own domain" (fun () ->
    check ["#domain_xs", Type.ListType] []
      [fact (Expr.BinOp (at, Equal, Expr.int 7)); value at])

let required_unknown () =
  Alcotest.check_raises "required consistency unknown still escapes"
    Required_unknown (fun () -> ignore (check ~unknown:true [] []
      [fact (typ index Type.NumberType); value (Expr.UnOp (NumberToUtf16, index))]))

let type_before_dependent_fact () =
  let calls = check ~unknown_before_type:true [] []
    [fact (Expr.UnOp (IsInt, index)); fact (typ index Type.NumberType);
     value (Expr.UnOp (NumberToUtf16, index))] in
  Alcotest.(check int) "type fact precedes dependent domain queries" 1 calls

let tests = List.map (fun (name, f) -> Alcotest.test_case name `Quick (with_total f))
  ["existing value domain", already_defined; "new type fact", needs_fact;
   "missing domain", missing_domain; "no self justification", no_self_justification;
   "required unknown", required_unknown;
   "type before dependent fact", type_before_dependent_fact]

(* These exercise the real metadata preparation, not execution or rank descent.
   Conditions remain symbolic: both ordinary and exceptional edges must count. *)
let cfg_invariant =
  Cmd.Logic (LCmd.SL (SLCmd.Invariant ([], [], Some (Expr.int 0))))

let cfg_proc name commands : (Annot.Basic.t, int) Proc.t =
  { proc_name = name; proc_source_path = None; proc_internal = false;
    proc_body = Array.mapi
      (fun i cmd -> (Annot.Basic.make_basic (), Some i, cmd)) commands;
    proc_params = []; proc_spec = None; proc_aliases = []; proc_calls = [];
    proc_display_name = None; proc_hidden = false }

let cfg_prepare proc =
  let predecessors = Hashtbl.create 16 in
  let incoming = Hashtbl.create 16 in
  Array.iteri (fun i (_, _, cmd) ->
    List.iter (fun j ->
      let selected = Option.value ~default:0 (Hashtbl.find_opt incoming j) in
      Hashtbl.add predecessors (proc.Proc.proc_name, i, j) selected;
      Hashtbl.replace incoming j (selected + 1)) (Cmd.successors cmd i))
    proc.proc_body;
  let snapshot = Array.copy proc.proc_body in
  let predecessor_snapshot = Hashtbl.copy predecessors in
  let unchanged () =
    Alcotest.(check bool) "input body, PHIs and annotations unchanged" true
      (snapshot = proc.proc_body);
    Alcotest.(check int) "predecessor count unchanged"
      (Hashtbl.length predecessor_snapshot) (Hashtbl.length predecessors);
    Hashtbl.iter (fun key value ->
      Alcotest.(check (option int)) "incoming predecessor index unchanged"
        (Some value) (Hashtbl.find_opt predecessors key)) predecessor_snapshot
  in
  Fun.protect ~finally:unchanged (fun () ->
    Totality.prepare_loops ~set_loop_info:Annot.Basic.set_loop_info
      ~macros:(Hashtbl.create 0) ~predecessors proc)

let cfg_accept name commands expected =
  let proc = cfg_proc name commands in
  let prepared = cfg_prepare proc in
  Alcotest.(check int) "body length preserved" (Array.length commands)
    (Array.length prepared.proc_body);
  Array.iteri (fun i (annot, label, cmd) ->
    let _, original_label, original_cmd = proc.proc_body.(i) in
    Alcotest.(check bool) "original command/PHI and label preserved" true
      (label = original_label && cmd = original_cmd);
    Alcotest.(check (list string)) ("loop metadata at " ^ string_of_int i)
      (expected i) (Annot.Basic.get_loop_info annot)) prepared.proc_body

let cfg_reject name reason commands =
  match cfg_prepare (cfg_proc name commands) with
  | _ -> Alcotest.fail "reachable unsupported loop was accepted"
  | exception Gillian.Utils.Gillian_result.Exc.Gillian_error (OperationError msg) ->
      Alcotest.(check string) "exact totality rejection"
        ("Unsupported totality proof: " ^ name ^ reason) msg

let cfg_post_throw () =
  let empty = Expr.Lit Literal.Empty in
  [| Cmd.Goto 4; Cmd.Goto 12;
     Cmd.Assignment ("dead_completion", empty); Cmd.Goto 8;
     Cmd.PhiAssignment ["completion", [empty; empty]]; cfg_invariant;
     Cmd.GuardedGoto (Expr.PVar "loop", 7, 11);
     Cmd.GuardedGoto (Expr.PVar "throw_now", 1, 8);
     Cmd.PhiAssignment ["merge_completion", [empty; empty]];
     Cmd.Skip; Cmd.Goto 4; Cmd.ReturnNormal; Cmd.ReturnError |]

let cfg_reachable_metadata () =
  let name = "post_throw" in
  cfg_accept name (cfg_post_throw ())
    (fun i -> if i >= 4 && i <= 10 then [name ^ "#ranked-loop-5"] else []);
  (* Dead cycles must neither acquire loop metadata nor reject a reachable
     acyclic procedure. The ranked case also checks the final invariant gate. *)
  cfg_accept "dead_unranked" [|Cmd.Goto 1; Cmd.ReturnNormal; Cmd.Goto 2|]
    (fun _ -> []);
  cfg_accept "dead_ranked"
    [|Cmd.Goto 1; Cmd.ReturnNormal; cfg_invariant; Cmd.Goto 2|]
    (fun _ -> []);
  cfg_accept "entry_zero"
    [|cfg_invariant; Cmd.GuardedGoto (Expr.PVar "loop", 2, 3);
      Cmd.Goto 0; Cmd.ReturnNormal|]
    (fun i -> if i < 3 then ["entry_zero#ranked-loop-0"] else [])

let cfg_reachable_guards () =
  let bypass = " has an entry bypassing its ranked header." in
  let conditional = cfg_post_throw () in
  conditional.(0) <- Cmd.GuardedGoto (Expr.PVar "bypass", 3, 4);
  cfg_reject "conditional_bypass" bypass conditional;
  let exceptional = cfg_post_throw () in
  exceptional.(0) <- Cmd.call ~error:3 "result" (Expr.string "may_throw") [];
  exceptional.(1) <- Cmd.Goto 4;
  exceptional.(7) <- Cmd.GuardedGoto (Expr.PVar "throw_now", 12, 8);
  cfg_reject "exceptional_bypass" bypass exceptional;
  let missing = cfg_post_throw () in
  missing.(5) <- Cmd.Skip;
  cfg_reject "missing_rank"
    " has a control-flow cycle without a ranked invariant header." missing;
  cfg_reject "reachable_unmatched"
    " contains an operation outside the totality fragment: invariant."
    [|cfg_invariant; Cmd.ReturnNormal|]

let cfg_nested_metadata () =
  let commands =
    [|cfg_invariant; Cmd.GuardedGoto (Expr.PVar "outer", 2, 9);
      Cmd.Goto 3; cfg_invariant;
      Cmd.GuardedGoto (Expr.PVar "inner", 5, 7); Cmd.Skip; Cmd.Goto 3;
      Cmd.Skip; Cmd.Goto 0; Cmd.ReturnNormal|] in
  cfg_accept "nested" commands (fun i ->
    if i = 9 then []
    else if i >= 3 && i <= 6 then
      ["nested#ranked-loop-3"; "nested#ranked-loop-0"]
    else ["nested#ranked-loop-0"]);
  (* Node 2 is outside the child SCC but globally reachable through its parent.
     Its second symbolic edge must still prevent an entry below the header. *)
  commands.(2) <- Cmd.GuardedGoto (Expr.PVar "inner_bypass", 3, 5);
  cfg_reject "nested_bypass" " has an entry bypassing its ranked header."
    commands

let tests = tests @ List.map (fun (name, f) ->
  Alcotest.test_case name `Quick (with_total f))
  ["reachable loop metadata post-throw PHIs and dead cycles", cfg_reachable_metadata;
   "reachable loop guards retain conditional and exception edges", cfg_reachable_guards;
   "nested loop metadata retains globally reachable parent entries", cfg_nested_metadata]

(* The observer injects only a required-query failure, never a truth value.
   All other domain checks and every consistency check use the real solver. *)
let mentions_domain_list expression =
  let found = ref false in
  ignore (Expr.map_opt (fun e ->
    if Expr.equal e xs then found := true;
    (Some e, true)) None expression);
  !found

let staged_number_fixture () =
  let current = Expr.LVar "#domain_current" in
  let predecessor = Expr.BinOp
    (Expr.BinOp (index, FPlus, Expr.num 1.), FMinus, Expr.num 1.) in
  let cast e = Expr.UnOp (NumToInt, e) in
  let length = Expr.UnOp (LstLen, xs) in
  let bound = Expr.BinOp (cast index, ILessThan, length) in
  let lookup = Expr.BinOp (xs, LstNth, cast predecessor) in
  let lookup_fact = Expr.BinOp (current, ValueEqual, lookup) in
  let bindings = ["#domain_index", Type.NumberType;
    "#domain_xs", Type.ListType; "#domain_current", Type.Utf16Type] in
  let facts = [Expr.UnOp (IsInt, index);
    Expr.BinOp (Expr.num 0., FLessThanEqual, index);
    Expr.BinOp (index, FLessThanEqual, Expr.num 100.);
    Expr.BinOp (predecessor, Equal, index)] in
  let gamma = Gamma.init () in
  List.iter (fun (name, typ) -> Gamma.update gamma name typ) bindings;
  let reduce = Reduction.reduce_lexpr ~gamma ~pfs:(Engine.PFS.of_list facts) in
  let finite_query = reduce (Expr.BinOp
    (Expr.num (-.Float.max_float), FLessThanEqual, index)) in
  (* This is a genuinely solver-assisted round, not an already-quick type test.
     The old fold reaches the dependent domain before staging the checked bound,
     even if the independent bound occurs first in the input. *)
  Alcotest.(check bool) "cast domain is not a quick literal" false
    (Expr.equal finite_query Expr.true_ || Expr.equal finite_query Expr.false_);
  Alcotest.(check bool) "cast domain does not mention the list" false
    (mentions_domain_list finite_query);
  Alcotest.(check bool) "lookup still has a pending list-domain request" true
    (mentions_domain_list (reduce
      (Expr.BinOp (cast predecessor, ILessThan, length))));
  (bindings, facts, bound, lookup, lookup_fact, finite_query)

let staged_number_bound () =
  let bindings, facts, bound, lookup, lookup_fact, _ = staged_number_fixture () in
  List.iter (fun (label, pending) ->
    let premature = ref false in
    let staged = ref 0 in
    let bound_staged = ref 0 in
    let lookup_staged = ref 0 in
    let lookup_pending = List.exists (fun obligation ->
      match Asrt.as_definedness obligation with
      | Some (true, e) -> Expr.equal e lookup_fact
      | _ -> false) pending in
    let observe_assertion scratch condition =
      if mentions_domain_list condition
         && not (List.exists (Expr.equal bound) scratch) then (
        premature := true;
        raise Required_unknown)
    in
    let observe_assume scratch ready next =
      Alcotest.(check bool) (label ^ " each checked stage has a real consistent state") true
        (Option.is_some next);
      if List.equal Expr.equal ready [bound] then (
        Alcotest.(check int) (label ^ " the bound is the first stage") 0 !staged;
        Alcotest.(check int) (label ^ " the bound is not restaged") 0 !bound_staged;
        incr bound_staged)
      else (
        Alcotest.(check bool) (label ^ " a lookup fact is actually pending") true lookup_pending;
        Alcotest.(check bool) (label ^ " only that checked lookup may follow") true
          (List.equal Expr.equal ready [lookup_fact]);
        Alcotest.(check int) (label ^ " the bound was already staged") 1 !bound_staged;
        Alcotest.(check bool) (label ^ " old scratch already contains the bound") true
          (List.exists (Expr.equal bound) scratch);
        Alcotest.(check int) (label ^ " the lookup is not restaged") 0 !lookup_staged;
        incr lookup_staged);
      incr staged
    in
    let calls = check ~observe_assertion ~observe_assume bindings facts
      pending in
    Alcotest.(check bool) (label ^ " no premature list-domain request") false !premature;
    Alcotest.(check int) (label ^ " exact bound staging was observed once") 1 !bound_staged;
    Alcotest.(check int) (label ^ " calls equal observed real stages") !staged calls;
    if not lookup_pending then
      Alcotest.(check int) (label ^ " value-only case stages only the bound") 1 calls)
    ["lookup first", [fact lookup_fact; fact bound; value lookup];
     "bound first", [fact bound; fact lookup_fact; value lookup];
     "value only, bound first", [fact bound; value lookup];
     "value only, value first", [value lookup; fact bound]]

let staged_missing_bound () =
  let bindings, facts, _, lookup, _, _ = staged_number_fixture () in
  let pending = [fact (Expr.UnOp (IsInt, index)); value lookup] in
  List.iter (fun obligations ->
    expect_domain_rejection "missing symbolic list bound stays rejected" (fun () ->
      check bindings facts obligations)) [pending; List.rev pending]

let staged_no_self_justification () =
  let bindings, facts, _, lookup, lookup_fact, _ = staged_number_fixture () in
  let pending = [fact lookup_fact; value lookup] in
  List.iter (fun obligations ->
    expect_domain_rejection "pending lookup fact cannot provide its own bound" (fun () ->
      check bindings facts obligations)) [pending; List.rev pending]

let staged_required_unknown () =
  let bindings, facts, bound, lookup, lookup_fact, finite_query = staged_number_fixture () in
  List.iter (fun pending ->
    let reached = ref false in
    let observe_assertion _ condition =
      if Expr.equal condition finite_query then (reached := true; raise Required_unknown)
    in
    Alcotest.check_raises "required cast-domain unknown still escapes"
      Required_unknown (fun () -> ignore (check ~observe_assertion bindings facts
        (pending @ [value lookup])));
    Alcotest.(check bool) "required cast-domain query was reached" true !reached)
    [[fact lookup_fact; fact bound]; [fact bound; fact lookup_fact]]

let staged_infeasible_bound () =
  let bindings, facts, bound, lookup, lookup_fact, _ = staged_number_fixture () in
  let facts = Expr.BinOp (Expr.UnOp (LstLen, xs), ILessThanEqual, Expr.int 0) :: facts in
  List.iter (fun pending ->
    let observe_assume _ ready next =
      Alcotest.(check bool) "only the independently checked bound is assumed" true
        (List.equal Expr.equal ready [bound]);
      Alcotest.(check bool) "real solver rejects the contradictory scratch state" true
        (Option.is_none next)
    in
    let calls = check ~observe_assume bindings facts (pending @ [value lookup]) in
    Alcotest.(check int) "checked contradictory bound is genuine infeasibility" 1 calls)
    [[fact lookup_fact; fact bound]; [fact bound; fact lookup_fact]]

let tests = tests @ List.map (fun (name, f) ->
  Alcotest.test_case name `Quick (with_total f))
  ["symbolic Number bound precedes nested predecessor lookup in both orders", staged_number_bound;
   "symbolic Number lookup without its list bound is rejected", staged_missing_bound;
   "symbolic Number lookup cannot justify its pending domain", staged_no_self_justification;
   "required staged Number cast unknown propagates in both orders", staged_required_unknown;
   "staged contradictory Number bound retains genuine infeasibility", staged_infeasible_bound]

module Unfold_diagnostic = Engine.Matcher.Unclassified_unfold_diagnostic

let diagnostic_message ?site ~assertion ~kind print =
  match Unfold_diagnostic.message ?site ~assertion ~kind print with
  | Some text -> text
  | None -> Alcotest.fail "bounded diagnostic formatting failed"

let unfold_diagnostic_atom () =
  let atom = Asrt.Types [(at, Type.ObjectType)] in
  let text = diagnostic_message
      ~site:("S05SuccessForest", 7, Some "negative_after_root")
      ~assertion:3 ~kind:"types" (fun fmt -> Asrt.pp_atom fmt atom) in
  Alcotest.(check bool) "preserve scalar site and zero-based atom index" true
    (String.starts_with ~prefix:("UNCLASSIFIED_UNFOLD_ASSERTION predicate=S05SuccessForest " ^
      "definition=7 label=negative_after_root assertion=3 kind=types truncated=false text=\"") text);
  Alcotest.(check bool) "whole scalar record stays bounded" true
    (String.length text <= 2048)

let unfold_diagnostic_bound () =
  let reached_after_flush = ref false in
  let text = diagnostic_message ~site:(String.make 128 'p', max_int, Some (String.make 128 'l'))
      ~assertion:max_int ~kind:"types" (fun fmt ->
        Format.pp_print_string fmt (String.make 4096 '\255');
        Format.pp_print_flush fmt ();
        reached_after_flush := true) in
  Alcotest.(check bool) "stop the formatter at its raw byte cap" false !reached_after_flush;
  Alcotest.(check bool) "escaped worst-case record stays below2KiB" true
    (String.length text <= 2048);
  Alcotest.(check bool) "bounded text retains its first field" true
    (String.contains text '\\');
  Alcotest.(check bool) "no physical newline in scalar record" false
    (String.contains text '\n' || String.contains text '\r')

let unfold_diagnostic_escape_and_fail () =
  let text = diagnostic_message ~site:("bad\nname", -1, Some "bad label")
      ~assertion:0 ~kind:"core" (fun fmt -> Format.pp_print_string fmt "first\n\"\\field") in
  Alcotest.(check bool) "unsafe scalar labels cannot create another record" true
    (String.starts_with ~prefix:"UNCLASSIFIED_UNFOLD_ASSERTION predicate=- definition=-1 label=- " text);
  Alcotest.(check bool) "assertion newlines remain escaped" false
    (String.contains text '\n' || String.contains text '\r');
  Alcotest.(check bool) "printer exceptions stay diagnostic-only" true
    (Option.is_none (Unfold_diagnostic.message ~assertion:0 ~kind:"types"
      (fun _ -> failwith "printer failure")))

let tests = tests @
  [Alcotest.test_case "unclassified unfold diagnostic keeps scalar atom provenance" `Quick unfold_diagnostic_atom;
   Alcotest.test_case "unclassified unfold diagnostic caps output and stops its printer" `Quick unfold_diagnostic_bound;
   Alcotest.test_case "unclassified unfold diagnostic escapes text and isolates printer failure" `Quick unfold_diagnostic_escape_and_fail]

let proof_domain_failure run =
  match run () with
  | () -> Alcotest.fail "undefined proof expression was accepted"
  | exception Gillian.Utils.Gillian_result.Exc.Gillian_error (AnalysisFailures [{msg; _}]) -> msg

let proof_domain_details () =
  let expression = Expr.UnOp (NumberToUtf16, index) in
  let condition = Expr.BinOp (Expr.true_, Impl, typ index Type.NumberType) in
  let events = ref [] in
  let gamma = Gamma.init () in
  let evaluate gamma e =
    events := "evaluate" :: !events;
    Alcotest.(check bool) "evaluate the original required condition" true (Expr.equal condition e);
    Reduction.reduce_lexpr ~gamma e
  in
  let assertion e =
    events := "assertion" :: !events;
    match e with
    | Expr.Lit (Bool answer) -> answer
    | _ -> Alcotest.fail "typed domain condition did not reduce to a Boolean"
  in
  Gamma.update gamma "#domain_index" Type.UndefinedType;
  let message = proof_domain_failure (fun () ->
    Totality.check_proof_expression ~context:"Matched assertion" ~evaluate:(evaluate gamma) ~assertion expression) in
  Alcotest.(check (list string)) "one evaluation then one assertion on failure"
    ["evaluate"; "assertion"] (List.rev !events);
  Alcotest.(check string) "report original and already evaluated conditions"
    ("Matched assertion is not proved defined: " ^ Fmt.str "%a" Expr.pp expression ^
     "; required condition: " ^ Fmt.str "%a" Expr.pp condition ^
     "; evaluated condition: false") message;
  events := [];
  let valid_gamma = Gamma.init () in
  Gamma.update valid_gamma "#domain_index" Type.NumberType;
  Totality.check_proof_expression ~context:"Matched assertion" ~evaluate:(evaluate valid_gamma) ~assertion expression;
  Alcotest.(check (list string)) "successful domain uses the same callbacks"
    ["evaluate"; "assertion"] (List.rev !events);
  List.iter (fun raise_at ->
    events := [];
    let evaluate e = if raise_at = "evaluate" then
        (events := "evaluate" :: !events; raise Required_unknown) else evaluate valid_gamma e in
    let assertion e = if raise_at = "assertion" then
        (events := "assertion" :: !events; raise Required_unknown) else assertion e in
    Alcotest.check_raises "required callback exception escapes unchanged" Required_unknown
      (fun () -> Totality.check_proof_expression ~context:"Matched assertion" ~evaluate ~assertion expression);
    Alcotest.(check (list string)) "no retry after a required callback exception"
      (if raise_at = "evaluate" then ["evaluate"] else ["evaluate"; "assertion"])
      (List.rev !events)) ["evaluate"; "assertion"]

let proof_domain_detail_bound () =
  let calls = ref (0, 0) in
  let evaluate _ = let e, a = !calls in calls := (e + 1, a); Expr.false_ in
  let assertion e = let n, a = !calls in calls := (n, a + 1); Expr.equal e Expr.true_ in
  let expression = Expr.UnOp (NumberToUtf16, Expr.LVar ("#domain_" ^ String.make 4096 'x')) in
  let message = proof_domain_failure (fun () ->
    Totality.check_proof_expression ~context:"Matched assertion" ~evaluate ~assertion expression) in
  Alcotest.(check (pair int int)) "bounded failure still evaluates and asserts once" (1, 1) !calls;
  Alcotest.(check bool) "three diagnostic scalars fit below2KiB" true (String.length message < 2048);
  Alcotest.(check bool) "truncation remains explicit" true
    (String.ends_with ~suffix:" [truncated]; evaluated condition: false" message);
  calls := (0, 0);
  let saved = !Config.Verification.total in
  Config.Verification.total := false;
  Fun.protect ~finally:(fun () -> Config.Verification.total := saved) (fun () ->
    Totality.check_proof_expression ~context:"Matched assertion" ~evaluate ~assertion expression);
  Alcotest.(check (pair int int)) "non-total path remains inactive" (0, 0) !calls

let tests = tests @ List.map (fun (name, f) ->
  Alcotest.test_case name `Quick (with_total f))
  ["proof domain failure retains raw/evaluated conditions without retries", proof_domain_details;
   "proof domain failure details are bounded and total-only", proof_domain_detail_bound]

module Simplification = Gillian.Logic.Simplifications

let simplification_false_observer () =
  let run ?on_false () =
    let left = Engine.PFS.of_list [Expr.false_] and right = Engine.PFS.of_list [Expr.true_] in
    let gamma = Gamma.init () in
    let subst, exists = Simplification.simplify_pfs_and_gamma ?on_false ~rpfs:right left gamma in
    Engine.PFS.to_list left, Engine.PFS.to_list right, Gamma.to_list gamma,
    Engine.SVal.SESubst.to_list subst, Utils.Containers.SS.elements exists
  in
  let reasons = ref [] in
  let observe reason _ = reasons := reason :: !reasons in
  Simplification.clear_cache ();
  let cold = run ~on_false:observe () in
  Alcotest.(check (list string)) "existing stop reason appears exactly once"
    ["False in pure formulae"] (List.rev !reasons);
  reasons := [];
  let warm = run ~on_false:observe () in
  Alcotest.(check (list string)) "cached false carries an honest cache marker"
    ["cache-false"] (List.rev !reasons);
  Alcotest.(check bool) "observer preserves cold/warm PFS Gamma substitution and existentials" true (cold = warm);
  reasons := [];
  Simplification.clear_cache ();
  Alcotest.(check bool) "default cold result stays identical" true (cold = run ());
  Alcotest.(check bool) "default cached result stays identical" true (cold = run ());
  Alcotest.(check (list string)) "no callback without the optional observer" [] !reasons;
  Simplification.clear_cache ();
  Alcotest.(check bool) "observer exception cannot change the original false result" true
    (cold = run ~on_false:(fun _ _ -> raise Required_unknown) ());
  Simplification.clear_cache ();
  let nested_calls = ref 0 in
  let nested _ _ =
    incr nested_calls;
    ignore (Simplification.simplify_pfs_and_gamma (Engine.PFS.init ()) (Gamma.init ()))
  in
  Alcotest.(check bool) "a nested observation has no shared cause state" true
    (cold = run ~on_false:nested ());
  Alcotest.(check int) "nested observer still fires once" 1 !nested_calls

let implication_false_observer () =
  let boolean = Expr.LVar "#false_observer_boolean" in
  let run ?on_false () =
    let left = Engine.PFS.of_list [boolean]
    and right = Engine.PFS.of_list [Expr.UnOp (Not, boolean)] in
    let gamma = Gamma.init () in
    Gamma.update gamma "#false_observer_boolean" Type.BooleanType;
    let exists = Simplification.simplify_implication ?on_false ~matching:false
        Utils.Containers.SS.empty left right gamma in
    Engine.PFS.to_list left, Engine.PFS.to_list right, Gamma.to_list gamma,
    Utils.Containers.SS.elements exists
  in
  Simplification.clear_cache ();
  let before = run () and reasons = ref [] in
  Simplification.clear_cache ();
  let observed = run ~on_false:(fun reason _ -> reasons := reason :: !reasons) () in
  Alcotest.(check bool) "implication observer preserves the exact clean-up result" true (before = observed);
  Alcotest.(check (list string)) "forward the existing clean-up contradiction only" ["clean-up"] (List.rev !reasons);
  let left, right, _, _ = observed in
  Alcotest.(check bool) "clean-up retains the original false premise" true (left = [Expr.false_] && right = []);
  let facts = Engine.PFS.of_list [Expr.false_] and gamma = Gamma.init () in
  Alcotest.(check bool) "a public true goal still rejects a false premise" false
    (Solver.check_entailment Utils.Containers.SS.empty facts [Expr.true_] gamma);
  Alcotest.(check bool) "public caller facts and Gamma remain unchanged" true
    (Engine.PFS.to_list facts = [Expr.false_] && Gamma.to_list gamma = [])

let tests = tests @ List.map (fun (name, f) ->
  Alcotest.test_case name `Quick (with_total f))
  ["simplification false observer preserves cache defaults exceptions and nesting", simplification_false_observer;
   "implication false observer reports clean-up without changing rejection", implication_false_observer]

let simplification_false_local_pair () =
  let relation = Expr.BinOp (Expr.int 1, Equal, Expr.int 2) in
  List.iter (fun before ->
    let run ?on_false () =
      let left = Engine.PFS.of_list [before] and right = Engine.PFS.of_list [Expr.true_] in
      let gamma = Gamma.init () in
      let subst, exists = Simplification.simplify_pfs_and_gamma ?on_false ~rpfs:right left gamma in
      Engine.PFS.to_list left, Engine.PFS.to_list right, Gamma.to_list gamma,
      Engine.SVal.SESubst.to_list subst, Utils.Containers.SS.elements exists
    in
    let events = ref [] in
    let observe reason pair = events := (reason, pair) :: !events in
    Simplification.clear_cache ();
    let cold = run ~on_false:observe () in
    (match List.rev !events with
    | ("False in pure formulae", Some (local_before, after)) :: rest ->
        Alcotest.(check bool) "retain exactly the local pre-reduction expression" true (Expr.equal before local_before);
        Alcotest.(check bool) "retain the already computed false result" true (Expr.equal after Expr.false_);
        Alcotest.(check bool) "distinguish a relation from an already-false local atom"
          (Expr.equal before Expr.false_) (Expr.equal local_before Expr.false_);
        (* Replacing the relation changes the fixed-point input. One further
           pass visits that stored false; an initially false input is stable. *)
        let expected_rest = if Expr.equal before Expr.false_ then [] else
          ["False in pure formulae", Some (Expr.false_, Expr.false_)] in
        Alcotest.(check bool) "exact fixed-point revisit contains only the stored false pair"
          true (rest = expected_rest)
    | _ -> Alcotest.fail "literal-false reduction did not report its first local pair");
    events := [];
    Alcotest.(check bool) "pair observer preserves cached results" true (cold = run ~on_false:observe ());
    Alcotest.(check bool) "cache does not invent or retain an atom pair" true
      (List.rev !events = ["cache-false", None]);
    Simplification.clear_cache ();
    Alcotest.(check bool) "pair observer preserves the default cold result" true (cold = run ());
    Alcotest.(check bool) "pair observer preserves the default cached result" true (cold = run ()))
    [relation; Expr.false_]

let tests = tests @
  [Alcotest.test_case "false simplification reports only its immediate local pair" `Quick
     (with_total simplification_false_local_pair)]

module Domain = Engine.Expression_domain

let guarded_operands () =
  let guard = Expr.LVar "#b" in
  let div = Expr.BinOp (Expr.int 1, IDiv, Expr.int 0) in
  let rhs = Expr.BinOp (div, Equal, at) in
  let expression = Expr.BinOp (guard, Impl, rhs) in
  let conditions = ref [] in
  let unexpected _ = Alcotest.fail "extra evaluation or reachability query" in
  Totality.check_expression ~proof:true ~proves:unexpected ~evaluate:unexpected
    ~require:(fun _ goal -> conditions := goal :: !conditions) expression;
  let path = Expr.BinOp (Expr.true_, And, guard) in
  let under path goal = Expr.BinOp (path, Impl, goal) in
  let expected =
    under Expr.true_ (typ guard BooleanType) ::
    List.map (under path)
      [ typ (Expr.int 1) IntType; typ (Expr.int 0) IntType;
        Expr.UnOp (Not, BinOp (Expr.int 0, Equal, Expr.int 0));
        typ xs ListType; typ (Expr.int 0) IntType;
        Expr.BinOp (Expr.int 0, ILessThanEqual, Expr.int 0);
        Expr.BinOp (Expr.int 0, ILessThan, UnOp (LstLen, xs));
        typ rhs BooleanType ]
  in
  Alcotest.(check (list (testable Expr.pp Expr.equal)))
    "guard first, then guarded division, bounds and Boolean result"
    expected (List.rev !conditions)

let nested_short_circuit () =
  let b = Expr.LVar "#b" in
  let outer = Expr.BinOp (Expr.true_, And, b) in
  let dead = Expr.BinOp (outer, And, UnOp (Not, b)) in
  let rhs = Expr.BinOp (Expr.PVar "missing", Equal, at) in
  let expr = Expr.BinOp (b, Impl, BinOp (b, Or, rhs)) in
  let queried = ref [] in
  let proves condition =
    queried := condition :: !queried;
    Expr.equal condition (Expr.UnOp (Not, dead))
  in
  let require _ condition =
    if not (Utils.Containers.SS.is_empty (Expr.pvars condition)) then
      Alcotest.fail "dead read leaked into a parent obligation"
  in
  let prepared =
    Domain.prepare ~mode:Total ~role:Assertion ~closed_entry:false
      ~read:(fun _ -> Alcotest.fail "dead read") ~require ~proves ~evaluate:Fun.id expr
  in
  Alcotest.(check bool) "dead read removed from result" true
    (Utils.Containers.SS.is_empty (Expr.pvars prepared));
  Alcotest.(check (list (testable Expr.pp Expr.equal))) "whole path"
    [ Expr.UnOp (Not, outer); Expr.UnOp (Not, dead) ] (List.rev !queried)

exception Missing_read
exception Invalid_domain

let prepare ?(mode = Domain.Total) ?(role = Domain.Assertion)
    ?(read = fun _ -> raise Missing_read)
    ?(require = fun _ _ -> ()) ~proves expr =
  Domain.prepare ~mode ~role ~closed_entry:false ~read ~require ~proves
    ~evaluate:(fun _ -> Alcotest.fail "unexpected byte offset") expr

let short_circuit_decisions () =
  let rhs = Expr.PVar "missing" in
  List.iter (fun (op, skip) ->
      let run left dead =
        let checked = ref false in
        let require _ condition =
          if not !checked then (
            Alcotest.(check (testable Expr.pp Expr.equal)) "left type before query"
              (Expr.BinOp (Expr.true_, Impl, typ left BooleanType)) condition;
            checked := true)
        in
        let proves condition =
          Alcotest.(check bool) "left type checked" true !checked;
          let take = if op = BinOp.Or then Expr.UnOp (Not, left) else left in
          Alcotest.(check (testable Expr.pp Expr.equal)) "branch polarity"
            (Expr.UnOp (Not, BinOp (Expr.true_, And, take))) condition;
          dead
        in
        prepare ~require ~proves (Expr.BinOp (left, op, rhs))
      in
      let result = run (Expr.bool skip) true in
      Alcotest.(check (testable Expr.pp Expr.equal)) "skipped result"
        (Expr.BinOp (Expr.bool skip, op, Expr.bool (op <> And))) result;
      List.iter (fun left ->
          Alcotest.check_raises "required or unknown path retains the read"
            Missing_read (fun () -> ignore (run left false)))
        [ Expr.bool (not skip); Expr.LVar "#unknown" ])
    [ BinOp.And, false; Or, true; Impl, false ]

let invalid_guard () =
  let zero = Expr.int 0 in
  let div = Expr.BinOp (Expr.int 1, IDiv, zero) in
  let equal_zero e = Expr.BinOp (e, Equal, zero) in
  let read = Expr.PVar "missing" in
  let reject left expected =
    let require _ goal =
      if Expr.equal goal (Expr.BinOp (Expr.true_, Impl, expected)) then
        raise Invalid_domain
    in
    let proves _ = Alcotest.fail "queried reachability before checking the guard" in
    Alcotest.check_raises "left domain fails before read" Invalid_domain
      (fun () -> ignore (prepare ~require ~proves (Expr.BinOp (left, Or, read))))
  in
  reject zero (typ zero BooleanType);
  reject (equal_zero div) (Expr.UnOp (Not, equal_zero zero));
  reject (equal_zero at) (Expr.BinOp (zero, ILessThan, UnOp (LstLen, xs)));
  let expr = Expr.BinOp (Expr.LVar "#b", Or, read) in
  Alcotest.check_raises "failed reduction supplies no type" Required_unknown
    (fun () -> ignore (prepare ~require:(fun _ _ -> raise Required_unknown)
      ~proves:(fun _ -> true) expr));
  Alcotest.check_raises "failed reachability query cannot skip a read" Required_unknown
    (fun () -> ignore (prepare ~proves:(fun _ -> raise Required_unknown) expr))

let quantified_path () =
  let b = Expr.LVar "#b" and bindings = [ "#b", Some Type.BooleanType ] in
  let outer = Expr.BinOp (Expr.true_, And, b) in
  let body = Expr.BinOp (b, Or, Expr.PVar "missing") in
  let inside = Expr.BinOp (Expr.true_, And, UnOp (Not, b)) in
  let close goal = Expr.BinOp (outer, Impl, ForAll (bindings, goal)) in
  let dead = close (Expr.UnOp (Not, inside)) in
  List.iter (fun quantify ->
      (* Only the outer b is known true. The inner binder shadows it. *)
      let expr = Expr.BinOp (b, Impl, quantify body) in
      let queries = ref [] and checks = ref [] in
      let proves goal =
        queries := goal :: !queries;
        Expr.equal goal (Expr.UnOp (Not, inside))
      in
      let require _ goal = checks := goal :: !checks in
      Alcotest.check_raises "inner b may be false" Missing_read (fun () ->
          ignore (prepare ~mode:Partial ~require ~proves expr));
      Alcotest.(check (list (testable Expr.pp Expr.equal))) "scoped reachability"
        [ Expr.UnOp (Not, outer); dead ] (List.rev !queries);
      Alcotest.(check (testable Expr.pp Expr.equal)) "scoped type"
        (close (Expr.BinOp (Expr.true_, Impl, typ b BooleanType))) (List.hd !checks);
      (match prepare ~mode:Total ~proves:(fun _ -> false) expr with
      | exception Domain.Unsupported _ -> ()
      | _ -> Alcotest.fail "total fragment admitted a quantifier"))
    [ (fun e -> Expr.ForAll (bindings, e)); (fun e -> Expr.Exists (bindings, e)) ]

let quantified_skip () =
  let b = Expr.LVar "#b" and bindings = [ "#b", Some Type.BooleanType ] in
  let body = Expr.BinOp (b, Impl, BinOp (b, Or, PVar "missing")) in
  let path = Expr.BinOp (BinOp (Expr.true_, And, b), And, UnOp (Not, b)) in
  let dead =
    Expr.BinOp (Expr.true_, Impl, ForAll (bindings, UnOp (Not, path)))
  in
  let result = prepare ~mode:Partial ~proves:(Expr.equal dead)
      (Expr.Exists (bindings, body)) in
  Alcotest.(check (testable Expr.pp Expr.equal)) "retain existential binder"
    (Expr.Exists (bindings, BinOp (b, Impl, BinOp (b, Or, Expr.true_)))) result;
  let offset = Expr.LVar "#offset" in
  let lookup = Expr.BinOp (Expr.string "a", StrNth, offset) in
  let expr = Expr.ForAll ([ "#offset", Some NumberType ], BinOp (lookup, Equal, lookup)) in
  (* The byte-offset callback only knows the outer store. *)
  match prepare ~mode:Partial ~proves:(fun _ -> false) expr with
  | exception Domain.Unsupported _ -> ()
  | _ -> Alcotest.fail "used a free store value as a quantified offset"

let premise_and_argument () =
  let b = Expr.LVar "#b" in
  let e = Expr.BinOp (b, Or, Expr.false_) in
  let call = Asrt.pred "P" [e] [] in
  let obligations =
    Totality.preserve_assertion_domains [Asrt.Pure e; call]
    |> List.filter_map Asrt.as_definedness
  in
  Alcotest.(check bool) "retain both roles" true
    (List.mem (true, e) obligations && List.mem (false, e) obligations);
  let requirements role =
    let goals = ref [] in
    ignore (prepare ~role ~proves:(fun _ -> false)
      ~require:(fun _ goal -> goals := goal :: !goals) e);
    List.rev !goals
  in
  let value_goals = requirements Value in
  let expected = value_goals @ [Expr.BinOp (Expr.true_, Impl, typ e BooleanType)] in
  List.iter (fun role ->
      Alcotest.(check (list (testable Expr.pp Expr.equal))) "Boolean requirement"
        expected (requirements role))
    [ Domain.Premise; Assertion ]

let tests = tests @ List.map (fun (name, f) ->
    Alcotest.test_case name `Quick (with_total f))
  [ "guarded domain order without extra queries", guarded_operands;
    "prepare only reachable reads", nested_short_circuit;
    "short-circuit guard polarity and uncertainty", short_circuit_decisions;
    "invalid guard before skipped read", invalid_guard;
    "quantified paths respect shadowing", quantified_path;
    "quantified skip preserves scope and isolates byte offsets", quantified_skip;
    "same premise and predicate argument", premise_and_argument ]
