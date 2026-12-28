open Gil_syntax
open Utils
module C = Config.Verification
module Parser = Gil_parsing.Make (Annot.Basic)

(* Use the real symbolic interpreter with a resource-free heap. *)
module Memory = struct
  include Engine.SMemory.Dummy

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
module PState = Engine.PState.Make (State)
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
       [ { result = Some (Error (AnalysisFailures [ diagnostic ])); outcomes } ];
     _;
   };
  ] -> (
      match outcomes with
      | [ Failed { diagnostic = d; model = Some _ } ] when d = diagnostic -> ()
      | _ -> Alcotest.fail "missing diagnostic or associated countermodel")
  | _ -> Alcotest.fail "case results changed with execution order"

let interrupted () =
  with_total [ "answer" ] @@ fun () ->
  let prog =
    program
      {|
spec answer()
[[ emp ]] [[ (ret == 0i) ]] normal;
[[ (0i == 1i) ]] [[ (ret == 1i) ]] normal;
[[ emp ]] [[ (ret == 0i) ]] normal
proc answer() { ret := 0i; return };
|}
  in
  let slots, result = run ~unfold:false prog in
  Alcotest.(check bool) "preparation stopped" true (Result.is_error result);
  match slots with
  | [
   { identity = { index = 0; _ }; checks = [ { result = None; _ } ]; _ };
   { identity = { index = 1; _ }; checks = []; preparation_errors = [ _ ]; _ };
   { identity = { index = 2; _ }; checks = []; _ };
  ] -> ()
  | _ -> Alcotest.fail "lost pending test or renumbered an unprepared sibling"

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
        {
          checks = [ { result = None; outcomes = [] } ];
          preparation_errors = [];
          _;
        };
        {
          identity = { index = 1; _ };
          checks = [ check ];
          preparation_errors = [ _ ];
          _;
        };
        { checks = []; preparation_errors = []; _ };
      ],
      Error (AnalysisFailures [ { is_preprocessing = true; _ } ] as error) ) ->
      Alcotest.(check bool)
        "only the failed check owns the original error" true
        (check.result = Some (Error error)
        && check.outcomes = [ Incomplete error ])
  | _ -> Alcotest.fail "missing or misplaced matching plan failure"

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

let tests =
  List.map
    (fun (name, f) -> Alcotest.test_case name `Quick f)
    [
      ("missing requested procedure", missing false);
      ("missing requested lemma", missing true);
      ("procedure expansion", split);
      ("interrupted normalization", interrupted);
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
    ]
