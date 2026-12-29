open Gil_syntax

let missing_post sibling () =
  let prog =
    Total_case_tests.program
      (Fmt.str
         {|
spec answer()
%s
[[ (0i == 1i) ]] [[ ]] normal
proc answer() { ret := 0i; return };
|}
         (if sibling then "[[ emp ]] [[ (ret == 0i) ]] normal;" else ""))
  in
  let result =
    Utils.Gillian_result.try_ @@ fun () ->
    Ok (Engine.LogicPreprocessing.preprocess prog true)
  in
  match result with
  | Error
      (AnalysisFailures
         [
           {
             is_preprocessing = true;
             in_target = Some "answer";
             loc = Some _;
             msg;
           };
         ]) ->
      Alcotest.(check string)
        "source error"
        "Specification without post-condition for function answer" msg
  | Error e -> Alcotest.failf "%a" Utils.Gillian_result.Error.pp e
  | Ok _ -> Alcotest.fail "preprocessing discarded a missing postcondition"

let unfold_posts () =
  let prog =
    Total_case_tests.program
      {|
pure pred ZeroPost(n : Int) : (n == 0i);
spec answer()
[[ (0i == 1i) ]] [[ emp ]] normal;
[[ emp ]] [[ ZeroPost(1i) ]] normal
proc answer() { ret := 0i; return };
lemma WrongArgument()
[[ emp ]] [[ ZeroPost(1i) ]] [* *]
lemma RightArgument()
[[ emp ]] [[ ZeroPost(0i) ]] [* *]
|}
  in
  let unfolded = Engine.LogicPreprocessing.preprocess prog true in
  let pred = Prog.get_pred_exn unfolded "ZeroPost" in
  Alcotest.(check int)
    "one admissible definition before binding" 1
    (List.length pred.pred_definitions);
  let conclusions name =
    match (Prog.get_lemma_exn unfolded name).lemma_specs with
    | [ spec ] -> List.length spec.lemma_concs
    | _ -> Alcotest.fail "expected one reachable lemma case"
  in
  Alcotest.(check int)
    "n = 1 eliminates the last conclusion" 0
    (conclusions "WrongArgument");
  Alcotest.(check int)
    "n = 0 preserves the conclusion" 1
    (conclusions "RightArgument");
  match (Prog.get_proc_exn unfolded "answer").proc_spec with
  | Some { spec_sspecs = [ impossible ]; _ } ->
      let assertion = Alcotest.testable Asrt.pp Asrt.equal in
      Alcotest.(check (list assertion))
        "contradiction stays a proof obligation"
        [ [ Asrt.Pure Expr.false_ ] ]
        (List.map fst impossible.ss_posts)
  | _ -> Alcotest.fail "expected one procedure case"

let impossible_scope_post unfold () =
  let open Total_case_tests in
  let prog =
    program
      {|
spec answer()
[[ emp ]] [[ (ret == {{ #act }}) * (0i == 1i) ]] verify_scope (scope; {{ #act }}) normal
proc answer() { scope := {{ 0i }}; ret := scope; return };
|}
  in
  let prog = Engine.LogicPreprocessing.preprocess prog unfold in
  Prog_env.using_prog prog @@ fun () ->
  let tests = V.Debug.get_tests_for_prog ~init_data:() prog in
  Alcotest.(check (list string))
    "keep the proof obligation" [ "answer" ] (List.map fst tests);
  match (Prog.get_proc_exn prog "answer").proc_spec with
  | Some { spec_sspecs = [ { ss_posts = []; ss_verifier_scope = None; _ } ]; _ }
    -> ()
  | _ -> Alcotest.fail "expected no surviving alternative or scope witness"

let reduced_scope_post () =
  let open Total_case_tests in
  let source = program {|
spec answer()
[[ emp ]] [[ ({{ #w }} == {{ 1i }}) ]] verify_scope(tmp; {{ #w }}) normal
proc answer() { tmp := {{ 1i }}; ret := tmp; return };
|} in
  let prog = Engine.LogicPreprocessing.preprocess source true in
  let validate prog = Engine.LogicPreprocessing.validate_inputs prog |> ignore in
  validate prog;
  (* Even the same reduced syntax is invalid when supplied directly as a
     new source case. Sharing the program or scope binding grants no waiver. *)
  let proc = Prog.get_proc_exn prog "answer" in
  let spec = Option.get proc.proc_spec in
  let reduced = List.hd spec.spec_sspecs in
  let detached = { reduced with ss_posts = List.map Fun.id reduced.ss_posts } in
  let proc_spec = Some { spec with spec_sspecs = [ detached ] } in
  Hashtbl.replace prog.procs "answer" { proc with proc_spec };
  match Utils.Gillian_result.try_ (fun () -> validate prog; Ok ()) with
  | Error (AnalysisFailures [ { msg; _ } ]) ->
      Alcotest.(check string) "direct source still requires the public target"
        "Invalid verifier scope binding: target is not the public scope expression" msg
  | Error e -> Alcotest.failf "%a" Utils.Gillian_result.Error.pp e
  | Ok () -> Alcotest.fail "accepted detached scope target"

let tests =
  [
    ("missing post with an infeasible precondition", `Quick, missing_post false);
    ("a valid sibling cannot hide a missing post", `Quick, missing_post true);
    ("postconditions after unfolding", `Quick, unfold_posts);
    ("scope checks before and after reduction", `Quick, reduced_scope_post);
    ("impossible scope post with unfolding", `Quick, impossible_scope_post true);
    ( "impossible scope post without unfolding",
      `Quick,
      impossible_scope_post false );
  ]
