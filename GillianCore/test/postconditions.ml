open Gil_syntax

let unfold_posts () =
  let prog =
    Total_case_tests.program
      {|
pure pred ZeroPost(n : Int) : (n == 0i);
spec answer()
[[ emp ]] [[ ]] normal;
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
  Alcotest.(check int) "one admissible definition before binding" 1
    (List.length pred.pred_definitions);
  let conclusions name =
    match (Prog.get_lemma_exn unfolded name).lemma_specs with
    | [ spec ] -> List.length spec.lemma_concs
    | _ -> Alcotest.fail "expected one reachable lemma case"
  in
  Alcotest.(check int) "n = 1 eliminates the last conclusion" 0
    (conclusions "WrongArgument");
  Alcotest.(check int) "n = 0 preserves the conclusion" 1
    (conclusions "RightArgument");
  match (Prog.get_proc_exn unfolded "answer").proc_spec with
  | Some { spec_sspecs = [ missing; impossible ]; _ } ->
      let assertion = Alcotest.testable Asrt.pp Asrt.equal in
      let check = Alcotest.(check (list assertion)) in
      check "missing stays missing" [] (List.map fst missing.ss_posts);
      check "contradiction stays a proof obligation"
        [ [ Asrt.Pure Expr.false_ ] ]
        (List.map fst impossible.ss_posts)
  | _ -> Alcotest.fail "expected both procedure cases"

let tests = [ ("postconditions after unfolding", `Quick, unfold_posts) ]
