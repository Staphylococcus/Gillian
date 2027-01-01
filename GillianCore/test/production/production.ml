open Utils
module W = Engine.Matching_walker
module Exc = Gillian_result.Exc

(* Inject failures at the two callbacks of the shared production walker.
   The CLI tests exercise actual solver replies and postcondition siblings. *)
let produce ~atom ~admissible =
  let unused _ = Alcotest.fail "unexpected walker operation" in
  let ops : (unit, string) W.ops =
    {
      produce_core_pred = (fun _ () _ -> atom ());
      assume_pure =
        (fun ~production ?time:_ () _ ->
          if production then Alcotest.fail "expected an immediate check";
          admissible ());
      copy = Fun.id;
      mk_other_err = Fun.id;
      assert_pure = unused;
      assume_type = unused;
      get_type = unused;
      simplify_val = unused;
      consume_core_pred = (fun ~no_auto_fold:_ -> unused);
      update_store = unused;
      mk_asrt_err = unused;
      can_fix = unused;
      unfolding_vals = unused;
      get_recovery_tactic = unused;
      try_recovering = unused;
      unfold_concrete_preds = unused;
      pp = (fun _ _ -> ());
      pp_err = (fun _ _ -> ());
      log =
        {
          with_assertion_parent = unused;
          with_match_parent = unused;
          log_success = unused;
          log_failure = unused;
          log_recovery = unused;
        };
    }
  in
  W.produce_asrt_list ops ()
    (Engine.SVal.SESubst.init [])
    [ Gil_syntax.Asrt.CorePred ("resource", [], []) ]

let unknown () =
  raise (Exc.inconclusive ~check:"satisfiability" (Some "reason"))

let broken () = failwith "ordinary production error"

let expect_unknown expected f =
  match Gillian_result.with_target "caller" f with
  | exception
      Exc.Verification_inconclusive
        {
          target = Some "caller";
          reason = Some "reason";
          check = "satisfiability";
          context;
        } ->
      Alcotest.(check (option string)) "innermost check" (Some expected) context
  | exception Exc.Verification_inconclusive _ ->
      Alcotest.fail "production changed the solver diagnostic"
  | _ -> Alcotest.fail "production lost the original inconclusive check"

let assertion () =
  let checks = ref 0 in
  let admissible () =
    incr checks;
    None
  in
  expect_unknown "production assertion" (fun () ->
      produce ~atom:unknown ~admissible);
  Alcotest.(check int) "no second query" 0 !checks

let recovery () =
  expect_unknown "production recovery" (fun () ->
      produce ~atom:broken ~admissible:unknown)

let nested () =
  let atom () = produce ~atom:(fun () -> [ Ok () ]) ~admissible:unknown in
  expect_unknown "production final admissibility" (fun () ->
      produce ~atom ~admissible:(fun () ->
          Alcotest.fail "unexpected outer check"))

let protocol () =
  let atom () = raise (Exc.internal_error "SMT failure") in
  match
    produce ~atom ~admissible:(fun () -> Alcotest.fail "unexpected recovery")
  with
  | exception Exc.Gillian_internal_error { msg = "SMT failure"; _ } -> ()
  | _ -> Alcotest.fail "expected solver failure"

let infeasible () =
  match produce ~atom:broken ~admissible:(fun () -> None) with
  | [ Error _ ] -> ()
  | _ -> Alcotest.fail "expected delayed recovery on a proven contradiction"

let () =
  let test name = Alcotest.test_case name `Quick in
  Alcotest.run "Production"
    [
      ( "Delayed entailment",
        [
          test "undecided atom" assertion;
          test "undecided recovery" recovery;
          test "inner final check" nested;
          test "solver failure" protocol;
          test "infeasible recovery" infeasible;
        ] );
    ]
