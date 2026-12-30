open Gillian.Gil_syntax
module State = Engine.SState.Make (Engine.SMemory.Dummy)
module Solver = Engine.FOSolver
module Config = Gillian.Utils.Config
module Proof = Engine.Proof_context

let state ?(store = []) types facts =
  let gamma = Engine.Type_env.init () in
  List.iter (fun (name, ty) -> Engine.Type_env.update gamma name ty) types;
  State.make_s ~init_data:() ~store:(Engine.SStore.init store)
    ~pfs:(Engine.PFS.of_list facts) ~gamma ~spec_vars:Utils.Containers.SS.empty

let with_mode mode run =
  let total = Config.Verification.total in
  let saved = !total in
  total := mode = Proof.Total;
  Fun.protect ~finally:(fun () -> total := saved) run

module Live = Engine.Live_proof_context.Make (State)
module Domain = Engine.Expression_domain
module Result = Gillian.Utils.Gillian_result

let b = Expr.LVar "#b"
let neg e = Expr.UnOp (Not, e)
let guarded body = Expr.BinOp (b, Impl, body)
let source = Assertion_domains.source
let same = Assertion_domains.same_expr

let check mode s e =
  Live.check ~loc:source ~mode ~closed_entry:false ~role:Assertion s e

let prepare mode s e =
  Live.prepare ~loc:source ~mode ~closed_entry:false ~role:Assertion s e

let harmless mode =
  let x = Expr.LVar "#x" in
  let s =
    state
      ~store:[ ("x", x) ]
      [ ("#x", Type.IntType) ]
      [
        Expr.BinOp (Expr.zero_i, ILessThanEqual, x);
        Expr.BinOp (x, ILessThanEqual, Expr.int 2);
      ]
  in
  let guard = Expr.BinOp (UnOp (IntToNum, PVar "x"), FLessThan, Expr.num 3.) in
  let e = Expr.BinOp (guard, Impl, Expr.true_) in
  (* Intercept the legacy evaluator at its first nontrivial request.
       The mixed Number/Int query can itself time out. *)
  (if mode = Proof.Total then
     let exception Guard in
     let observe = function
       | [ g ] when Expr.equal g Expr.true_ -> ()
       | [ g ] ->
           same "executable guard"
             (neg (BinOp (UnOp (IntToNum, x), FLessThan, Expr.num 3.)))
             g;
           raise Guard
       | _ -> Alcotest.fail "unexpected query"
     in
     match
       Solver.with_entailment_observer observe (fun () ->
           Engine.Totality.check_proof_expression ~context:"G1"
             ~evaluate:(State.eval_expr s)
             ~assertion:(fun g -> State.assert_a s [ g ])
             e;
           ignore (State.eval_expr s e))
     with
     | () -> Alcotest.fail "missing legacy control"
     | exception Guard -> ());
  let calls = ref [] in
  Solver.with_entailment_observer
    (fun gs -> calls := gs :: !calls)
    (fun () ->
      ignore (Engine.Totality.preserve_assertion_domains [ Asrt.Pure e ]);
      check mode s e;
      let prepared = prepare mode s e in
      same "retain harmless guard" e prepared;
      let evaluated = Live.evaluate s prepared in
      Alcotest.(check int) "preparation requests" 0 (List.length !calls);
      Alcotest.(check bool)
        "final entailment" true
        (State.assert_a s [ evaluated ]);
      Alcotest.(check int) "only final entailment" 1 (List.length !calls))

let invalid ~indirect mode =
  Assertion_domains.iter_guarded_operations (fun op goal body ->
      let str_type =
        if Expr.equal goal (Assertion_domains.typ (LVar "#str") StringType) then
          Type.IntType
        else StringType
      in
      let types =
        [
          ("#b", Type.BooleanType);
          ("#x", IntType);
          ("#domain_xs", ListType);
          ("#str", str_type);
        ]
      in
      let facts empty =
        [
          Expr.BinOp (Assertion_domains.xs, Equal, empty);
          Expr.BinOp
            ( LVar "#str",
              Equal,
              if str_type = IntType then Expr.zero_i else Expr.string "" );
        ]
      in
      let run empty live prepare_result =
        let pin =
          if indirect then Expr.BinOp (b, Equal, Expr.bool live)
          else if live then b
          else neg b
        in
        let s = state types (pin :: facts empty) in
        let queries = ref [] in
        let e = guarded body in
        let attempt () =
          if prepare_result then (
            let ready = prepare mode s e in
            same "omit dead operand" (guarded Expr.true_) ready;
            ignore (Live.evaluate s ready))
          else check mode s e
        in
        (match
           Solver.with_entailment_observer
             (fun gs -> queries := gs :: !queries)
             attempt
         with
        | () when not live -> ()
        | () -> Alcotest.failf "accepted live %a" Expr.pp op
        | exception Domain.Check_failed { request; outcome = Rejected _ }
          when live -> (
            same "live operation" op request.operation;
            Alcotest.(check bool)
              "preserve location" true
              (request.loc = Some source);
            match request.goal with
            | Domain condition -> same "live requirement" goal condition
            | Index _ -> Alcotest.fail "unexpected symbolic index"
            | Omit -> Alcotest.fail "rejected omission"));
        Alcotest.(check int)
          (Fmt.str "mandatory proof %a (live=%b) %a" Expr.pp op live
             (Fmt.list Expr.pp) (List.concat !queries))
          (if live || indirect then 1 else 0)
          (List.length !queries)
      in
      List.iter
        (fun prepare_result ->
          let run_both empty =
            run empty false prepare_result;
            run empty true prepare_result
          in
          run_both (Expr.EList []);
          if Expr.equal op Assertion_domains.at then run_both (Expr.list []))
        [ false; true ])

let d = Expr.LVar "#d"
let nonzero = neg (BinOp (d, Equal, Expr.zero_i))
let division = Expr.BinOp (Expr.int 1, IDiv, d)
let divide = guarded (BinOp (division, Equal, Expr.int 1))
let types = [ ("#b", Type.BooleanType); ("#d", IntType) ]

let symbolic mode =
  let s = state types [] in
  let models = ref 0 in
  let on_model _ = incr models in
  let missing = guarded (PVar "missing") in
  let calls = ref [] in
  let observe gs = calls := gs @ !calls in
  let attempt () =
    Live.prepare ~mode ~closed_entry:false ~role:Assertion ~on_model s divide
  in
  Solver.with_entailment_observer observe (fun () ->
      (match attempt () with
      | _ -> Alcotest.fail "accepted possible zero"
      | exception Domain.Check_failed { request; outcome = Rejected _ } ->
          same "division" division request.operation);
      Alcotest.(check int) "one required proof" 1 (List.length !calls);
      same "guarded nonzero" (guarded nonzero) (List.hd !calls);
      Alcotest.(check int) "counterexample" 1 !models;
      calls := [];
      (match
         Live.prepare ~mode ~closed_entry:false ~role:Assertion ~on_model s
           missing
       with
      | _ -> Alcotest.fail "accepted missing read"
      | exception
          State.Internal_State_Error ([ Engine.StateErr.EVar "missing" ], _) ->
          ());
      Alcotest.(check int) "one optional proof" 1 (List.length !calls);
      same "exclude missing read" (neg b) (List.hd !calls);
      Alcotest.(check int) "optional proof cannot replace model" 1 !models;
      calls := [];
      let pfs = State.get_pfs s in
      Engine.PFS.extend pfs (guarded nonzero);
      same "conditional proof preserves expression" divide (attempt ());
      Alcotest.(check int) "one conditional proof" 1 (List.length !calls);
      Alcotest.(check int) "no assumption" 1 (Engine.PFS.length pfs);
      Engine.PFS.extend pfs (neg b);
      same "skip dead read" (guarded Expr.true_) (prepare mode s missing))

(* A required check can be impossible under the guard even when the
   unguarded operation is safe in the caller's state. *)
let path_fact ?(nested = false) fact guard op mode =
  let bindings = ("#xs", Type.ListType) :: types in
  let wrap e = if nested then guarded e else e in
  let branch body = wrap (Expr.BinOp (guard, Impl, body)) in
  let path = if nested then Expr.BinOp (b, And, guard) else guard in
  let e = branch (BinOp (op, Equal, Expr.one_i)) in
  let run ~dead traversal =
    let facts = if dead then [ wrap fact ] else [] in
    let s = state bindings facts in
    let queries = ref [] in
    (match
       Solver.with_entailment_observer
         (fun gs -> queries := gs :: !queries)
         (fun () -> traversal s e)
     with
    | () when dead -> ()
    | () -> Alcotest.fail "omitted a reachable operand"
    | exception Domain.Check_failed { request; outcome = Rejected _ }
      when not dead ->
        same "live failure at original operation" op request.operation);
    Alcotest.(check bool)
      "no path facts in caller" true
      (List.equal Expr.equal facts (Engine.PFS.to_list (State.get_pfs s)));
    match !queries with
    | [ [ goal ] ] -> same "one mandatory exclusion" (Expr.negate path) goal
    | _ -> Alcotest.fail "expected one required proof"
  in
  let prepared s e =
    let ready = prepare mode s e in
    same "omit only dead operand" (branch Expr.true_) ready;
    ignore (Live.evaluate s ready)
  in
  List.iter
    (fun traversal ->
      run ~dead:true traversal;
      run ~dead:false traversal)
    [ check mode; prepared ]

let guarded_arithmetic op mode =
  let positive = Expr.BinOp (Expr.zero_i, ILessThan, d) in
  let operation = Expr.BinOp (Expr.one_i, op, d) in
  List.iter
    (fun zero -> path_fact positive (BinOp (d, Equal, zero)) operation mode)
    [ Expr.zero_i; Expr.BinOp (Expr.one_i, IMinus, Expr.one_i) ];
  path_fact ~nested:true positive (BinOp (d, Equal, Expr.zero_i)) operation mode

let guarded_list mode =
  let xs = Expr.LVar "#xs" in
  let nonempty = Expr.BinOp (Expr.zero_i, ILessThan, UnOp (LstLen, xs)) in
  List.iter
    (fun empty ->
      path_fact nonempty
        (BinOp (xs, Equal, empty))
        (BinOp (xs, LstNth, Expr.zero_i))
        mode)
    [ Expr.EList []; Expr.list [] ]

let optional_unknown mode =
  let s = state types [] in
  let index = Expr.BinOp (Expr.num 0., FPlus, Expr.num 0.) in
  let byte = Expr.BinOp (Expr.string "a", StrNth, index) in
  let e = guarded (BinOp (byte, Equal, Expr.string "a")) in
  same "optional unknown keeps guarded byte" e (prepare mode s e)

let required_unknown mode reason =
  let s = state types [] in
  (match prepare mode s divide with
  | _ -> Alcotest.fail "continued past mandatory unknown"
  | exception Domain.Check_failed { request; outcome = Unresolved msg } ->
      same "unknown operation" division request.operation;
      Alcotest.(check string) "unknown reason" reason msg);
  match
    Engine.Live_proof_context.with_diagnostics (fun () -> check mode s divide)
  with
  | () -> Alcotest.fail "lost mandatory unknown"
  | exception Result.Exc.Gillian_error (OperationError msg) ->
      Alcotest.(check string) "incomplete proof" reason msg

let unknown mode =
  let reason, error =
    if mode = Proof.Total then
      let msg = "Incomplete totality proof: SMT returned unknown" in
      (msg, Result.Exc.Gillian_error (OperationError msg))
    else ("Required solver query unresolved", Smt.SMT_unknown)
  in
  Solver.with_entailment_observer
    (fun _ -> raise error)
    (fun () ->
      optional_unknown mode;
      required_unknown mode reason)

(* Match the ordinary partial-mode exit in Smt, including diagnostic data. *)
let partial_error msg run =
  let error =
    Result.Exc.internal_error ~additional_data:[ ("query", `String "test") ] msg
  in
  with_mode Partial (fun () ->
      Solver.with_entailment_observer
        (fun _ -> raise error)
        (fun () -> run error))

let partial_unknown = "SMT returned unknown"

let unrelated_error () =
  partial_error "unexpected solver failure" (fun error ->
      match optional_unknown Partial with
      | () -> Alcotest.fail "swallowed internal error"
      | exception ex when ex == error -> ())

let binders mode =
  let bound = [ ("#b", Some Type.BooleanType) ] in
  let s = state ~store:[ ("flag", b) ] types [ neg b ] in
  let op = Expr.BinOp (Expr.int 1, IDiv, Expr.zero_i) in
  let body = Expr.BinOp (op, Equal, Expr.zero_i) in
  List.iter
    (fun quantify ->
      let e = quantify (guarded body) in
      List.iter
        (fun run ->
          match run e with
          | () -> Alcotest.fail "outer !b used for shadowed b"
          | exception Domain.Check_failed { request; outcome = Rejected _ } ->
              same "failure under binder" op request.operation)
        [ check mode s; (fun e -> ignore (prepare mode s e)) ];
      let outer = guarded (quantify body) in
      same "outer guard remains free" (guarded Expr.true_)
        (prepare mode s outer);
      let flag rhs = Expr.BinOp (PVar "flag", Impl, rhs) in
      let e = quantify (flag body) in
      same "store binding remains free"
        (quantify (flag Expr.true_))
        (prepare mode s e))
    [ (fun e -> Expr.ForAll (bound, e)); (fun e -> Expr.Exists (bound, e)) ]

let read mode =
  let missing = guarded (PVar "missing") in
  let s = state types [ Expr.BinOp (b, Equal, Expr.false_) ] in
  check mode s missing;
  same "indirectly dead read" (guarded Expr.true_) (prepare mode s missing);
  let live = state types [ b ] in
  List.iter
    (fun run ->
      match run () with
      | () -> Alcotest.fail "lost missing read"
      | exception
          State.Internal_State_Error
            ([ Engine.StateErr.EVar "missing" ], original) ->
          Alcotest.(check bool) "original state" true (original == live))
    [
      (fun () -> check mode live missing);
      (fun () -> ignore (prepare mode live missing));
    ]

let order mode =
  let s = state types [ Expr.BinOp (b, Equal, Expr.false_) ] in
  let op = Expr.BinOp (Expr.int 1, IDiv, Expr.zero_i) in
  let e = guarded (BinOp (op, Equal, Expr.zero_i)) in
  let ready = guarded Expr.true_ in
  let live = Live.context s in
  let events = ref [] in
  let record event = events := event :: !events in
  let answer : type a. a Proof.request -> a Proof.outcome =
   fun request ->
    (match request.goal with
    | Omit -> Alcotest.fail "separate exclusion"
    | Index _ -> Alcotest.fail "unexpected symbolic index"
    | Domain goal ->
        if Expr.equal request.operation op then
          match goal with
          | UnOp (Not, _) -> record "nonzero"
          | _ -> record "integer"
        else (
          same "original operation" e request.operation;
          if Expr.equal goal (Assertion_domains.typ b BooleanType) then
            record "left"
          else (
            same "safe parent" (Assertion_domains.typ ready BooleanType) goal;
            record "parent")));
    let outcome = live.answer request in
    (match outcome with
    | Unreachable -> record "excluded"
    | _ -> ());
    outcome
  in
  let observe = function
    | [ goal ] ->
        same "mandatory exclusion" (neg b) goal;
        record "query"
    | _ -> Alcotest.fail "unexpected query"
  in
  let context = Proof.{ answer } and evaluate = Live.evaluate s in
  let read _ = Alcotest.fail "unexpected read" in
  List.iter
    (fun run ->
      events := [];
      Solver.with_entailment_observer observe run;
      Alcotest.(check (list string))
        "guard proof order"
        [
          "left"; "integer"; "integer"; "nonzero"; "query"; "excluded"; "parent";
        ]
        (List.rev !events))
    [
      (fun () ->
        Domain.check ~mode ~closed_entry:false ~role:Assertion ~context
          ~evaluate e);
      (fun () ->
        same "safe result" ready
          (Domain.prepare ~mode ~closed_entry:false ~role:Assertion ~context
             ~evaluate ~read e));
    ]

let tests =
  Alcotest.test_case "partial shadowing" `Quick (fun () ->
      with_mode Partial (fun () -> binders Partial))
  :: Alcotest.test_case "G13 partial optional unknown" `Quick (fun () ->
         partial_error partial_unknown (fun _ -> optional_unknown Partial))
  :: Alcotest.test_case "G13 partial mandatory unknown" `Quick (fun () ->
         partial_error partial_unknown (fun _ ->
             required_unknown Partial partial_unknown))
  :: Alcotest.test_case "G13 unrelated internal error" `Quick unrelated_error
  :: List.concat_map
       (fun (mode, name) ->
         List.map
           (fun (label, test) ->
             Alcotest.test_case (name ^ label) `Quick (fun () ->
                 with_mode mode (fun () -> test mode)))
           [
             ("G1 bound program variable", harmless);
             ("G4-G11 guarded operations", invalid ~indirect:false);
             ("G4-G11 indirect evidence", invalid ~indirect:true);
             ("symbolic guard and counterexample", symbolic);
             ("solver uncertainty", unknown);
             ("indirectly dead read", read);
             ("G4 callback and query order", order);
             ("G14 guarded division", guarded_arithmetic IDiv);
             ("G14 guarded remainder", guarded_arithmetic IMod);
             ("G14 guarded list read", guarded_list);
           ])
       [ (Proof.Partial, "partial "); (Total, "total ") ]
