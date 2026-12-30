open Gil_syntax
open Engine.Proof_context

let expr = Alcotest.testable Expr.pp Expr.equal
let b = Expr.LVar "#b"
let xs = Expr.LVar "#xs"
let read = Expr.BinOp (xs, LstNth, Expr.zero_i)
let bound = Expr.BinOp (Expr.zero_i, ILessThan, UnOp (LstLen, xs))
let source = Utils.Location.{ none with loc_source = "helper.gil" }

let request goal =
  {
    operation = read;
    goal;
    path = under root b;
    mode = Partial;
    role = Assertion;
    loc = Some source;
    necessity = Required;
  }

let compare_evidence check guarded excluded =
  let valid : t =
    {
      answer =
        (fun (type a) (r : a request) : a outcome ->
          Alcotest.check expr "full guarded bound" guarded (obligation r);
          match r.goal with
          | Domain _ -> Established
          | Index _ -> Alcotest.fail "extra index request"
          | Omit -> Alcotest.fail "extra request");
    }
  in
  let dead : t =
    {
      answer =
        (fun r ->
          Alcotest.check expr "same implication" guarded (obligation r);
          Alcotest.check expr "evidence for the path" excluded
            (exclusion r.path);
          Unreachable);
    }
  in
  let success = ask valid check in
  (match success.outcome with
  | Established -> ()
  | _ -> Alcotest.fail "lost domain evidence");
  Alcotest.(check bool) "valid under the guard" false (can_omit success);
  Alcotest.(check bool) "dead under the guard" true (can_omit (ask dead check))

let guarded_success () =
  let guard = Expr.BinOp (Expr.true_, And, b) in
  compare_evidence (request (Domain bound))
    (Expr.BinOp (guard, Impl, bound))
    (Expr.UnOp (Not, guard))

let shadowed_binders () =
  let bindings = [ ("#b", Some Type.BooleanType) ] in
  let outer = under root b in
  let inner = Expr.UnOp (Not, b) in
  let inside = Expr.BinOp (Expr.true_, And, inner) in
  let close outer goal = Expr.BinOp (outer, Impl, ForAll (bindings, goal)) in
  List.iter
    (fun quantifier ->
      let path = under (bind outer quantifier bindings) inner in
      let domain = { (request (Domain bound)) with path } in
      let omit = { (request Omit) with path; necessity = Optional } in
      Alcotest.(check bool)
        "retain source quantifier" true
        (path.scope = [ { outer = outer.guard; bindings; quantifier } ]);
      compare_evidence domain
        (close outer.guard (Expr.BinOp (inside, Impl, bound)))
        (close outer.guard (Expr.UnOp (Not, inside)));
      Alcotest.check expr "exclusion covers every valuation"
        (close outer.guard (Expr.UnOp (Not, inside)))
        (obligation omit);
      let nested = bind path Universal bindings in
      Alcotest.check expr "innermost binder closes first"
        (close outer.guard (close inside (Expr.UnOp (Not, Expr.true_))))
        (exclusion nested);
      let reversed = under root inner in
      let other = under (bind reversed quantifier bindings) inner in
      compare_evidence
        { domain with path = other }
        (close reversed.guard (Expr.BinOp (inside, Impl, bound)))
        (close reversed.guard (Expr.UnOp (Not, inside)));
      Alcotest.(check bool)
        "outer polarity matters" false
        (Expr.equal (exclusion other) (obligation omit)))
    [ Universal; Existential ]

let uncertainty () =
  let unknown = { answer = (fun _ -> Unresolved "unknown") } in
  let check necessity goal =
    let decision = ask unknown { (request goal) with necessity } in
    Alcotest.(check bool) "no omission" false (can_omit decision);
    match decision.outcome with
    | Unresolved reason ->
        Alcotest.(check string) "keep reason" "unknown" reason;
        Alcotest.(check bool)
          "preserve query policy" true
          (decision.request.necessity = necessity)
    | _ -> Alcotest.fail "unknown changed into a definitive answer"
  in
  check Optional Omit;
  check Required (Domain bound)

let harmless_guard () =
  let x = Expr.PVar "x" in
  let number = Expr.UnOp (IntToNum, x) in
  let condition = Expr.BinOp (number, FLessThan, Lit (Num 3.)) in
  let boolean =
    Expr.BinOp (UnOp (TypeOf, Expr.true_), Equal, Lit (Type BooleanType))
  in
  let req =
    {
      (request (Domain boolean)) with
      operation = Expr.true_;
      path = under root condition;
      loc = None;
    }
  in
  let calls = ref 0 in
  let answer : type a. a request -> a outcome =
   fun r ->
    incr calls;
    match r.goal with
    | Omit -> Alcotest.fail "extra reachability request"
    | Index _ -> Alcotest.fail "extra index request"
    | Domain _ ->
        Alcotest.check expr "retain numeric guard"
          (Expr.BinOp (BinOp (Expr.true_, And, condition), Impl, boolean))
          (obligation r);
        Established
  in
  let decision = ask { answer } req in
  Alcotest.(check bool) "keep operand" false (can_omit decision);
  Alcotest.(check int) "one domain request" 1 !calls

let invalid_operations () =
  let div = Expr.BinOp (Expr.int 1, IDiv, Expr.zero_i) in
  let nonzero = Expr.UnOp (Not, BinOp (Expr.zero_i, Equal, Expr.zero_i)) in
  let str = Expr.Lit (String "a") in
  let byte index = Expr.BinOp (str, StrNth, Lit index) in
  let offset = Expr.Lit (Int (Z.of_string "9007199254740991")) in
  let within =
    Expr.BinOp (offset, ILessThan, UnOp (LstLen, UnOp (StrToBytes, str)))
  in
  let dead = { answer = (fun _ -> Unreachable) } in
  let live = { answer = (fun _ -> Rejected "invalid operand") } in
  List.iter
    (fun (operation, goal) ->
      let req = { (request (Domain goal)) with operation } in
      Alcotest.check expr "guarded check"
        (Expr.BinOp (BinOp (Expr.true_, And, b), Impl, goal))
        (obligation req);
      Alcotest.(check bool) "omit under !b" true (can_omit (ask dead req));
      let result = ask live req in
      match result.outcome with
      | Rejected _ ->
          Alcotest.check expr "failure under b" operation
            result.request.operation
      | _ -> Alcotest.fail "lost live failure")
    [
      (div, nonzero);
      (byte (Constant MaxSafeInteger), within);
      (byte (Num 9007199254740991.), within);
      (read, bound);
    ]

let attribution () =
  let bad =
    Expr.BinOp (Expr.int 1, IDiv, Expr.BinOp (Expr.int 1, Equal, Expr.int 1))
  in
  let guard = Expr.BinOp (Expr.int 1, Or, Expr.true_) in
  let context = { answer = (fun _ -> Rejected "wrong operand type") } in
  List.iter
    (fun (operation, operand, typ, role) ->
      let goal = Expr.BinOp (UnOp (TypeOf, operand), Equal, Lit (Type typ)) in
      let req =
        { (request (Domain goal)) with operation; mode = Total; role }
      in
      let result = ask context req in
      Alcotest.(check bool) "rejection cannot skip" false (can_omit result);
      match result.outcome with
      | Rejected reason ->
          Alcotest.(check string) "reason" "wrong operand type" reason;
          Alcotest.check expr "original operation" operation
            result.request.operation;
          Alcotest.(check bool)
            "exact location, mode, role and scope" true (result.request = req)
      | _ -> Alcotest.fail "lost rejection")
    [
      (bad, Expr.BinOp (Expr.int 1, Equal, Expr.int 1), IntType, Value);
      (guard, Expr.int 1, BooleanType, Premise);
    ]

let siblings () =
  let first = request Omit in
  let other = { first with path = under root (Expr.UnOp (Not, b)) } in
  let context =
    {
      answer =
        (fun r ->
          if Expr.equal (exclusion r.path) (exclusion first.path) then
            Unreachable
          else Unresolved "no evidence");
    }
  in
  List.iter
    (fun (r, expected) ->
      Alcotest.(check bool)
        "only the proven path" expected
        (can_omit (ask context r)))
    [ (first, true); (other, false); (first, true) ]

let tests =
  List.map
    (fun (name, f) -> Alcotest.test_case name `Quick f)
    [
      ("guarded success versus path exclusion", guarded_success);
      ("quantifier scope and shadowing", shadowed_binders);
      ("optional and required uncertainty", uncertainty);
      ("harmless numeric guard", harmless_guard);
      ("division, static byte offsets and list bounds", invalid_operations);
      ("original operation and diagnostic", attribution);
      ("opposite sibling paths", siblings);
    ]
