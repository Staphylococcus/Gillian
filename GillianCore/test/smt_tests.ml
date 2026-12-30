open Gillian.Gil_syntax
module Gamma = Gillian.Symbolic.Type_env
module PFS = Gillian.Symbolic.Pure_context
module Solver = Gillian.Logic.FOSolver

let xs = Expr.LVar "#xs"
let read = Expr.BinOp (xs, LstNth, Expr.zero_i)
let len x = Expr.UnOp (LstLen, x)
let eq x y = Expr.BinOp (x, Equal, y)
let lt x y = Expr.BinOp (x, FLessThan, y)
let plus_one = Expr.BinOp (read, FPlus, Expr.num 1.)
let element_type t = eq (Expr.UnOp (TypeOf, read)) (Expr.Lit (Type t))

(* An exact length lets simplification replace the read with a typed variable. *)
let nonempty = Expr.BinOp (Expr.zero_i, ILessThan, len xs)

let gamma () =
  let g = Gamma.init () in
  Gamma.update g "#xs" ListType;
  g

let satisfiability () =
  let check side goal =
    let sat t =
      Solver.check_satisfiability [ nonempty; element_type t; goal ] (gamma ())
    in
    Alcotest.(check bool) (side ^ " number") true (sat NumberType);
    Alcotest.(check bool) (side ^ " boolean") false (sat BooleanType)
  in
  check "right" (lt (Expr.num 0.) plus_one);
  check "left" (lt plus_one (Expr.num 0.));
  check "equality" (eq plus_one (Expr.num 2.));
  check "reversed equality" (eq (Expr.num 2.) plus_one)

let entailment () =
  let facts =
    PFS.of_list [ nonempty; element_type NumberType; lt (Expr.num 0.) read ]
  in
  let entails lower =
    Solver.check_entailment Gillian.Utils.Containers.SS.empty facts
      [ lt (Expr.num lower) plus_one ]
      (gamma ())
  in
  Alcotest.(check bool) "positive read plus one exceeds one" true (entails 1.);
  Alcotest.(check bool) "one is a counterexample" false (entails 2.)

let repeat () =
  let values = Expr.BinOp (plus_one, LstRepeat, Expr.int 2) in
  let first = Expr.BinOp (values, LstNth, Expr.zero_i) in
  let check name goal expected =
    let fs = Expr.Set.of_list [ eq xs (Expr.EList [ Expr.num 1. ]); goal ] in
    let model = Smt.exec_sat fs (Gamma.as_hashtbl (gamma ())) in
    Alcotest.(check bool) name expected (Option.is_some model)
  in
  let valid = eq (len values) (Expr.int 2) in
  let wrong_element = eq first (Expr.num 3.) in
  check "cold encoding" valid true;
  check "same repeat, wrong length" (eq (len values) (Expr.int 3)) false;
  check "same repeat, wrong element" wrong_element false;
  check "replay satisfiable query after reset" valid true;
  check "replay unsatisfiable query after reset" wrong_element false

let tests =
  [
    ("guarded operands", `Quick, satisfiability);
    ("guarded entailment", `Quick, entailment);
    ("repeat constraints across queries", `Quick, repeat);
  ]
