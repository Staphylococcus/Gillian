open Gillian.Gil_syntax
open Gil_syntax_tests.Ast_check
module Gamma = Gillian.Symbolic.Type_env
module Reduction = Gillian.Logic.Reduction

let cast = Expr.UnOp (NumToInt, LVar "#x")
let n = Expr.LVar "#n"

let preserves left right () =
  let gamma = Gamma.init () in
  Gamma.update gamma "#x" NumberType;
  Gamma.update gamma "#n" IntType;
  let equality = Expr.BinOp (left, Equal, right) in
  Alcotest.check expr "integer equality" equality
    (Reduction.reduce_lexpr ~gamma equality)

let tests =
  [
    ("cast on the left", `Quick, preserves cast n);
    ("cast on the right", `Quick, preserves n cast);
  ]
