open Gillian.Gil_syntax
open Gil_syntax_tests.Ast_check
module Gamma = Gillian.Symbolic.Type_env
module PFS = Gillian.Symbolic.Pure_context
module SS = Gillian.Utils.Containers.SS
module Reduction = Gillian.Logic.Reduction

let var name = Expr.LVar ("#" ^ name)
let a, b, p, q, s, t = (var "a", var "b", var "p", var "q", var "s", var "t")
let len x = Expr.UnOp (LstLen, x)
let cat xs = Expr.NOp (LstCat, xs)
let eq x y = Expr.BinOp (x, Equal, y)
let both x y = Expr.BinOp (x, And, y)
let add x y = Expr.BinOp (x, IPlus, y)
let offset n x = add (Expr.int n) x
let size = Expr.UnOp (NumToInt, var "size")
let byte = Expr.EList [ Expr.int 7 ]

let gamma () =
  let g = Gamma.init () in
  List.iter
    (fun k -> Gamma.update g ("#" ^ k) ListType)
    [ "a"; "b"; "p"; "q"; "s"; "t" ];
  Gamma.update g "#size" NumberType;
  Gamma.update g "#n" IntType;
  g

let check name facts left right expected =
  Alcotest.test_case name `Quick (fun () ->
      let result =
        Reduction.understand_lstcat (PFS.of_list facts) (gamma ()) left right
      in
      let formula =
        Option.map
          (fun (e, vars) ->
            Alcotest.(check bool) "no witnesses" true (SS.is_empty vars);
            e)
          result
      in
      Alcotest.check (Alcotest.option expr) "decomposition" expected formula)

let shared =
  [ eq (offset 21 (add (len a) (len b))) size; eq size (offset 20 (len p)) ]

let whole = [ byte; a; b; t ]
let parts = [ p; s ]
let aligned = both (eq (cat [ byte; a; b ]) p) (eq t s)

let discharge facts goal () =
  let lhs = PFS.of_list facts in
  let rhs = PFS.of_list [ goal ] in
  ignore
    (Gillian.Logic.Simplifications.simplify_implication ~matching:true SS.empty
       lhs rhs (gamma ()));
  Alcotest.(check bool)
    "discharged without SMT" true
    (List.for_all (Expr.equal Expr.true_) (PFS.to_list rhs));
  Alcotest.(check bool) "consistent premises" false (PFS.mem lhs Expr.false_)

let preserve_types () =
  let g = gamma () in
  let unknown = var "unknown" in
  let read = Expr.BinOp (unknown, LstNth, Expr.zero_i) in
  let facts = PFS.of_list (eq read (Expr.num 0.) :: shared) in
  ignore (Reduction.understand_lstcat facts g whole parts);
  Alcotest.(check bool)
    "unrelated variable remains untyped" true
    (Option.is_none (Gamma.get g "#unknown"))

let tests =
  let view = cat [ a; b ] in
  let split = eq (cat [ a; b; t ]) (cat [ p; q; s ]) in
  let lengths =
    [ eq (add (len a) (len b)) size; eq (add (len p) (len q)) size ]
  in
  let half = Expr.UnOp (NumToInt, Expr.num 0.5) in
  let sum = Expr.UnOp (NumToInt, BinOp (Expr.num 0.5, FPlus, Expr.num 0.5)) in
  let product x = Expr.BinOp (var "n", ITimes, len x) in
  [
    check "shared offset through opaque cast" shared whole parts (Some aligned);
    check "reversed equation and facts" (List.rev shared) parts whole
      (Some (both (eq p (cat [ byte; a; b ])) (eq s t)));
    check "multiple pieces on both sides"
      [ eq (add (len a) (len b)) size; eq (add (len p) (len q)) size ]
      [ a; b; t ] [ p; q; s ]
      (Some (both (eq (cat [ a; b ]) (cat [ p; q ])) (eq t s)));
    check "outer alignment survives a shared inner boundary"
      (eq (len a) (len p) :: lengths)
      [ a; b; t ] [ p; q; s ]
      (Some (both (eq view (cat [ p; q ])) (eq t s)));
    check "canonical sum" [] [ a; b; t ] [ b; a; s ]
      (Some (both (eq (cat [ a; b ]) (cat [ b; a ])) (eq t s)));
    check "direct integer difference"
      [ eq (offset 1 (len a)) (offset 1 (len p)) ]
      [ a; t ] [ p; s ]
      (Some (both (eq a p) (eq t s)));
    check "off by one"
      [ eq (offset 21 (add (len a) (len b))) size; eq size (offset 19 (len p)) ]
      whole parts None;
    check "only total lengths agree"
      [ eq (add (len a) (len t)) (add (len p) (len s)) ]
      [ a; t ] [ p; s ] None;
    check "unrelated lengths" [ eq (len b) (len q) ] [ a; t ] [ p; s ] None;
    check "cyclic aliases"
      [ eq (var "n") size; eq size (var "n") ]
      whole parts None;
    check "fractional casts do not distribute"
      [
        eq (offset 1 (len a)) (offset 1 sum);
        eq (offset 1 (len p)) (offset 1 (add half half));
      ]
      [ a; t ] [ p; s ] None;
    check "unknown multiplier can be zero"
      [ eq (product a) (product p) ]
      [ a; t ] [ p; s ] None;
    check "zero length prefixes"
      [ eq (len a) Expr.zero_i; eq (len p) Expr.zero_i ]
      [ a; t ] [ p; s ]
      (Some (both (eq a p) (eq t s)));
    Alcotest.test_case "simplification discharges suffix" `Quick
      (discharge (eq (cat whole) (cat parts) :: shared) (eq s t));
    Alcotest.test_case "shared view prefix" `Quick
      (discharge (split :: lengths)
         (eq p (Expr.LstSub (view, Expr.zero_i, len p))));
    Alcotest.test_case "keep type environment local" `Quick preserve_types;
  ]
