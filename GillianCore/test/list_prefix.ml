open Gillian.Gil_syntax
module Gamma = Gillian.Symbolic.Type_env
module PFS = Gillian.Symbolic.Pure_context
module Reduction = Gillian.Logic.Reduction

let expr = Alcotest.testable Expr.pp Expr.equal
let a = Expr.LVar "#a"
let x = Expr.LVar "#x"
let y = Expr.LVar "#y"
let z = Expr.LVar "#z"
let cat parts = Expr.NOp (LstCat, parts)
let len e = Expr.UnOp (LstLen, e)
let eq l r = Expr.BinOp (l, Equal, r)
let after prefix whole = Expr.LstSub (whole, len prefix, Expr.one_i)
let first whole = Expr.LstSub (whole, Expr.zero_i, Expr.one_i)

let check name facts term expected =
  Alcotest.test_case name `Quick (fun () ->
      let gamma = Gamma.init () in
      List.iter
        (fun v -> Gamma.update gamma v ListType)
        [ "#a"; "#x"; "#y"; "#z" ];
      List.iter (fun v -> Gamma.update gamma v IntType) [ "#i"; "#n" ];
      let pfs = PFS.of_list facts in
      let previous =
        Sys.signal Sys.sigalrm
          (Sys.Signal_handle (fun _ -> failwith "Reduction timed out"))
      in
      ignore (Unix.alarm 1);
      Fun.protect
        ~finally:(fun () ->
          ignore (Unix.alarm 0);
          Sys.set_signal Sys.sigalrm previous)
        (fun () ->
          List.iter
            (fun matching ->
              Alcotest.check expr "reduction" expected
                (Reduction.reduce_lexpr ~matching ~gamma ~pfs term))
            [ true; false ]))

let tests =
  let unchanged name facts term = check name facts term term in
  let b = cat [ x; a ] and c = cat [ y; a ] in
  let nan_list = Expr.EList [ Expr.num nan; x ] in
  let slice = Expr.LstSub (b, LVar "#i", LVar "#n") in
  let split = cat [ Expr.LstSub (slice, Expr.zero_i, len a); z ] in
  [
    unchanged "slice equals its decomposition"
      [ eq slice split ]
      (after a slice);
    unchanged "whole list cycle" [ eq b c ] (after a b);
    unchanged "prefix cycle" [ eq a x ] (after a (cat [ z; a; x ]));
    check "cycle still allows arithmetic slice reduction"
      [ eq a x; Expr.BinOp (len a, ILessThanEqual, len z) ]
      (after a (cat [ Expr.LstSub (z, Expr.zero_i, len a); a; x ]))
      (first (cat [ a; x ]));
    check "direct prefix" [] (after a (cat [ a; y ])) (first y);
    check "whole list equality" [ eq x (cat [ a; y ]) ] (after a x) (first y);
    check "reverse equality" [ eq (cat [ a; y ]) x ] (after a x) (first y);
    check "look up the remaining singleton tail as written"
      [ eq a (cat [ x; y ]); eq (cat [ z ]) (cat [ y; x ]) ]
      (after a (cat [ x; z ]))
      (first x);
    unchanged "do not expand through a new singleton alias"
      [ eq a (cat [ x; y ]); eq z (cat [ y; x ]) ]
      (after a (cat [ x; z ]));
    unchanged "a nested concatenation is not a direct prefix"
      [ eq x (cat [ cat [ a; y ] ]) ]
      (after a x);
    unchanged "preserve list element comparison for NaN"
      [ eq a (cat [ nan_list; y ]) ]
      (after a (cat [ nan_list; y; z ]));
    check "same prefix at distinct positions"
      [ eq a (cat [ x; x ]) ]
      (after a (cat [ x; x; z ]))
      (first z);
    check "prefix equality"
      [ eq a (cat [ x; y ]) ]
      (after a (cat [ x; y; z ]))
      (first z);
    unchanged "ambiguous decomposition"
      [ eq x (cat [ a; y ]); eq x (cat [ a; z ]) ]
      (after a x);
  ]
