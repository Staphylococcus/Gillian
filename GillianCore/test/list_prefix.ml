open Gillian.Gil_syntax
module Gamma = Gillian.Symbolic.Type_env
module PFS = Gillian.Symbolic.Pure_context
module Reduction = Gillian.Logic.Reduction

let expr = Alcotest.testable Expr.pp Expr.equal
let binding = Alcotest.(pair string (testable Type.pp Type.equal))
let a = Expr.LVar "#a"
let x = Expr.LVar "#x"
let y = Expr.LVar "#y"
let z = Expr.LVar "#z"
let cat parts = Expr.NOp (LstCat, parts)
let len e = Expr.UnOp (LstLen, e)
let eq l r = Expr.BinOp (l, Equal, r)

let after ?(size = Expr.one_i) prefix whole =
  Expr.LstSub (whole, len prefix, size)

let first whole = Expr.LstSub (whole, Expr.zero_i, Expr.one_i)

let test ?(timeout = 1) name run =
  Alcotest.test_case name `Quick (fun () ->
      let previous =
        Sys.signal Sys.sigalrm
          (Sys.Signal_handle (fun _ -> failwith "Prefix test timed out"))
      in
      ignore (Unix.alarm timeout);
      Fun.protect
        ~finally:(fun () ->
          ignore (Unix.alarm 0);
          Sys.set_signal Sys.sigalrm previous)
        (fun () ->
          List.iter
            (fun matching ->
              let gamma = Gamma.init () in
              List.iter
                (fun v -> Gamma.update gamma v ListType)
                [ "#a"; "#x"; "#y"; "#z" ];
              List.iter (fun v -> Gamma.update gamma v IntType) [ "#i"; "#n" ];
              run ~matching ~gamma)
            [ true; false ]))

let check name facts term expected =
  test name (fun ~matching ~gamma ->
      let pfs = PFS.of_list facts in
      let types () = List.sort compare (Gamma.to_list gamma) in
      let before = types () in
      let result = Reduction.reduce_lexpr ~matching ~gamma ~pfs term in
      Alcotest.check expr
        (Printf.sprintf "reduction (matching=%b)" matching)
        expected result;
      Alcotest.(check (list expr)) "path facts" facts (PFS.to_list pfs);
      Alcotest.(check (list binding)) "type bindings" before (types ()))

let unchanged name facts term = check name facts term term
let b = cat [ x; a ]
let c = cat [ y; a ]
let nan_list = Expr.EList [ Expr.num nan; x ]
let cycle = cat [ z; a; x ]
let fallback = cat [ Expr.LstSub (z, Expr.zero_i, len a); a; x ]
let bounds = Expr.BinOp (len a, ILessThanEqual, len z)

let tests =
  let n = Expr.LVar "#n" in
  let two = Expr.int 2 in
  [
    check "preserve a symbolic size after equality lookup"
      [ eq x (cat [ a; y ]) ]
      (after ~size:n a x)
      (Expr.LstSub (y, Expr.zero_i, n));
    check "take two elements from a longer suffix"
      [ eq x (cat [ a; Expr.EList [ Expr.int 7; Expr.int 8; Expr.int 9 ] ]) ]
      (after ~size:two a x)
      (Expr.EList [ Expr.int 7; Expr.int 8 ]);
    check "exact prefix leaves an empty suffix" [] (after ~size:n a a)
      (Expr.LstSub (Expr.EList [], Expr.zero_i, n));
    unchanged "unresolved prefix keeps its offset" [] (after ~size:n a z);
    check "consume part of an explicit list via an alias"
      [ eq a (Expr.EList [ x ]) ]
      (after a (Expr.EList [ x; y; z ]))
      (Expr.EList [ y ]);
    check "direct prefix" [] (after a (cat [ a; y ])) (first y);
    check "whole list equality" [ eq x (cat [ a; y ]) ] (after a x) (first y);
    check "reverse equality" [ eq (cat [ a; y ]) x ] (after a x) (first y);
    check "look up the remaining singleton tail as written"
      [ eq a (cat [ x; y ]); eq (cat [ z ]) (cat [ y; x ]) ]
      (after a (cat [ x; z ]))
      (first x);
    unchanged "preserve list element comparison for NaN"
      [ eq a (cat [ nan_list; y ]) ]
      (after a (cat [ nan_list; y; z ]));
    check "prefix equality"
      [ eq a (cat [ x; y ]) ]
      (after a (cat [ x; y; z ]))
      (first z);
    check "ambiguous prefix still allows a unique whole-list equality"
      [
        eq a (cat [ x; y ]);
        eq a (cat [ x; z ]);
        eq (cat [ y; x; z ]) (cat [ a; y ]);
      ]
      (after a (cat [ y; x; z ]))
      (first y);
  ]

let search =
  let slice = Expr.LstSub (b, LVar "#i", LVar "#n") in
  let split = cat [ Expr.LstSub (slice, Expr.zero_i, len a); z ] in
  [
    unchanged "slice equals its decomposition"
      [ eq slice split ]
      (after a slice);
    unchanged "whole list cycle" [ eq b c ] (after a b);
    unchanged "prefix cycle" [ eq a x ] (after a cycle);
    check "cycle still allows arithmetic slice reduction"
      [ eq a x; bounds ]
      (after a fallback)
      (first (cat [ a; x ]));
    check "same prefix at distinct positions"
      [ eq a (cat [ x; x ]) ]
      (after a (cat [ x; x; z ]))
      (first z);
    check "same prefix follows two whole equalities"
      [ eq z b; eq b (cat [ a; y ]) ]
      (after a z) (first y);
    check "same whole under two prefix aliases"
      [ eq a (cat [ x; y ]); eq x z ]
      (after a (cat [ z; y; z ]))
      (first z);
    check "a completed search can run again for a sibling"
      [ eq a (cat [ y; x; x ]); eq (cat [ z ]) (cat [ x; z ]) ]
      (after a (cat [ y; z ]))
      (first z);
    unchanged "whole list cycle containing NaN"
      [ eq (cat [ x; a; nan_list ]) (cat [ y; a; nan_list ]) ]
      (after a (cat [ x; a; nan_list ]));
    test "search history stays local to one reduction" (fun ~matching ~gamma ->
        let cyclic = PFS.of_list [ eq a x ] in
        let resolved = PFS.of_list [ eq cycle (cat [ a; y ]) ] in
        let term = after a cycle in
        let reduce pfs = Reduction.reduce_lexpr ~matching ~gamma ~pfs term in
        Alcotest.check expr "cycle" term (reduce cyclic);
        Alcotest.check expr "fresh lookup" (first y) (reduce resolved);
        Alcotest.check expr "repeated lookup" (first y) (reduce resolved);
        Alcotest.check expr "original context" term (reduce cyclic));
  ]

let seven = Expr.EList [ Expr.int 7 ]

let check_sat pc label formula outcomes =
  let sat = Gillian.Monadic.FOSolver.sat ~pc in
  Alcotest.(check bool) label (List.mem true outcomes) (sat formula);
  Alcotest.(check bool)
    ("not " ^ label) (List.mem false outcomes)
    (sat (Expr.Infix.not formula))

let check_branches ?(check_inputs = fun _ _ -> ()) name facts source expected =
  let open Gillian.Monadic in
  test ~timeout:5 name (fun ~matching ~gamma ->
      let pc = Pc.make ~matching ~gamma ~pfs:(PFS.of_list facts) () in
      let guard = eq seven (after a source) in
      let branches =
        Delayed.branch_on guard
          ~then_:(fun () -> Delayed.return true)
          ~else_:(fun () -> Delayed.return false)
        |> Delayed.resolve ~curr_pc:pc
      in
      Alcotest.(check (list bool))
        "successors" expected
        (List.map Branch.value branches |> List.sort Bool.compare);
      check_sat pc "guard" guard expected;
      List.iter
        (fun branch ->
          let pc = Branch.pc branch and taken = Branch.value branch in
          check_inputs pc taken;
          check_sat pc "guard" guard [ taken ])
        branches)

let branches =
  let check_inputs pc taken =
    check_sat pc "a = [7]" (eq a seven) [ taken ];
    check_sat pc "z = [7]" (eq z seven) [ false; true ]
  in
  let singleton e = eq (len e) Expr.one_i in
  let known n = [ eq z (cat [ a; Expr.EList [ Expr.int n ] ]) ] in
  [
    check_branches ~check_inputs "cycle preserves both feasible successors"
      [ eq a x; singleton a; singleton z ]
      cycle [ false; true ];
    check_branches ~check_inputs "arithmetic fallback preserves both successors"
      [ eq a x; singleton a; singleton z; bounds ]
      fallback [ false; true ];
    check_branches "known suffix satisfies the guard" (known 7) z [ true ];
    check_branches "known suffix contradicts the guard" (known 8) z [ false ];
  ]
