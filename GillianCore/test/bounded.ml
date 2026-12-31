open Gillian.Gil_syntax
open Gil_syntax_tests.Ast_check
module Gamma = Gillian.Symbolic.Type_env
module PFS = Gillian.Symbolic.Pure_context
module Reduction = Gillian.Logic.Reduction
module Solver = Gillian.Logic.FOSolver

let x = Expr.LVar "#x"
let y = Expr.LVar "#y"
let xs = Expr.LVar "#xs"
let len = Expr.UnOp (LstLen, xs)
let integral e = Expr.UnOp (IsInt, e)
let to_int e = Expr.UnOp (NumToInt, e)
let to_num e = Expr.UnOp (IntToNum, e)
let eq l r = Expr.BinOp (l, Equal, r)
let offset = Expr.BinOp (Expr.num 1., FPlus, to_num len)
let product = Expr.BinOp (Expr.num 2., FTimes, x)

let type_env () =
  let gamma = Gamma.init () in
  Gamma.update gamma "#x" NumberType;
  Gamma.update gamma "#y" NumberType;
  Gamma.update gamma "#xs" ListType;
  gamma

let check ?(facts = []) term expected () =
  let gamma = type_env () in
  let pfs = PFS.of_list facts in
  Alcotest.check expr "reduction" expected
    (Reduction.reduce_lexpr ~matching:true ~gamma ~pfs term)

let entails ?(facts = []) goal expected () =
  let result =
    Solver.check_entailment ~matching:true Gillian.Utils.Containers.SS.empty
      (PFS.of_list facts) [ goal ] (type_env ())
  in
  Alcotest.(check bool) "entailment" expected result;
  if not expected then
    Alcotest.(check bool)
      "counterexample exists" true
      (Solver.check_satisfiability ~matching:true
         (Expr.negate goal :: facts)
         (type_env ()))

let times a b = Expr.BinOp (a, FTimes, b)
let add a b = Expr.BinOp (a, FPlus, b)
let le a b = Expr.BinOp (a, FLessThanEqual, b)
let lt a b = Expr.BinOp (a, FLessThan, b)
let byte n = [ integral n; le (Expr.num 0.) n; lt n (Expr.num 256.) ]

let tests =
  let scope = to_num (Expr.BinOp (Expr.int 2, IPlus, len)) in
  let scale = Expr.num 256. in
  let word = add (times x scale) y in
  let word_i =
    Expr.BinOp (Expr.BinOp (Expr.int 256, ITimes, to_int x), IPlus, to_int y)
  in
  let bounds = byte x @ byte y in
  let large = Expr.num 0x1p53 in
  let near = [ integral x; le (Expr.num 0.) x; lt x large ] in
  let rounded = add x (Expr.num 1.) in
  let twice = times x scale in
  let range = [ lt (Expr.num 1.) x; lt x (Expr.num 2.) ] in
  let shift = Expr.BinOp (to_num len, LeftShiftF, Expr.num 1.) in
  let at_boundary = [ le (Expr.num 0.) x; le x large; integral x ] in
  let neg = Expr.negate in
  let bound = Expr.BinOp (len, ILessThan, Expr.int_z (Z.shift_left Z.one 53)) in
  let read =
    Expr.LstSub
      ( Expr.NOp
          ( LstCat,
            [ Expr.EList [ Expr.num 0. ]; xs; Expr.EList [ Expr.num 1. ] ] ),
        to_int offset,
        Expr.one_i )
  in
  [
    ( "a two-entry scope has no suffix",
      `Quick,
      check (eq scope (Expr.num 2.)) (eq len Expr.zero_i) );
    ( "the upper endpoint has multiple integer preimages",
      `Quick,
      check (eq (to_num len) large) (eq (to_num len) large) );
    ( "the lower endpoint has multiple integer preimages",
      `Quick,
      check
        (eq (Expr.num (-0x1p53)) (to_num len))
        (eq (Expr.num (-0x1p53)) (to_num len)) );
    ( "strict comparison to an interior integer",
      `Quick,
      check
        (lt (to_num len) (Expr.num 256.))
        (Expr.BinOp (len, ILessThan, Expr.int 256)) );
    ( "reversed lower bound",
      `Quick,
      check
        (le (Expr.num 22.) (to_num len))
        (Expr.BinOp (Expr.int 22, ILessThanEqual, len)) );
    ("decode two bytes", `Quick, check ~facts:bounds (to_int word) word_i);
    ( "byte word is integral",
      `Quick,
      check ~facts:bounds (integral word) Expr.true_ );
    ( "strict bound permits the last exact increment",
      `Quick,
      check ~facts:near (to_int rounded)
        (Expr.BinOp (Expr.one_i, IPlus, to_int x)) );
    ( "rounded increment remains integral",
      `Quick,
      check ~facts:at_boundary (integral rounded) Expr.true_ );
    ( "inexact product remains integral",
      `Quick,
      check ~facts:near (integral twice) Expr.true_ );
    ( "integrality alone cannot justify cancellation",
      `Quick,
      check ~facts:[ integral x; integral y ] (integral word) (integral word) );
    ( "range alone does not imply an integer",
      `Quick,
      check
        ~facts:[ le (Expr.num 0.) x; lt x scale ]
        (integral product) (integral product) );
    ( "integral product can have fractional factors",
      `Quick,
      entails ~facts:[ integral product ] (integral x) false );
    ( "cast equality keeps fractional witnesses",
      `Quick,
      entails ~facts:range (neg (eq (to_int x) Expr.one_i)) false );
    ( "reversed cast equality keeps fractional witnesses",
      `Quick,
      entails ~facts:range (eq Expr.one_i (to_int x)) true );
    ( "integer image is not the original number",
      `Quick,
      entails
        ~facts:[ eq (to_num (to_int x)) (Expr.num 1.) ]
        (eq x (Expr.num 1.))
        false );
    ( "length alias does not imply integrality",
      `Quick,
      entails ~facts:[ eq len (to_int x) ] (eq (to_num len) x) false );
    ( "bounded length gives an exact index",
      `Quick,
      check ~facts:[ bound ] read (Expr.EList [ Expr.num 1. ]) );
    ( "no implicit machine bound for lists",
      `Quick,
      check (integral offset) (integral offset) );
    ( "fractional offset survives",
      `Quick,
      entails (eq (add (to_num len) (Expr.num 0.5)) (to_num len)) false );
    ("float shift retains its operand types", `Quick, check shift shift);
    ( "binary64 product rounds",
      `Quick,
      check (times (Expr.num 0.1) (Expr.num 10.)) (Expr.num 1.) );
    ( "binary64 cancellation rounds",
      `Quick,
      check (add (add large (Expr.num 1.)) (Expr.num (-0x1p53))) (Expr.num 0.)
    );
    ( "negative zero retains its sign",
      `Quick,
      check
        (Expr.UnOp (M_sgn, Expr.UnOp (FUnaryMinus, Expr.num 0.)))
        (Expr.num (-1.)) );
  ]

let check_at_endpoints () =
  let n z = Expr.num (Z.to_float z) in
  let edge = Z.shift_left Z.one 53 in
  let ranges =
    [
      (Z.neg edge, Z.succ (Z.neg edge));
      (Z.of_int (-256), Z.of_int 255);
      (Z.of_int (-1), Z.one);
      (Z.zero, Z.of_int 255);
      (Z.pred edge, edge);
    ]
  in
  let bounds e (lo, hi) = [ integral e; le (n lo) e; le e (n hi) ] in
  let reduce facts =
    Reduction.reduce_lexpr ~matching:true ~gamma:(type_env ())
      ~pfs:(PFS.of_list facts)
  in
  let subtract a b = Expr.BinOp (a, FMinus, b) in
  let expressions =
    [
      (add x y, ( +. ));
      (subtract x y, ( -. ));
      (times x y, ( *. ));
      (add (times x (Expr.num 256.)) y, fun a b -> (a *. 256.) +. b);
      (subtract (add x y) y, fun a b -> a +. b -. b);
    ]
  in
  List.iter
    (fun ((xl, xh) as xr) ->
      List.iter
        (fun ((yl, yh) as yr) ->
          let facts = bounds x xr @ bounds y yr in
          List.iter
            (fun (e, binary64) ->
              let reduced = reduce facts (to_int e) in
              List.iter
                (fun (a, b) ->
                  let eval expr =
                    let subst = function
                      | Expr.LVar "#x" -> (Some (n a), false)
                      | LVar "#y" -> (Some (n b), false)
                      | e -> (Some e, true)
                    in
                    reduce [] (Option.get (Expr.map_opt subst None expr))
                  in
                  Alcotest.check expr
                    "convert after evaluating the binary64 expression"
                    (Expr.int_z
                       (Z.of_float (binary64 (Z.to_float a) (Z.to_float b))))
                    (eval reduced))
                [ (xl, yl); (xl, yh); (xh, yl); (xh, yh) ])
            expressions)
        ranges)
    ranges

let check_mixed_offset () =
  let position = add x (add (Expr.num 2.) (add y (to_num len))) in
  let facts =
    [ integral x; integral y; le (Expr.num 0.) x; le (Expr.num 0.) y ]
  in
  let upper e = lt e (Expr.num 0x1p32) in
  let field = Expr.BinOp (len, ILessThan, Expr.int 65536) in
  let goal = integral position in
  check ~facts:(field :: facts) goal goal ();
  check ~facts:(upper x :: upper y :: facts) goal goal ();
  check ~facts:(field :: upper x :: upper y :: facts) goal Expr.true_ ()

let guarded_casts =
  let hi = Expr.num 0x1p53 in
  let unit = Expr.num 1. in
  let last = add x unit in
  let shifted = add (add x hi) unit in
  let wide = [ integral x; le (Expr.num 0.) x; le x hi ] in
  let large = Expr.int_z (Z.succ (Z.shift_left Z.one 53)) in
  let s = add (add hi unit) (Expr.num (-0x1p53)) in
  let p =
    times (Expr.num (1. +. Float.epsilon)) (Expr.num (1. -. Float.epsilon))
  in
  let negative = [ integral x; le (Expr.num (-10.)) x; lt x (Expr.num 0.) ] in
  [
    ( "mixed list and numeric offsets need all three bounds",
      `Quick,
      check_mixed_offset );
    ( "interval endpoints agree with concrete evaluation",
      `Quick,
      check_at_endpoints );
    ( "inclusive range retains the cast",
      `Quick,
      check ~facts:wide (to_int last) (to_int last) );
    ( "integral inputs without bounds retain the cast",
      `Quick,
      check ~facts:[ integral x ] (to_int last) (to_int last) );
    ( "do not reassociate an inexact intermediate",
      `Quick,
      check ~facts:(byte x) (to_int shifted) (to_int shifted) );
    ( "do not move cast into unbounded length arithmetic",
      `Quick,
      check (to_int offset) (to_int offset) );
    ( "rounding occurs before integer conversion",
      `Quick,
      check (to_int s) Expr.zero_i );
    ( "round trip agrees after cancellation",
      `Quick,
      check (to_num (to_int s)) (Expr.num 0.) );
    ( "rounded product agrees with integrality",
      `Quick,
      check (integral p) Expr.true_ );
    ("rounded product converts to one", `Quick, check (to_int p) Expr.one_i);
    ( "a large integer can lose a bit",
      `Quick,
      check (to_int (to_num large)) (Expr.int_z (Z.shift_left Z.one 53)) );
    ( "negative operands",
      `Quick,
      check ~facts:negative
        (to_int (times x (Expr.num (-2.))))
        (Expr.BinOp (to_int x, ITimes, Expr.int (-2))) );
  ]

let concrete_integrality n expected () =
  Alcotest.check expr "concrete IsInt" (Expr.bool expected)
    (Expr.Lit (Engine.CExprEval.evaluate_unop IsInt (Num n)));
  check (integral (Expr.num n)) (Expr.bool expected) ()

let byte_split () =
  let hi = Expr.LVar "#a" and lo = Expr.LVar "#b" in
  let word = Expr.BinOp (BinOp (Expr.int 256, ITimes, hi), IPlus, lo) in
  let bounds e =
    Expr.[ BinOp (zero_i, ILessThanEqual, e); BinOp (e, ILessThan, int 256) ]
  in
  let gamma = type_env () in
  Gamma.update gamma "#a" IntType;
  Gamma.update gamma "#b" IntType;
  let reduce facts =
    Reduction.reduce_lexpr ~matching:true ~gamma ~pfs:(PFS.of_list facts)
  in
  let facts = bounds hi @ bounds lo in
  List.iter
    (fun n ->
      let expected =
        if n < 0 || n > 65535 then Expr.false_
        else
          Expr.BinOp
            (eq hi (Expr.int (n / 256)), And, eq lo (Expr.int (n mod 256)))
      in
      List.iter
        (fun goal ->
          Alcotest.check expr "split a bounded word" expected
            (reduce facts goal);
          Alcotest.(check bool)
            "missing bounds" false
            (Expr.equal expected (reduce (bounds hi) goal)))
        [
          eq word (Expr.int n);
          eq (Expr.int n) word;
          eq (to_num word) (Expr.num (float_of_int n));
        ])
    [ 257; 0; 255; 256; 65535; -1; 65536 ]

let integrality =
  let large = Expr.num 0x1p53 in
  let plus = add x (Expr.num 1.) in
  let neg = Expr.UnOp (FUnaryMinus, x) in
  let range = [ integral x; le large x; le x (Expr.num 0x1p54) ] in
  [
    ("negative zero", `Quick, concrete_integrality (-0.) true);
    ("large finite integer", `Quick, concrete_integrality 0x1p90 true);
    ("NaN", `Quick, concrete_integrality Float.nan false);
    ("infinity", `Quick, concrete_integrality infinity false);
    ("fractional number", `Quick, concrete_integrality 0.5 false);
    ("bounded byte decomposition", `Quick, byte_split);
    ( "retain a numeric binding for substitution",
      `Quick,
      check ~facts:(byte x) (eq x (Expr.num 1.)) (eq x (Expr.num 1.)) );
    ("negation preserves integrality", `Quick, check (integral neg) (integral x));
    ( "rounded sums stay integral",
      `Quick,
      check ~facts:range (integral plus) Expr.true_ );
    ( "rounded sums retain their cast",
      `Quick,
      check ~facts:range (to_int plus) (to_int plus) );
    ( "a rounded intermediate stays in the cast after cancellation",
      `Quick,
      let e = Expr.BinOp (plus, FMinus, x) in
      check ~facts:range (to_int e) (to_int e) );
    ( "rounding can absorb a fraction",
      `Quick,
      check (integral (add large (Expr.num 0.5))) Expr.true_ );
    ( "a signed zero does not survive a cast through integers",
      `Quick,
      check (Expr.UnOp (M_sgn, to_num (to_int (Expr.num (-0.))))) (Expr.num 1.)
    );
    ( "integer embedding can overflow",
      `Quick,
      check
        (integral (to_num (Expr.int_z (Z.shift_left Z.one 1024))))
        Expr.false_ );
    ( "a finite product can overflow on the next step",
      `Quick,
      let p = times (times x (Expr.num 0x1p500)) (Expr.num 0x1p500) in
      check ~facts:range (integral p) (integral p) );
    ( "zero times an unknown number can be NaN",
      `Quick,
      let e = integral (times x (Expr.num 0.)) in
      check e e );
    ( "negative unit preserves integrality",
      `Quick,
      check (integral (times x (Expr.num (-1.)))) (integral x) );
    ( "possible overflow",
      `Quick,
      check ~facts:[ integral x ] (integral product) (integral product) );
    ( "rounding can absorb a nonzero addend",
      `Quick,
      check (eq (add (Expr.num 1.) x) x) (eq (add (Expr.num 1.) x) x) );
  ]

let real_casts =
  let sat fs expected () =
    let gamma = Gamma.as_hashtbl (type_env ()) in
    Alcotest.(check bool)
      "satisfiability in SMT reals" expected
      (Smt.is_sat (Expr.Set.of_list fs) gamma)
  in
  let half = eq x (Expr.num 0.5) in
  let sum = add x (add (Expr.num 2.) (add y (to_num len))) in
  let integer_sum =
    Expr.BinOp
      (to_int x, IPlus, BinOp (Expr.int 2, IPlus, BinOp (to_int y, IPlus, len)))
  in
  let different = Expr.negate (eq (to_int sum) integer_sum) in
  let both = [ integral x; integral y ] in
  [
    ( "mixed offset is integral",
      `Quick,
      sat (Expr.negate (integral sum) :: both) false );
    ("mixed cast preserves the sum", `Quick, sat (different :: both) false);
    ( "do not reuse a positive hypothesis across queries",
      `Quick,
      sat [ different; half; eq y (Expr.num 0.5) ] true );
    ("retain the integral premise", `Quick, sat [ integral x; half ] false);
    ( "a disjunct supplies no global fact",
      `Quick,
      sat
        [
          Expr.BinOp (integral x, Or, half);
          half;
          Expr.negate (integral (add x (Expr.num 1.)));
        ]
        true );
    ( "a product supplies no factor fact",
      `Quick,
      sat
        [
          integral product;
          half;
          Expr.negate
            (eq (to_int product) (Expr.BinOp (Expr.int 2, ITimes, to_int x)));
        ]
        true );
    ( "scale and subtract integral reals",
      `Quick,
      let lhs = Expr.UnOp (FUnaryMinus, BinOp (product, FMinus, y)) in
      let rhs =
        Expr.BinOp (to_int y, IMinus, BinOp (Expr.int 2, ITimes, to_int x))
      in
      sat (Expr.negate (eq (to_int lhs) rhs) :: both) false );
    ( "shadowing hides the assumption",
      `Quick,
      sat
        [
          integral x;
          Expr.ForAll
            ([ ("#x", Some NumberType) ], integral (add x (Expr.num 1.)));
        ]
        false );
  ]
