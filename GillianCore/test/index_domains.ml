open Gillian.Gil_syntax
open Live_proof_context_tests

let x = Expr.LVar "#x"
let cast n = Expr.UnOp (IntToNum, n)
let str = Expr.string "abcd"
let units = Utf16_values.value [ 97; 98; 99; 100 ]

let range x lower upper =
  [
    Expr.BinOp (Expr.int lower, ILessThanEqual, x);
    Expr.BinOp (x, ILessThan, Expr.int upper);
  ]

let integer_only goals =
  let inspect = function
    | Expr.UnOp ((IntToNum | NumToInt | IsInt), _) as e ->
        Alcotest.failf "unexpected mixed conversion in solver goal %a" Expr.pp e
    | e -> (Some e, true)
  in
  List.iter (fun goal -> ignore (Expr.map_opt inspect None goal)) goals

let exercise ?(wrap = Fun.id) s read valid =
  let e = wrap (Expr.BinOp (read, Equal, read)) in
  List.iter
    (fun run ->
      match run () with
      | () when valid -> ()
      | () -> Alcotest.failf "accepted invalid %a" Expr.pp read
      | exception Domain.Check_failed { request; outcome = Rejected _ }
        when not valid ->
          same "read fails before reflexivity" read request.operation;
          Alcotest.(check bool)
            "source location" true
            (request.loc = Some source))
    [
      (fun () -> check Partial s e);
      (fun () -> same "preserve expression" e (prepare Partial s e));
    ]

let bounded source op offset limit =
  let read = Expr.BinOp (source, op, offset) in
  List.iter
    (fun (lo, hi, valid) ->
      let s = state [ ("#x", Type.IntType) ] (range x lo hi) in
      Solver.with_entailment_observer integer_only (fun () ->
          exercise s read valid))
    [
      (0, 3, true); (0, limit, true); (0, limit + 1, false); (-2, limit, false);
    ]

let test name run =
  Alcotest.test_case name `Quick (fun () -> with_mode Partial run)

let byte src i = Expr.BinOp (src, StrNth, i)
let shifted n = Expr.BinOp (Expr.num 1., FPlus, cast n)
let i = Expr.LVar "#i"
let string = Expr.LVar "#s"
let size = Expr.UnOp (LstLen, UnOp (StrToBytes, string))
let min_length n = Expr.BinOp (Expr.int (n - 1), ILessThan, size)

let under kind name guard e =
  Expr.ForAll ([ (name, Some kind) ], BinOp (guard, Impl, e))

let aliases () =
  List.iter
    (fun (hi, valid) ->
      let s =
        state
          ~store:[ ("n", shifted x); ("b", str) ]
          [ ("#x", Type.IntType) ]
          (range x 0 hi)
      in
      let index = Expr.PVar "n" in
      Solver.with_entailment_observer integer_only (fun () ->
          exercise s (byte (PVar "b") index) valid;
          exercise
            ~wrap:(fun e -> Expr.ForAll ([ ("#x", Some Type.IntType) ], e))
            s (byte str index) valid))
    [ (3, true); (4, false) ]

let quantified () =
  let s = state [ ("#i", Type.IntType) ] (range i 0 2) in
  List.iter
    (fun (hi, valid) ->
      let wrap = under Type.IntType "#i" (Expr.conjunct (range i 0 hi)) in
      Solver.with_entailment_observer integer_only (fun () ->
          exercise ~wrap s (byte str (shifted i)) valid))
    [ (3, true); (4, false) ]

let symbolic_lengths () =
  let types = [ ("#s", Type.StringType); ("#x", IntType) ] in
  List.iter
    (fun (n, valid) ->
      let s = state types (min_length n :: range x 0 3) in
      Solver.with_entailment_observer integer_only (fun () ->
          exercise s (byte string (shifted x)) valid))
    [ (4, true); (3, false) ];
  let s =
    state types [ min_length 1; Expr.BinOp (size, ILessThan, Expr.int 5) ]
  in
  Solver.with_entailment_observer integer_only (fun () ->
      exercise s (byte string (cast (BinOp (size, IMinus, Expr.one_i)))) true;
      exercise s (byte string (cast size)) false)

let number_indices () =
  let types = [ ("#i", Type.NumberType); ("#s", StringType) ] in
  List.iter
    (fun (hi, valid) ->
      let s =
        state types
          [
            min_length 2;
            Expr.UnOp (IsInt, i);
            Expr.BinOp (Expr.num 0., FLessThanEqual, i);
            Expr.BinOp (i, FLessThan, Expr.num hi);
          ]
      in
      exercise s (byte string i) valid)
    [ (2., true); (3., false) ];
  let s = state types [ min_length 2 ] in
  List.iter
    (fun (n, valid) ->
      let wrap = under Type.NumberType "#i" (BinOp (i, Equal, Expr.num n)) in
      exercise ~wrap s (byte string i) valid)
    [ (1., true); (2., false); (0.5, false); (-1., false) ]

let store_string () =
  let wrap =
    under Type.NumberType "#i"
      (BinOp (i, Equal, BinOp (Expr.num 1., FPlus, Expr.num 2.)))
  in
  List.iter
    (fun (source, valid) ->
      let s = state ~store:[ ("b", Expr.string source) ] [] [] in
      exercise ~wrap s (byte (PVar "b") i) valid)
    [ ("abcd", true); ("abc", false) ]

let distinct_units () =
  let s = state [ ("#x", Type.IntType) ] (range x 1 2) in
  exercise s (byte (Expr.string "é") (cast x)) true;
  exercise s (BinOp (Utf16_values.value [ 233 ], Utf16Nth, cast x)) false

let boundary () =
  let limit = Z.shift_left Z.one 53 in
  let pin n =
    state
      [ ("#x", Type.IntType) ]
      [
        Expr.BinOp (Expr.int_z n, ILessThanEqual, x);
        Expr.BinOp (x, ILessThanEqual, Expr.int_z n);
      ]
  in
  let offset e = Expr.BinOp (e, FMinus, Expr.num (Z.to_float limit)) in
  let pending s n =
    let op = byte str (offset n) in
    let models = ref 0 in
    match
      Live.prepare ~mode:Partial ~role:Value ~closed_entry:false
        ~on_model:(fun _ -> incr models)
        s op
    with
    | _ -> Alcotest.fail "used a rounded intermediate as an exact integer"
    | exception Domain.Check_failed { request; outcome = Unresolved _ } ->
        same "unresolved precision at the read" op request.operation;
        Alcotest.(check int)
          "precision failure gives no counterexample" 0 !models
  in
  Solver.with_entailment_observer integer_only (fun () ->
      exercise (pin limit) (byte str (offset (cast x))) true;
      pending (pin (Z.succ limit)) (cast x);
      pending (pin limit) (shifted x))

let number_binders () =
  let s = state [ ("#s", Type.StringType) ] [ min_length 2 ] in
  let pin = under Type.NumberType "#i" (BinOp (i, Equal, Expr.num 1.)) in
  let wrap name e = pin (ForAll ([ (name, Some Type.NumberType) ], e)) in
  exercise ~wrap:(wrap "#j") s (byte string i) true;
  exercise ~wrap:(wrap "#i") s (byte string i) false;
  List.iter
    (fun (n, valid) ->
      let guard =
        Expr.BinOp
          (BinOp (i, Equal, Expr.num 0.), Or, BinOp (i, Equal, Expr.num n))
      in
      exercise ~wrap:(under Type.NumberType "#i" guard) s (byte string i) valid)
    [ (1., true); (2., false) ]

let symbolic_units () =
  let u = Expr.LVar "#u" in
  List.iter
    (fun (n, valid) ->
      let minimum =
        Expr.BinOp (Expr.int n, ILessThanEqual, UnOp (Utf16Len, u))
      in
      let s =
        state
          [ ("#u", Type.Utf16Type); ("#x", IntType) ]
          (minimum :: range x 0 3)
      in
      Solver.with_entailment_observer integer_only (fun () ->
          exercise s (BinOp (u, Utf16CodeUnit, cast x)) valid))
    [ (3, true); (2, false) ]

let restrictions () =
  let offset = Expr.PVar "offset" in
  let op = byte str offset in
  let context =
    Assertion_domains.observe ~require:(fun _ _ -> ()) ~proves:(fun _ -> false)
  in
  List.iter
    (fun mode ->
      match
        Domain.check ~mode ~closed_entry:false ~role:Value ~context
          ~evaluate:Fun.id op
      with
      | () -> Alcotest.fail "accepted a symbolic offset outside partial proofs"
      | exception Domain.Unsupported _ -> ())
    [ Proof.Executable; Total ]

let controlled () =
  let module Index = Engine.Index_domain in
  let sum = Expr.BinOp (Expr.one_i, IPlus, x) in
  let le a b = Expr.BinOp (a, ILessThanEqual, b) in
  let limit = Z.shift_left Z.one 53 in
  let exact n =
    Expr.conjunct [ le (Expr.int_z (Z.neg limit)) n; le n (Expr.int_z limit) ]
  in
  let run units source length host =
    let seen = ref [] in
    let record step = seen := step :: !seen in
    let require goal = record (true, goal) in
    let sufficient goal =
      record (false, goal);
      true
    in
    let request = Index.{ units; source; index = shifted x } in
    let result =
      Index.prove ~facts:(Engine.PFS.init ()) ~reduce:Fun.id ~require
        ~sufficient request
    in
    Alcotest.(check (result unit string)) "bounded index" (Ok ()) result;
    let expected =
      [
        (true, Assertion_domains.typ x IntType);
        (false, exact x);
        (false, exact sum);
        (true, le Expr.zero_i sum);
      ]
      @ host
      @ [ (true, Expr.BinOp (sum, ILessThan, length)) ]
    in
    Alcotest.(check (list (pair bool (testable Expr.pp Expr.equal))))
      "type and precision before integer bounds" expected (List.rev !seen)
  in
  run Bytes string size [ (true, le sum (Expr.int max_int)) ];
  run Utf16 units (UnOp (Utf16Len, units)) []

let premise_order () =
  let smaller = Expr.BinOp (x, ILessThan, Expr.int 3) in
  let s = state [ ("#x", Type.IntType) ] (range x 0 4) in
  let read = byte str (shifted x) in
  let same_read = Expr.BinOp (read, Equal, read) in
  let premise e =
    Live.prepare ~mode:Partial ~role:Premise ~closed_entry:false s e
  in
  let guarded = Expr.BinOp (smaller, Impl, same_read) in
  same "earlier guard supplies the bound" guarded (premise guarded);
  match premise (Expr.BinOp (same_read, And, smaller)) with
  | _ -> Alcotest.fail "later premise justified its own read"
  | exception Domain.Check_failed { request; outcome = Rejected _ } ->
      same "first invalid operation" read request.operation

let tests =
  [
    test "precision at every step" boundary;
    test "controlled integer obligations" controlled;
    test "premise order" premise_order;
    test "N9 and N10 scoped Number" number_binders;
    test "symbolic UTF-16 length" symbolic_units;
    test "total and executable restrictions" restrictions;
    test "N14 store aliases" aliases;
    test "N14 shadowed integer" quantified;
    test "N14 symbolic byte lengths" symbolic_lengths;
    test "N10 symbolic Number" number_indices;
    test "N12 store string" store_string;
    test "byte and code-unit lengths" distinct_units;
    test "G2 shifted byte" (fun () ->
        bounded str StrNth (BinOp (Expr.num 1., FPlus, cast x)) 3);
    test "G2 unshifted byte" (fun () ->
        bounded str StrNth (BinOp (cast x, FPlus, Expr.num 0.)) 4);
    test "G2 UTF-16 read" (fun () -> bounded units Utf16Nth (cast x) 4);
    test "G2 UTF-16 code" (fun () -> bounded units Utf16CodeUnit (cast x) 4);
  ]
