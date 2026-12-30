open Gil_syntax
open Sexplib.Sexp

let xs = Expr.LVar "xs"
let ys = Expr.LVar "ys"
let nth ?(list = xs) i = Expr.BinOp (list, LstNth, Expr.int i)
let add x = Expr.BinOp (x, FPlus, Expr.num 1.)
let eq x y = Expr.BinOp (x, Equal, y)
let rec nested n x = if n = 0 then x else nested (n - 1) (add x)

let gamma () =
  let g = Hashtbl.singleton "xs" Type.ListType in
  Hashtbl.add g "ys" ListType;
  g

let commands formula =
  Smt.RepeatCache.clear ();
  Smt.with_necessary_usr_datatypes @@ fun () ->
  let cmds, defs =
    Smt.encode_assertions (Expr.Set.singleton formula) (gamma ())
  in
  let prelude = ref [] in
  Smt.emit_definitions ~emit:(fun d -> prelude := d :: !prelude) defs;
  List.rev_append !prelude cmds

let count name pattern expected cmds =
  Alcotest.(check int) name expected (List.length (List.filter pattern cmds))

let guards expected cmds =
  let actual =
    List.filter_map
      (function
        | List
            [
              Atom "assert";
              (List (Atom ("isNum" | "isSet" | "isSingular") :: _) as guard);
            ] -> Some guard
        | _ -> None)
      cmds
  in
  let sexp = Alcotest.testable pp_hum equal in
  Alcotest.(check (list sexp))
    "guards"
    (List.sort compare expected)
    (List.sort compare actual)

let numeric_read name i =
  List
    [ Atom "isNum"; List [ Atom "seq.nth"; Atom name; Atom (string_of_int i) ] ]

let first = numeric_read "xs" 0

let declared name =
  count ("declarations of " ^ name) (function
    | List [ Atom "declare-const"; Atom x; _ ] -> x = name
    | _ -> false)

let nested_reads () =
  List.iter
    (fun depth ->
      let cmds = commands (eq (nested depth (nth 0)) (Expr.num 0.)) in
      declared "xs" 1 cmds;
      guards [ first ] cmds)
    [ 1; 4; 12 ]

let slices () =
  let offset = Expr.UnOp (NumToInt, add (nth 0)) in
  let slice = Expr.LstSub (xs, offset, Expr.one_i) in
  let cmds = commands (eq (Expr.NOp (LstCat, [ slice; xs ])) xs) in
  guards [ first ] cmds;
  declared "xs" 1 cmds

let binary () =
  let x = add (nth 0) and y = add (nth ~list:ys 1) in
  List.iter
    (fun (l, r) ->
      let cmds = commands (eq l r) in
      guards [ first; numeric_read "ys" 1 ] cmds;
      declared "xs" 1 cmds;
      declared "ys" 1 cmds)
    [ (x, y); (y, x) ]

let siblings () =
  let pair = Expr.EList [ add (nth 0); add (nth 1) ] in
  let cmds = commands (eq (Expr.UnOp (LstLen, pair)) (Expr.int 2)) in
  guards [ first; numeric_read "xs" 1 ] cmds;
  declared "xs" 1 cmds

let repeated_operands () =
  let rec check width term =
    let cmds = commands (eq term (Expr.num 0.)) in
    guards (List.init width (fun _ -> first)) cmds;
    declared "xs" 1 cmds;
    if width < 16 then check (2 * width) (Expr.BinOp (term, FPlus, term))
  in
  check 1 (add (nth 0))

let extended_values () =
  let v = Expr.LVar "v" and set = Expr.LVar "s" in
  let scalar = List [ Atom "isSingular"; Atom "v" ] in
  guards
    [ scalar; List [ Atom "isNum"; List [ Atom "singElem"; Atom "v" ] ] ]
    (commands (eq (add v) (Expr.num 2.)));
  guards
    [ scalar; List [ Atom "isSet"; Atom "s" ] ]
    (commands (Expr.BinOp (v, SetMem, set)))

let sat facts = Smt.is_sat (Expr.Set.of_list facts) (gamma ())
let input value = eq xs (Expr.EList [ value ])

let unary () =
  let read = add (nth 0) in
  let integral = Expr.UnOp (IsInt, read) in
  guards [ first ] (commands integral);
  Alcotest.(check bool) "integer" true (sat [ input (Expr.num 1.); integral ]);
  Alcotest.(check bool)
    "fractional" false
    (sat [ input (Expr.num 0.5); integral ]);
  guards [ first ]
    (commands (eq (Expr.UnOp (TypeOf, read)) (Expr.Lit (Type NumberType))))

let repeat () =
  let repeated = Expr.BinOp (add (nth 0), LstRepeat, Expr.int 2) in
  List.iter
    (fun n ->
      let cmds = commands (eq (Expr.UnOp (LstLen, repeated)) (Expr.int n)) in
      guards [ first ] cmds;
      count "repeat element constraint"
        (function
          | List [ Atom "assert"; List (Atom "forall" :: _) ] -> true
          | _ -> false)
        1 cmds;
      count "repeat length and goal"
        (function
          | List
              [
                Atom "assert"; List [ Atom "="; List [ Atom "seq.len"; _ ]; _ ];
              ] -> true
          | _ -> false)
        2 cmds)
    [ 2; 3 ]

let quantifier () =
  let body = eq (Expr.UnOp (NumToInt, add (nth 0))) (Expr.LVar "i") in
  let formula = Expr.Exists ([ ("i", Some IntType) ], body) in
  let cmds = commands formula in
  Alcotest.(check bool)
    "witness exists" true
    (sat [ input (Expr.num 1.); formula ]);
  guards [ first ] cmds;
  declared "i" 0 cmds;
  declared "xs" 1 cmds

let datatype_case () =
  let open Prog_env.Datatype_env in
  let box =
    Constructor.
      {
        constructor_name = "Box";
        constructor_datatype = "Boxed";
        constructor_fields = [ Some NumberType ];
        constructor_num_fields = 1;
        constructor_source_path = None;
        constructor_loc = None;
      }
  in
  let datatype =
    Datatype.
      {
        datatype_name = "Boxed";
        datatype_constructors = [ box ];
        datatype_source_path = None;
        datatype_loc = None;
      }
  in
  using (make' (Hashtbl.singleton "Boxed" datatype)) @@ fun () ->
  let value = Expr.ConstructorApp ("Box", [ Expr.num 1. ]) in
  let body = Expr.BinOp (add (nth 0), FPlus, Expr.LVar "offset") in
  let result = Expr.Cases (value, [ ("Box", [ "offset" ], body) ]) in
  let goal = eq result (Expr.num 3.) in
  let cmds = commands goal in
  guards [ first ] cmds;
  declared "xs" 1 cmds;
  declared "offset" 0 cmds;
  Alcotest.(check bool) "numeric read" true (sat [ input (Expr.num 1.); goal ]);
  Alcotest.(check bool)
    "non-numeric read" false
    (sat [ input Expr.true_; goal ])

let function_body () =
  let open Prog_env.Function_env in
  let fn =
    Func.
      {
        func_name = "inc";
        func_params = [ ("xs", Some ListType) ];
        func_num_params = 1;
        func_loc = None;
        func_source_path = None;
        func_definition = nested 4 (nth 0);
      }
  in
  using (make' (Hashtbl.singleton "inc" fn)) @@ fun () ->
  let call = Expr.FuncApp ("inc", [ xs ]) in
  let numeric = eq call (Expr.num 5.) in
  let cmds = commands numeric in
  Alcotest.(check bool)
    "numeric result" true
    (sat [ input (Expr.num 1.); numeric ]);
  Alcotest.(check bool)
    "guard failure returns undefined" true
    (sat [ input Expr.true_; eq call (Expr.Lit Undefined) ]);
  guards [] cmds;
  let rec occurrences = function
    | Atom "isNum" -> 1
    | Atom _ -> 0
    | List xs -> List.fold_left (fun n x -> n + occurrences x) 0 xs
  in
  count "function with a single local guard"
    (function
      | List (Atom "define-funs-rec" :: _) as d -> occurrences d = 1
      | _ -> false)
    1 cmds

let guard_required () =
  let valid x = sat [ input x; eq (add (nth 0)) (Expr.num 2.) ] in
  Alcotest.(check bool) "number" true (valid (Expr.num 1.));
  Alcotest.(check bool) "non-number" false (valid Expr.true_)

let () =
  let test name = Alcotest.test_case name `Quick in
  Alcotest.run "SMT"
    [
      ( "Encoding",
        [
          test "nested arithmetic" nested_reads;
          test "slice and concatenation" slices;
          test "binary operands in either order" binary;
          test "distinct guards in siblings" siblings;
          test "one guard per repeated operand" repeated_operands;
          test "extended values and sets" extended_values;
          test "integrality and type queries" unary;
          test "repeat constraints" repeat;
          test "quantified formula" quantifier;
          test "free dependencies in a datatype case" datatype_case;
          test "function-local guards" function_body;
          test "numeric guards exclude non-numbers" guard_required;
        ] );
    ]
