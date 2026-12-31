open Gil_syntax
open Sexplib.Sexp

let xs = Expr.LVar "xs"
let nth i = Expr.BinOp (xs, LstNth, Expr.int i)
let add x = Expr.BinOp (x, FPlus, Expr.num 1.)
let eq x y = Expr.BinOp (x, Equal, y)
let rec nested n x = if n = 0 then x else nested (n - 1) (add x)
let gamma () = Hashtbl.singleton "xs" Type.ListType

let commands formula =
  Smt.with_necessary_usr_datatypes @@ fun () ->
  let cmds, defs =
    Smt.encode_assertions (Expr.Set.singleton formula) (gamma ())
  in
  let prelude = ref [] in
  Smt.emit_definitions ~emit:(fun d -> prelude := d :: !prelude) defs;
  List.rev_append !prelude cmds

let count name pattern expected cmds =
  Alcotest.(check int) name expected (List.length (List.filter pattern cmds))

let guards =
  count "numeric guards" (function
    | List [ Atom "assert"; List [ Atom "isNum"; _ ] ] -> true
    | _ -> false)

let declared name =
  count ("declarations of " ^ name) (function
    | List [ Atom "declare-const"; Atom x; _ ] -> x = name
    | _ -> false)

let nested_reads () =
  List.iter
    (fun depth ->
      let cmds = commands (eq (nested depth (nth 0)) (Expr.num 0.)) in
      declared "xs" 1 cmds;
      guards 1 cmds)
    [ 1; 4; 12 ]

let slices () =
  let offset = Expr.UnOp (NumToInt, add (nth 0)) in
  let slice = Expr.LstSub (xs, offset, Expr.one_i) in
  let cmds = commands (eq (Expr.NOp (LstCat, [ slice; xs ])) xs) in
  guards 1 cmds;
  declared "xs" 1 cmds

let siblings () =
  let pair = Expr.EList [ add (nth 0); add (nth 1) ] in
  let cmds = commands (eq pair xs) in
  guards 2 cmds;
  List.iter
    (fun index ->
      count
        ("guard for index " ^ index)
        (function
          | List
              [
                Atom "assert";
                List
                  [ Atom "isNum"; List [ Atom "seq.nth"; Atom "xs"; Atom n ] ];
              ] -> n = index
          | _ -> false)
        1 cmds)
    [ "0"; "1" ];
  declared "xs" 1 cmds

let unary () =
  let read = add (nth 0) in
  guards 1 (commands (Expr.UnOp (IsInt, read)));
  guards 1
    (commands (eq (Expr.UnOp (TypeOf, read)) (Expr.Lit (Type NumberType))))

let repeat () =
  let repeated = Expr.BinOp (add (nth 0), LstRepeat, Expr.int 2) in
  let cmds = commands (eq (Expr.UnOp (LstLen, repeated)) (Expr.int 2)) in
  guards 1 cmds;
  count "length and element constraints plus guard and goal"
    (function
      | List [ Atom "assert"; _ ] -> true
      | _ -> false)
    4 cmds

let quantifier () =
  let body = eq (Expr.UnOp (NumToInt, add (nth 0))) (Expr.LVar "i") in
  let cmds = commands (Expr.Exists ([ ("i", Some IntType) ], body)) in
  guards 1 cmds;
  declared "i" 0 cmds;
  declared "xs" 1 cmds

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
  let cmds = commands (eq (Expr.FuncApp ("inc", [ xs ])) (Expr.num 1.)) in
  guards 0 cmds;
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
  let sat x =
    let fs =
      Expr.Set.of_list
        [ eq xs (Expr.EList [ x ]); eq (add (nth 0)) (Expr.num 2.) ]
    in
    Smt.is_sat fs (gamma ())
  in
  Alcotest.(check bool) "number" true (sat (Expr.num 1.));
  Alcotest.(check bool) "non-number" false (sat Expr.true_)

let () =
  let test name = Alcotest.test_case name `Quick in
  Alcotest.run "SMT"
    [
      ( "Encoding",
        [
          test "nested arithmetic" nested_reads;
          test "slice and concatenation" slices;
          test "distinct guards in siblings" siblings;
          test "integrality and type queries" unary;
          test "repeat constraints" repeat;
          test "quantified formula" quantifier;
          test "function-local guards" function_body;
          test "numeric guards exclude non-numbers" guard_required;
        ] );
    ]
