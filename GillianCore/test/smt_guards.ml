open Gillian.Gil_syntax

let eq a b = Expr.BinOp (a, Equal, b)
let neg e = Expr.UnOp (Not, e)
let bytes e = Expr.UnOp (StrToBytes, e)
let length e = Expr.UnOp (LstLen, e)
let s = Expr.LVar "#s"
let head = Expr.BinOp (bytes s, LstNth, Expr.zero_i)
let is_string e = eq (UnOp (TypeOf, e)) (Lit (Type StringType))
let flag = Expr.LVar "#flag"

let check ?(inspect = fun _ -> ()) label expected facts =
  let gamma = Hashtbl.create 4 in
  Hashtbl.add gamma "#flag" Type.BooleanType;
  List.iter
    (fun name -> Hashtbl.add gamma name Type.StringType)
    [ "#s"; "#suffix"; "#result" ];
  let fs = Expr.Set.of_list facts in
  Smt.clear_query_caches ();
  List.iter
    (fun phase ->
      let model, trace =
        Smt.trace_command_replies (fun () -> Smt.exec_sat fs gamma)
      in
      let replies =
        List.filter_map
          (fun (cmd, reply) ->
            if cmd = Smt.primary_check_command then
              Some (Sexplib.Sexp.to_string_mach reply)
            else None)
          trace
      in
      Alcotest.(check (list string))
        (label ^ phase)
        [ (if expected then "sat" else "unsat") ]
        replies;
      Alcotest.(check bool) "model" expected (Option.is_some model);
      inspect (List.map fst trace))
    [ " cold"; " warm encoding" ];
  Alcotest.(check bool)
    (label ^ " SAT cache miss")
    expected (Smt.is_sat fs gamma);
  let again, commands = Smt.trace_commands (fun () -> Smt.is_sat fs gamma) in
  Alcotest.(check bool) (label ^ " SAT cache hit") expected again;
  Alcotest.(check int) "no native query on hit" 0 (List.length commands)

let one_byte = [ eq s (Expr.string "A"); eq head (Expr.num 65.) ]

let inactive operation () =
  check "one byte" true one_byte;
  check "inactive string operand" true
    (BinOp (is_string head, Impl, operation) :: one_byte);
  check "strict string operand" false (operation :: one_byte)

let string_test x = eq (length (bytes x)) Expr.one_i

let polarity op () =
  let open Expr in
  let skip = BinOp.equal op Or in
  let with_flag value e = eq flag (bool value) :: e :: one_byte in
  let apply rhs = BinOp (flag, op, rhs) in
  let skipped rhs = if BinOp.equal op And then neg (apply rhs) else apply rhs in
  (* The lookup returns a wrapped Number. Using it directly as a Boolean
     introduces a guard during conversion, after encoding the lookup. *)
  List.iter
    (fun rhs ->
      check "skipped" true (with_flag skip (skipped rhs));
      check "skipped inside equality" true
        (with_flag skip (eq (apply rhs) (bool (not (BinOp.equal op And)))));
      check "selected" false (with_flag (not skip) (apply rhs)))
    [ string_test head; head ];
  let text = BinOp (EList [ s ], LstNth, zero_i) in
  check "valid selected value" true
    (with_flag (not skip) (apply (string_test text)));
  check "opposite value" false
    (with_flag (not skip) (neg (apply (string_test text))))

let nested () =
  let open Expr in
  let apply left right = BinOp (flag, Impl, BinOp (left, Or, right)) in
  check "outer skips both" true
    (neg flag :: apply head (string_test head) :: one_byte);
  check "inner skips right" true
    (flag :: apply true_ (string_test head) :: one_byte);
  check "inner requires left" false (flag :: apply head true_ :: one_byte);
  check "inner requires right" false
    (flag :: apply false_ (string_test head) :: one_byte)

let wrapped_variable () =
  let open Expr in
  let x = LVar "#x" in
  let use = BinOp (flag, Impl, string_test x) in
  let pin v = BinOp (x, ValueEqual, v) in
  List.iter
    (fun value ->
      check "inactive wrapped value" true [ neg flag; pin value; use ];
      check "live non-string" false [ flag; pin value; use ])
    [ num 65.; ESet [] ];
  check "live string" true [ flag; pin (string "A"); use ]

let guarded_list () =
  let open Expr in
  let x = LVar "#x" in
  let pin = BinOp (x, ValueEqual, ESet []) in
  let singleton item = eq (length (EList [ item ])) one_i in
  let dead rhs = BinOp (flag, Impl, rhs) in
  check "set witness" true [ pin; neg flag ];
  List.iter
    (fun item ->
      check "inactive list" true [ pin; neg flag; dead (singleton item) ];
      check "live list" false [ pin; flag; dead (singleton item) ])
    [ string_test x; x ];
  check "list of Booleans" true
    [ pin; neg flag; eq (EList [ dead (string_test x) ]) (EList [ true_ ]) ];
  check "list of types" true
    [ pin; eq (EList [ UnOp (TypeOf, x) ]) (EList [ Lit (Type SetType) ]) ]

let shared_list_value () =
  let open Expr in
  let x = LVar "#x" in
  let live = eq (EList [ x ]) (EList [ one_i ]) in
  let membership = BinOp (one_i, SetMem, x) in
  check "live element and skipped set use" true
    [ live; BinOp (flag, Or, membership); flag ];
  check "live element and selected set use" false
    [ live; BinOp (flag, Or, membership); neg flag ]

let case_fields () =
  let open Expr in
  let datatype_name = "GuardWrapper" and constructor_name = "GuardBox" in
  let constructor : Constructor.t =
    { constructor_name; constructor_source_path = None; constructor_loc = None;
      constructor_num_fields = 1; constructor_fields = [ None ];
      constructor_datatype = datatype_name }
  in
  let datatype : Datatype.t =
    { datatype_name; datatype_source_path = None; datatype_loc = None;
      datatype_constructors = [ constructor ] }
  in
  let table = Hashtbl.create 1 in
  Hashtbl.add table datatype_name datatype;
  let field = "#field" in
  let x = LVar field in
  let unwrap ?(name = field) e =
    Cases (ConstructorApp (constructor_name, [ one_i ]),
           [ (constructor_name, [ name ], e) ])
  in
  Prog_env.Datatype_env.using (Prog_env.Datatype_env.make' table) @@ fun () ->
  let projected = unwrap ~name:"param-0" (LVar "param-0") in
  let shadow = Exists ([ (field, None) ], BinOp (x, ValueEqual, ESet [])) in
  let singleton result = BinOp (result, ValueEqual, EList [ one_i ]) in
  let fs =
    Expr.Set.of_list
      [ singleton (EList [ projected ]); singleton (EList [ unwrap x ]);
        singleton (unwrap (EList [ x ])); BinOp (x, ValueEqual, ESet []);
        eq (unwrap shadow) true_ ]
  in
  let gamma = Hashtbl.create 1 in
  Smt.clear_query_caches ();
  Alcotest.(check bool) "field, free set and quantified shadow" true
    (Smt.is_sat fs gamma);
  let result, commands = Smt.trace_commands (fun () -> Smt.is_sat fs gamma) in
  Alcotest.(check bool) "cached case" true result;
  Alcotest.(check int) "cache hit" 0 (List.length commands)

let list_guard_growth () =
  let open Expr in
  let allocated depth =
    let rec add n e =
      if n = 0 then e else add (n - 1) (BinOp (e, IPlus, one_i))
    in
    let sum = add depth (length (EList [ LVar "#x" ])) in
    let fs = Expr.Set.singleton (eq sum (int (depth + 1))) in
    let gamma = Hashtbl.create 1 in
    Smt.clear_query_caches ();
    let before = Gc.allocated_bytes () in
    let model = Smt.exec_sat fs gamma in
    let bytes = Gc.allocated_bytes () -. before in
    Alcotest.(check bool) "nested sum is SAT" true (Option.is_some model);
    bytes
  in
  (* Four strict parents used to multiply the same guard sixteenfold.
     Compare OCaml allocations, independent of solver and machine speed. *)
  let small = allocated 12 in
  let large = allocated 16 in
  if large > 4. *. small then
    Alcotest.failf "guard growth from %.0f to %.0f bytes" small large

let bound_selector () =
  let open Expr in
  let observation = bytes head in
  (* For q = true the string conversion must be checked. A guard that
     escapes the quantifier may instead use a free q or an undeclared name. *)
  List.iter
    (fun name ->
      let body = BinOp (LVar name, Impl, eq observation observation) in
      let all = ForAll ([ (name, Some Type.BooleanType) ], body) in
      check "bound selector" false (all :: one_byte))
    [ "#q"; "q" ]

let no_bindings () =
  let open Expr in
  let dead = BinOp (flag, Impl, string_test head) in
  check "empty quantifiers keep the enclosing scope" true
    (neg flag :: ForAll ([], Exists ([], dead)) :: one_byte)

let native_scope () =
  let open Sexplib.Sexp in
  let inspect expected commands =
    let assertions =
      List.filter_map
        (function
          | List [ Atom "assert"; term ] -> Some term
          | _ -> None)
        commands
    in
    let string_guard = function
      | List [ Atom "isString"; _ ] -> true
      | _ -> false
    in
    Alcotest.(check bool)
      "no unconditional string guard" false
      (List.exists string_guard assertions);
    Alcotest.(check bool)
      "guard follows operator polarity" true
      (List.exists
         (function
           | List [ Atom "=>"; condition; guard ] ->
               condition = expected && string_guard guard
           | _ -> false)
         assertions)
  in
  let selector = Atom "$$flag" in
  List.iter
    (fun (op, skip, result, condition) ->
      (* Equality keeps the connective intact even for a false AND. *)
      let value = Expr.BinOp (flag, op, string_test head) in
      check ~inspect:(inspect condition) (BinOp.str op) true
        (eq flag (Expr.bool skip) :: eq value (Expr.bool result) :: one_byte))
    [
      (BinOp.Or, true, true, List [ Atom "not"; selector ]);
      (And, false, false, selector);
      (Impl, false, true, selector);
    ]

let dependencies () =
  let open Sexplib.Sexp in
  let inspect commands =
    let has pattern = List.exists pattern commands in
    Alcotest.(check bool)
      "declare the right-hand variable" true
      (has (function
        | List [ Atom "declare-const"; Atom "$$suffix"; _ ] -> true
        | _ -> false));
    Alcotest.(check bool)
      "keep the literal parser fact unconditional" true
      (has (function
        | List
            [ Atom "assert"; List [ Atom "="; List [ Atom "str2num"; _ ]; _ ] ]
          -> true
        | _ -> false))
  in
  let rhs = eq (Expr.LVar "#suffix") (Expr.string "42") in
  check ~inspect "inactive dependencies" true
    [ neg flag; BinOp (flag, Impl, rhs) ]

let repeat () =
  let open Expr in
  let empty n = eq (length (BinOp (one_i, LstRepeat, int n))) zero_i in
  let dead e = BinOp (flag, Impl, e) in
  check "inactive negative count" true [ neg flag; dead (empty (-1)) ];
  (* Both visits share a repeat variable. Whichever visit creates it,
     the live occurrence still needs its length equation. *)
  let live = empty 1 in
  List.iter
    (fun (l, r) -> check "shared repeat" false [ neg flag; BinOp (l, And, r) ])
    [ (dead live, live); (live, dead live) ]

let tests =
  [
    Alcotest.test_case "inactive concatenation" `Quick
      (inactive (eq (BinOp (head, StrCat, LVar "#suffix")) (LVar "#result")));
    Alcotest.test_case "inactive byte length" `Quick
      (inactive (eq (length (bytes head)) Expr.one_i));
    Alcotest.test_case "AND" `Quick (polarity And);
    Alcotest.test_case "OR" `Quick (polarity Or);
    Alcotest.test_case "implication" `Quick (polarity Impl);
    Alcotest.test_case "nested" `Quick nested;
    Alcotest.test_case "wrapped variable" `Quick wrapped_variable;
    Alcotest.test_case "native guard scope" `Quick native_scope;
    Alcotest.test_case "declarations and literal facts" `Quick dependencies;
    Alcotest.test_case "repeated auxiliary constraints" `Quick repeat;
    Alcotest.test_case "bound selector cannot escape" `Quick bound_selector;
    Alcotest.test_case "empty binders" `Quick no_bindings;
    Alcotest.test_case "guarded lists keep set witnesses" `Quick guarded_list;
    Alcotest.test_case "shared list and set variable" `Quick shared_list_value;
    Alcotest.test_case "constructor field sorts" `Quick case_fields;
    Alcotest.test_case "list guard allocation growth" `Quick list_guard_growth;
  ]
