(* Check operator domains before reduction can erase their results.
   Proof values can contain symbolic identities; executable syntax cannot.
   Short-circuit operands are required only on their evaluated paths. *)
type mode = Proof_context.mode = Executable | Total | Partial
type role = Proof_context.role = Value | Premise | Assertion

exception Unsupported of string

let unsupported message = raise (Unsupported message)

type strategy = Guarded | Resolve of (string -> unit)

(* Outer guards remain outside inner binders, including a binder that
   shadows an outer variable. Skipping even inside an existential requires
   deadness for every valuation. *)
let close scope condition =
  List.fold_left
    (fun goal (outer, bindings) ->
      Expr.BinOp (outer, Impl, ForAll (bindings, goal)))
    condition scope

let walk strategy ~mode ~closed_entry ~role ~require ~proves ~evaluate expr =
  let proof = mode <> Executable in
  let typ e t = Expr.BinOp (UnOp (TypeOf, e), Equal, Lit (Type t)) in
  let nonnegative e = Expr.BinOp (Lit (Int Z.zero), ILessThanEqual, e) in
  let length e = Expr.UnOp (LstLen, e) in
  let bounded e =
    Expr.BinOp (e, ILessThanEqual, Lit (Int (Z.of_int max_int)))
  in
  let dead scope guard = proves (close scope (Expr.UnOp (Not, guard))) in
  (* Preparation already checks the path at each branch. The guarded
     checker needs a reachability query only for unsupported syntax and
     operations that need a concrete value. *)
  let skip scope guard =
    match strategy with Guarded -> dead scope guard | Resolve _ -> false
  in
  let require_under scope guard expr goal =
    require expr (close scope (Expr.BinOp (guard, Impl, goal)))
  in
  (* Strict operators receive their children after left-to-right checking.
     Keep the original operation for diagnostic attribution. *)
  let strict scope guard original (expr : Expr.t) =
    let need = require_under scope guard original in
    let reject message =
      if not (skip scope guard) then unsupported message
    in
    match expr with
    | BinOp (list, LstNth, index) ->
        List.iter need
          [
            typ list ListType;
            typ index IntType;
            nonnegative index;
            Expr.BinOp (index, ILessThan, length list);
          ]
    | BinOp (_, LstRepeat, count) ->
        List.iter need [ typ count IntType; nonnegative count; bounded count ]
    | UnOp ((Car | Cdr), list) ->
        List.iter need
          [
            typ list ListType;
            Expr.BinOp (Lit (Int Z.zero), ILessThan, length list);
          ]
    | LstSub (list, start, count) ->
        List.iter need
          [
            typ list ListType;
            typ start IntType;
            typ count IntType;
            nonnegative start;
            nonnegative count;
            bounded start;
            bounded count;
            Expr.BinOp
              (Expr.BinOp (start, IPlus, count), ILessThanEqual, length list);
          ]
    | BinOp (string, StrNth, index) ->
        List.iter need
          [
            typ string StringType;
            typ index NumberType;
            Expr.UnOp (IsInt, index);
            Expr.BinOp (Lit (Num 0.), FLessThanEqual, index);
          ];
        (* The concrete byte-offset bridge has no binder environment. *)
        let symbolic () =
          unsupported "symbolic byte indexing needs a checked numeric/index bridge."
        in
        if scope <> [] then (
          let names = Expr.lvars index in
          if List.exists (fun (_, bindings) ->
              List.exists (fun (name, _) -> Containers.SS.mem name names) bindings)
              scope then symbolic ());
        let offset =
          match evaluate index with
          | Expr.Lit (Num n) when Float.is_finite n && Float.is_integer n ->
              Expr.Lit (Int (Z.of_float n))
          | _ -> symbolic ()
        in
        List.iter need
          [
            bounded offset;
            Expr.BinOp
              (offset, ILessThan, length (Expr.UnOp (StrToBytes, string)));
          ]
    | BinOp (left, (IDiv | IMod), right) ->
        List.iter need
          [
            typ left IntType;
            typ right IntType;
            Expr.UnOp (Not, Expr.BinOp (right, Equal, Lit (Int Z.zero)));
          ]
    | UnOp (op, e) -> (
        match op with
        | TypeOf -> ()
        | Not | BoolToInt -> need (typ e BooleanType)
        | IUnaryMinus | IntToNum -> need (typ e IntType)
        | StrLen | StrToBytes | ToNumberOp -> need (typ e StringType)
        | Utf16Len | Utf16ToNumber | Utf16Trim -> need (typ e Utf16Type)
        | LstLen | LstRev | LstAllUtf16 -> need (typ e ListType)
        | NumToInt ->
            List.iter need
              [
                typ e NumberType;
                Expr.BinOp (Lit (Num (-.Float.max_float)), FLessThanEqual, e);
                Expr.BinOp (e, FLessThanEqual, Lit (Num Float.max_float));
              ]
        | SetToList ->
            reject "set expressions in executable code."
        | Car | Cdr -> assert false
        | FUnaryMinus
        | BitwiseNot
        | M_abs
        | M_acos
        | M_asin
        | M_atan
        | M_ceil
        | M_cos
        | M_exp
        | M_floor
        | M_log
        | M_round
        | M_sgn
        | M_sin
        | M_sqrt
        | M_tan
        | ToStringOp
        | NumberToUtf16
        | ToIntOp
        | ToUint16Op
        | ToInt32Op
        | ToUint32Op
        | IsInt
        | M_isNaN -> need (typ e NumberType))
    | BinOp (left, op, right) -> (
        let both t = List.iter need [ typ left t; typ right t ] in
        match op with
        | Equal | ValueEqual -> ()
        | IPlus
        | IMinus
        | ITimes
        | ILessThan
        | ILessThanEqual
        | BitwiseAnd
        | BitwiseOr
        | BitwiseXor
        | BitwiseAndL
        | BitwiseOrL
        | BitwiseXorL -> both IntType
        | LeftShift
        | SignedRightShift
        | UnsignedRightShift
        | LeftShiftL
        | SignedRightShiftL
        | UnsignedRightShiftL ->
            both IntType;
            reject
              "integer shift domains are not yet checked."
        | StrCat | StrLess -> both StringType
        | Utf16Cat | Utf16Less -> both Utf16Type
        | Utf16Nth | Utf16CodeUnit ->
            List.iter need
              [
                typ left Utf16Type;
                typ right NumberType;
                Expr.UnOp (IsInt, right);
                Expr.BinOp (Lit (Num 0.), FLessThanEqual, right);
                Expr.BinOp
                  (UnOp (NumToInt, right), ILessThan, UnOp (Utf16Len, left));
              ]
        | FPlus
        | FMinus
        | FTimes
        | FDiv
        | FMod
        | FLessThan
        | FLessThanEqual
        | BitwiseAndF
        | BitwiseOrF
        | BitwiseXorF
        | LeftShiftF
        | SignedRightShiftF
        | UnsignedRightShiftF
        | M_atan2
        | M_pow -> both NumberType
        | KeyInsertIndex -> List.iter need [ typ left ListType; typ right Utf16Type ]
        | LstContains ->
            need (typ left ListType);
            need (Expr.UnOp (Not, typ right SetType))
        | SetMem when proof -> need (typ right SetType)
        | (SetSub | SetDiff) when proof -> both SetType
        | SetMem | SetSub | SetDiff ->
            reject "set expressions in executable code."
        | And | Or | Impl | LstNth | LstRepeat | StrNth | IDiv | IMod ->
            assert false)
    | NOp (Utf16Sub, [ string; start; count ]) when proof ->
        List.iter need
          [ typ string Utf16Type; typ start IntType; typ count IntType;
            nonnegative start; nonnegative count;
            Expr.BinOp (Expr.BinOp (start, IPlus, count), ILessThanEqual,
              Expr.UnOp (Utf16Len, string)) ]
    | NOp (LstInsert, [ xs; i; v ]) ->
        List.iter need [ typ xs ListType; typ i IntType;
          Expr.BinOp (Lit (Int Z.zero), ILessThanEqual, i);
          Expr.BinOp (i, ILessThanEqual, UnOp (LstLen, xs));
          Expr.UnOp (Not, typ v SetType) ]
    | NOp (LstCat, xs) ->
        List.iter (fun x -> need (typ x ListType)) xs
    | NOp (SetUnion, xs) when proof ->
        List.iter (fun x -> need (typ x SetType)) xs
    | ESet _ | EList _ -> ()
    | _ -> assert false
  in
  let rec visit scope guard expr =
    let child = visit scope guard in
    let reject message =
      if not (skip scope guard) then unsupported message;
      expr
    in
    let checked e = strict scope guard expr e; e in
    let binary left op right =
      let l = child left in
      let r = child right in
      checked (if l == left && r == right then expr else Expr.BinOp (l, op, r))
    in
    let elements make xs =
      match strategy with
      | Guarded -> List.iter (fun e -> ignore (child e)) xs; checked expr
      | Resolve _ -> checked (make (List.map child xs))
    in
    match expr with
    | Expr.Lit (Loc loc) when closed_entry && Names.is_lloc_name loc ->
        reject "closed entry cannot name a generated concrete location."
    | Lit (Constant c) when Option.is_none (Literal.static_constant c) ->
        reject "nondeterministic runtime constants need an explicit model."
    | BinOp (left, ((And | Or | Impl) as op), right) ->
        let l = child left in
        require_under scope guard expr (typ l BooleanType);
        let take = if op = Or then Expr.UnOp (Not, l) else l in
        let path = Expr.BinOp (guard, And, take) in
        (* A guarded implication suffices for ordinary domain checks.
           Before evaluating reads, decide reachability on the entire path.
           Never expose a skipped operand to a later parent check. *)
        let r =
          match strategy with
          | Resolve _ when dead scope path -> Expr.bool (op <> And)
          | _ ->
              let r = visit scope path right in
              require_under scope path expr (typ r BooleanType);
              r
        in
        if l == left && r == right then expr else BinOp (l, op, r)
    | BinOp (_, StrNth, _) when skip scope guard -> expr
    | BinOp (left, op, right) -> binary left op right
    | UnOp (op, e) ->
        let value = child e in
        checked (if value == e then expr else UnOp (op, value))
    | LstSub (xs, start, count) ->
        let x = child xs in
        let i = child start in
        let n = child count in
        checked (if x == xs && i == start && n == count then expr else LstSub (x, i, n))
    | NOp (Utf16Sub, args) when not proof || List.length args <> 3 ->
        reject "UTF-16 slicing is a three-argument proof expression only."
    | NOp (LstInsert, args) when List.length args <> 3 ->
        reject "list insertion requires exactly three arguments."
    | NOp (((Utf16Sub | LstInsert | LstCat) as op), args) ->
        elements (fun es -> Expr.NOp (op, es)) args
    | NOp (SetUnion, args) when proof ->
        elements (fun es -> Expr.NOp (SetUnion, es)) args
    | ESet xs when proof -> elements (fun es -> Expr.ESet es) xs
    | EList xs -> elements (fun es -> Expr.EList es) xs
    | PVar name ->
        (match strategy with Guarded -> () | Resolve read -> read name);
        expr
    | Lit _ -> expr
    | (LVar _ | ALoc _) when proof -> expr
    | (ForAll (bindings, body) | Exists (bindings, body)) when mode = Partial ->
        let inner = (guard, bindings) :: scope in
        let body' = visit inner Expr.true_ body in
        require_under inner Expr.true_ body (typ body' BooleanType);
        if body == body' then expr
        else (match expr with
          | ForAll _ -> ForAll (bindings, body')
          | _ -> Exists (bindings, body'))
    | NOp _ | ESet _ | ConstructorApp _ | FuncApp _ | LVar _ | ALoc _
    | ForAll _ | Exists _ | Cases _ ->
        reject "logical-only expressions in executable code."
  in
  let result = visit [] Expr.true_ expr in
  (match role with
  | Value -> ()
  | Premise | Assertion ->
      require_under [] Expr.true_ (Expr.UnOp (Not, expr)) (typ result BooleanType));
  result

let check ~mode ~closed_entry ~role ~require ~proves ~evaluate expr =
  ignore (walk Guarded ~mode ~closed_entry ~role ~require ~proves ~evaluate expr)

let prepare ~mode ~closed_entry ~role ~read ~require ~proves ~evaluate expr =
  walk (Resolve read) ~mode ~closed_entry ~role ~require ~proves ~evaluate expr
