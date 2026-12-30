(* Check operator domains before reduction can erase their results.
   Proof values can contain symbolic identities; executable syntax cannot.
   Short-circuit operands are required only on their evaluated paths. *)
type mode = Proof_context.mode = Executable | Total | Partial
type role = Proof_context.role = Value | Premise | Assertion

module Proof = Proof_context

exception Unsupported of string
exception Check_failed : 'a Proof.decision -> exn
exception Unreachable_path

let unsupported message = raise (Unsupported message)

type strategy =
  | Guarded
  | Resolve of { is_bound : string -> bool; read : string -> unit }

(* Keep local evidence within one binder scope. The full guard, including
   repeated operands, remains the source of every proof obligation. *)
type branch = {
  path : Proof.path;
  facts : Expr.Set.t;
  guarded : bool;
  mutable queried : bool;
}

let branch path facts guarded = { path; facts; guarded; queried = false }

let rec assume facts = function
  | Expr.Lit (Bool b) -> if b then Some facts else None
  | UnOp (Not, Lit (Bool b)) -> if b then None else Some facts
  | UnOp (Not, UnOp (Not, e)) -> assume facts e
  | e ->
      let opposite = match e with UnOp (Not, x) -> x | _ -> Expr.UnOp (Not, e) in
      if Expr.Set.mem opposite facts then None
      else
        let facts = Expr.Set.add e facts in
        match e with
        | BinOp (l, And, r) ->
            Option.bind (assume facts l) (fun fs -> assume fs r)
        | _ -> Some facts

let walk strategy ~mode ~closed_entry ~role ~loc ~context ~evaluate expr =
  let proof = mode <> Executable in
  let typ e t = Expr.BinOp (UnOp (TypeOf, e), Equal, Lit (Type t)) in
  let nonnegative e = Expr.BinOp (Lit (Int Z.zero), ILessThanEqual, e) in
  let length e = Expr.UnOp (LstLen, e) in
  let bounded e =
    Expr.BinOp (e, ILessThanEqual, Lit (Int (Z.of_int max_int)))
  in
  (* An exclusion unwinds strict parents up to the nearest guarded RHS.
     Use a local exception so a nested callback cannot skip this branch. *)
  let exception Skip in
  let decide : type a. branch -> Expr.t -> Proof.necessity -> a Proof.goal -> unit =
   fun branch operation necessity goal ->
    let decision = Proof.ask context
        { operation; goal; path = branch.path; mode; role; loc; necessity } in
    match decision.outcome with
    | Established -> ()
    | Unreachable -> raise Skip
    | Unresolved _ when necessity = Optional -> ()
    | Unresolved _ | Rejected _ -> raise (Check_failed decision)
  in
  let need branch original goal = decide branch original Required (Domain goal) in
  let before_force branch operation =
    if branch.guarded && not branch.queried then (
      decide branch operation Optional Omit;
      (* Only an inconclusive query returns here. Keep every required
         check, without asking the same exclusion again on this path. *)
      branch.queried <- true)
  in
  let reject branch original message =
    before_force branch original;
    unsupported message
  in
  let extend parent take =
    match assume parent.facts take with
    | None -> raise Skip
    | Some facts ->
        branch (Proof.under parent.path take) facts
          (parent.guarded || not (Expr.Set.is_empty facts))
  in
  let strict current original (expr : Expr.t) =
    let need = need current original in
    let reject = reject current original in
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
    | BinOp (source, (StrNth | Utf16Nth | Utf16CodeUnit as op), offset)
      when mode = Partial && (match offset with Lit _ -> false | _ -> true) ->
        need (typ source (if op = StrNth then StringType else Utf16Type));
        need (typ offset NumberType);
        let units = if op = StrNth then Index_domain.Bytes else Utf16 in
        decide current original Required (Index { units; source; index = offset })
    | BinOp (string, StrNth, index) ->
        let is_string = typ string StringType in
        need is_string;
        need (typ index NumberType);
        (* A guarded type proof does not make an integer literal a Number.
           Ask for exclusion before rejecting an unsupported offset, without
           ever submitting it to the Number-only operations below. *)
        (match index with
        | Lit literal when Literal.type_of literal <> NumberType ->
            reject "byte indexing requires a Number offset."
        | _ -> ());
        need (Expr.UnOp (IsInt, index));
        need (Expr.BinOp (Lit (Num 0.), FLessThanEqual, index));
        (* The concrete byte-offset bridge has no binder environment. *)
        let symbolic () =
          reject "symbolic byte indexing needs a checked numeric/index bridge."
        in
        if current.path.scope <> [] then (
          let names = Expr.lvars index in
          if List.exists (fun (frame : Proof.frame) ->
              List.exists (fun (name, _) -> Containers.SS.mem name names) frame.bindings)
              current.path.scope then symbolic ());
        let value =
          match index with
          | Lit (Constant c) -> (
              match Literal.static_constant c with
              | Some literal -> Expr.Lit literal
              | None -> symbolic ())
          | Lit _ -> index
          | _ -> evaluate index
        in
        let offset =
          match value with
          | Expr.Lit (Num n) when Float.is_finite n && Float.is_integer n ->
              Expr.Lit (Int (Z.of_float n))
          | _ -> symbolic ()
        in
        need (bounded offset);
        let bound =
          Expr.BinOp (offset, ILessThan, length (Expr.UnOp (StrToBytes, string)))
        in
        (* The earlier type check proves path ==> is_string. Keep that
           prerequisite next to the partial conversion so reduction cannot
           force StrToBytes on a non-string under a symbolic guard. *)
        need (match string with
          | Lit (String _) -> bound
          | _ when current.guarded -> Expr.BinOp (is_string, Impl, bound)
          | _ -> bound)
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
  let rec visit current expr =
    let child = visit current in
    let reject = reject current expr in
    let checked e = strict current expr e; e in
    let binary left op right =
      let l = child left in
      let r = child right in
      checked (if l == left && r == right then expr else Expr.BinOp (l, op, r))
    in
    let elements make xs = checked (make (List.map child xs)) in
    match expr with
    | Expr.Lit (Loc loc) when closed_entry && Names.is_lloc_name loc ->
        reject "closed entry cannot name a generated concrete location."
    | Lit (Constant c) when Option.is_none (Literal.static_constant c) ->
        reject "nondeterministic runtime constants need an explicit model."
    | BinOp (left, ((And | Or | Impl) as op), right) ->
        let l = child left in
        need current expr (typ l BooleanType);
        let take = if op = Or then Expr.UnOp (Not, l) else l in
        let r =
          try
            let branch = extend current take in
            let r = visit branch right in
            need branch expr (typ r BooleanType);
            r
          with Skip -> Expr.bool (op <> And)
        in
        if l == left && r == right then expr else BinOp (l, op, r)
    | BinOp (string, StrNth, index) ->
        (* Even a child type goal can force a partial computation before
           the byte conversion. A simple source and static offset can keep
           their obligations guarded without a separate query. *)
        (match string, index with
        | (Lit _ | LVar _ | PVar _ | ALoc _), Lit _ -> ()
        | _ -> before_force current expr);
        binary string StrNth index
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
        (match strategy with
        | Guarded -> ()
        | Resolve { is_bound; read } ->
            if not (is_bound name) then (before_force current expr; read name));
        expr
    | Lit _ -> expr
    | (LVar _ | ALoc _) when proof -> expr
    | (ForAll (bindings, body) | Exists (bindings, body)) when mode = Partial ->
        let kind = match expr with ForAll _ -> Proof.Universal | _ -> Existential in
        let inner = branch (Proof.bind current.path kind bindings)
            Expr.Set.empty current.guarded in
        let body' = visit inner body in
        need inner body (typ body' BooleanType);
        if body == body' then expr
        else (match expr with
          | ForAll _ -> ForAll (bindings, body')
          | _ -> Exists (bindings, body'))
    | NOp _ | ESet _ | ConstructorApp _ | FuncApp _ | LVar _ | ALoc _
    | ForAll _ | Exists _ | Cases _ ->
        reject "logical-only expressions in executable code."
  in
  let root = branch Proof.root Expr.Set.empty false in
  try
    let result = visit root expr in
    (match role with
    | Value -> ()
    | Premise | Assertion -> need root expr (typ result BooleanType));
    result
  with Skip -> raise Unreachable_path

let check ?loc ~mode ~closed_entry ~role ~context ~evaluate expr =
  ignore (walk Guarded ~mode ~closed_entry ~role ~loc ~context ~evaluate expr)

let prepare ?loc ?(is_bound = fun _ -> false) ~mode ~closed_entry ~role ~read
    ~context ~evaluate expr =
  walk (Resolve { is_bound; read }) ~mode ~closed_entry ~role ~loc ~context
    ~evaluate expr
