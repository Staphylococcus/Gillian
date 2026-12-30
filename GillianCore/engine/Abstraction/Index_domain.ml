(* Partial proof indices remain Numbers in the source expression. Only their
   definedness proof may use an exact integer representative. *)
type units = Bytes | Utf16
type t = { units : units; source : Expr.t; index : Expr.t }

let length { units; source; _ } =
  match units with
  | Bytes -> Expr.UnOp (LstLen, UnOp (StrToBytes, source))
  | Utf16 -> Expr.UnOp (Utf16Len, source)

let le a b = Expr.BinOp (a, ILessThanEqual, b)
let lt a b = Expr.BinOp (a, ILessThan, b)
let host_bound i = le i (Expr.int max_int)

let number_checks i =
  [ Expr.UnOp (IsInt, i); Expr.BinOp (Expr.num 0., FLessThanEqual, i) ]

let bounds units i size =
  match units with
  | Bytes -> [ host_bound i; lt i size ]
  | Utf16 -> [ lt i size ]

(* Logical meaning of a request. Partial SMT cannot encode an arbitrary
   symbolic NumToInt, so the proof below discharges its parts separately. *)
let obligation t =
  Expr.conjunct
    (number_checks t.index
    @ bounds t.units (Expr.UnOp (NumToInt, t.index)) (length t))

let limit = Z.shift_left Z.one 53

let exact n =
  Expr.conjunct [ le (Expr.int_z (Z.neg limit)) n; le n (Expr.int_z limit) ]

(* Check children before using their integer representatives to justify the
   next step. A bounded final sum alone cannot rule out earlier rounding. *)
type step = Cast of Expr.t | Arithmetic of Expr.t

let rec integer steps = function
  | Expr.Lit (Num n) when Float.is_finite n && Float.is_integer n ->
      Some (Expr.int_z (Z.of_float n), steps)
  | UnOp (IntToNum, n) -> Some (n, Cast n :: steps)
  | BinOp (a, ((FPlus | FMinus) as op), b) ->
      let open Option in
      bind (integer steps a) (fun (a, steps) ->
          map
            (fun (b, steps) ->
              let sum =
                Expr.BinOp (a, (if op = FPlus then IPlus else IMinus), b)
              in
              (sum, Arithmetic sum :: steps))
            (integer steps b))
  | _ -> None

(* Partial SMT cannot convert a symbolic Number to Int. Look for an
   exactly representable cut between the index and length. Facts only
   suggest a candidate. The context must still prove both inequalities. *)
let length_cut facts size =
  let rec candidate current = function
    | Expr.BinOp (a, And, b) -> candidate (candidate current a) b
    | BinOp (Lit (Int n), ILessThan, e) when Expr.equal e size ->
        Z.max current (Z.succ n)
    | BinOp (Lit (Int n), (ILessThanEqual | Equal), e) when Expr.equal e size ->
        Z.max current n
    | BinOp (e, Equal, Lit (Int n)) when Expr.equal e size -> Z.max current n
    | _ -> current
  in
  Z.min limit (PFS.fold_left candidate Z.zero facts)

let number_bound ~facts ~require ~sufficient index size =
  let below n = Expr.BinOp (index, FLessThan, Expr.num (Z.to_float n)) in
  match size with
  | Expr.Lit (Int n) when Z.leq n limit ->
      require (below n);
      Ok ()
  | _ ->
      let n = length_cut facts size in
      let k = Expr.int_z n in
      if sufficient (below n) && sufficient (le k size) then Ok ()
      else (
        (* Failure to separate the two ranges need not mean a bad read.
           Only a witness with index >= k and size <= k refutes the bound. *)
        require (Expr.BinOp (below n, Or, lt k size));
        Error "cannot establish the symbolic index bound")

let prove ~facts ~reduce ~require ~sufficient t =
  let index = reduce t.index in
  let size = length t in
  let precise = function
    | Cast n ->
        (* Substitution can expose a cast inside a local store value. *)
        require (Expr.BinOp (UnOp (TypeOf, n), Equal, Lit (Type IntType)));
        sufficient (exact n)
    | Arithmetic n -> sufficient (exact n)
  in
  match integer [] index with
  | Some (i, steps) ->
      if List.for_all precise (List.rev steps) then (
        require (le Expr.zero_i i);
        List.iter require (bounds t.units i size);
        Ok ())
      else Error "cannot establish exact binary64 index"
  | None ->
      List.iter require (number_checks index);
      (match t.units with
      | Bytes ->
          (* max_int + 1 is an exact power of two. *)
          require
            (Expr.BinOp
               (index, FLessThan, Expr.num (Float.ldexp 1. (Sys.int_size - 1))))
      | Utf16 -> ());
      number_bound ~facts ~require ~sufficient index (reduce size)
