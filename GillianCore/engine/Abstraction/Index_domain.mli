(** Nonliteral offsets in partial proofs. The traversal checks both operands and
    their types before asking for the index domain. *)
type units = Bytes | Utf16

type t = { units : units; source : Expr.t; index : Expr.t }

(** Logical requirement for closing a scoped request. *)
val obligation : t -> Expr.t

(** Use the current path's facts and capture-safe bindings. [require] must stop
    on failure. [sufficient] tests a shortcut without reporting a
    counterexample. An [Error] leaves the required proof unresolved. *)
val prove :
  facts:PFS.t ->
  reduce:(Expr.t -> Expr.t) ->
  require:(Expr.t -> unit) ->
  sufficient:(Expr.t -> bool) ->
  t ->
  (unit, string) result
