(** Operator domains shared by execution and assertion checking. Callers
    supply the store, proof context and policy for reporting failures. *)

type mode = Proof_context.mode = Executable | Total | Partial
(** Executable syntax excludes symbolic identities. Both proof modes admit
    them. Only partial assertion preparation can enter quantifiers. *)

type role = Proof_context.role = Value | Premise | Assertion
(** Premises and assertions must be Boolean. Only the producer may assume a
    checked premise. A predicate argument remains a value even if the same
    syntax also occurs as a premise. *)

exception Unsupported of string

(** [require operation goal] must discharge [goal] or raise before returning.
    [proves goal] returns true only for an established goal. A false answer
    supplies no evidence. Errors from either callback propagate unchanged.
    [evaluate] supplies the concrete byte offset for string indexing.

    [check] emits guarded obligations. Supported operators need no additional
    solver queries to prove which branch executes. *)
val check :
  mode:mode ->
  closed_entry:bool ->
  role:role ->
  require:(Expr.t -> Expr.t -> unit) ->
  proves:(Expr.t -> bool) ->
  evaluate:(Expr.t -> Expr.t) ->
  Expr.t ->
  unit

(** [prepare] checks the same domains and returns an expression for use in
    the current context only. It checks each left operand before asking
    whether the right operand is unreachable. [read] checks the availability
    of a required program variable or raises. Under quantifiers, obligations
    cover all valuations and keep outer path conditions outside the binder. *)
val prepare :
  mode:mode ->
  closed_entry:bool ->
  role:role ->
  read:(string -> unit) ->
  require:(Expr.t -> Expr.t -> unit) ->
  proves:(Expr.t -> bool) ->
  evaluate:(Expr.t -> Expr.t) ->
  Expr.t ->
  Expr.t
