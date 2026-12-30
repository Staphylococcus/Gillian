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

(** A rejection or mandatory unknown retains the originating request and
    reason. An exclusion outside any guarded operand leaves no expression
    to return, including for non-Boolean values. *)
exception Check_failed : 'a Proof_context.decision -> exn
exception Unreachable_path

(** Check domains under the complete path. Partial proofs pass nonliteral
    string offsets to the proof context. Other modes use [evaluate] for
    concrete byte offsets. Both traversals propagate callback exceptions. *)
val check :
  ?loc:Location.t ->
  mode:mode ->
  closed_entry:bool ->
  role:role ->
  context:Proof_context.t ->
  evaluate:(Expr.t -> Expr.t) ->
  Expr.t ->
  unit

(** [prepare] checks the same domains and returns an expression for use in
    the current context only. It checks each left operand before considering
    the right. [is_bound] can certify availability without reading a value.
    Otherwise [read] must check availability or raise. Only a potentially
    unsafe read, concrete evaluation or unsupported operation demands a
    reachability proof after local reasoning. Under quantifiers, obligations
    cover all valuations and keep outer path conditions outside the binder. *)
val prepare :
  ?loc:Location.t ->
  ?is_bound:(string -> bool) ->
  mode:mode ->
  closed_entry:bool ->
  role:role ->
  read:(string -> unit) ->
  context:Proof_context.t ->
  evaluate:(Expr.t -> Expr.t) ->
  Expr.t ->
  Expr.t
