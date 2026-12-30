(** Assertion proof operations. The caller supplies the current state at each
    premise and remains responsible for consistency and final entailment. *)
module Make (State : SState.S) : sig
  val context : ?on_model:(Smt.model -> unit) -> State.t -> Proof_context.t

  (** Substitute the store and reduce a prepared expression or a checked byte
      offset. Never ask an independent short-circuit question. *)
  val evaluate : State.t -> Expr.t -> Expr.t

  val check :
    ?loc:Location.t ->
    ?on_model:(Smt.model -> unit) ->
    mode:Proof_context.mode ->
    closed_entry:bool ->
    role:Proof_context.role ->
    State.t ->
    Expr.t ->
    unit

  val prepare :
    ?loc:Location.t ->
    ?on_model:(Smt.model -> unit) ->
    mode:Proof_context.mode ->
    closed_entry:bool ->
    role:Proof_context.role ->
    State.t ->
    Expr.t ->
    Expr.t
end

(** Adapt a failed decision for consumers using Gillian diagnostics. Keep
    unresolved proofs distinct from located domain failures. *)
val with_diagnostics : (unit -> 'a) -> 'a
