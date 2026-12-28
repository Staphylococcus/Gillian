module Make (SPState : PState.S) : sig
  (** [normalise_assertion ?pred_defs ?gamma ?pvars a] normalises the assertion
      [a] starting from the typing environment [gamma] considering the predicate
      table [pred_defs] and program variables [pvars]. It returns the
      appropriate predicate state and all learned bindings. [on_infeasible]
      reports positive evidence for the entire input. [on_loss] reports an
      unexplained loss even when another branch survives. *)
  val normalise_assertion :
    ?on_infeasible:(string -> unit) ->
    ?on_loss:(string -> unit) ->
    pred_defs:MP.preds_tbl_t ->
    init_data:SPState.init_data ->
    ?pvars:Utils.Containers.SS.t ->
    Asrt.t ->
    ((SPState.t * SVal.SESubst.t) list, string) result
end
