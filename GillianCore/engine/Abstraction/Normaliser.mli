module Make (SPState : PState.S) : sig
  (** Normalize [a] with predicate table [pred_defs] and program variables
      [pvars]. During procedure verification an explicit [pvars] bounds
      the store domain. For lemmas it only supplies initial bindings.
      Keep [inputs] from the original case fixed even if unfolding
      removed them from [a]. This returns the
      appropriate predicate state and all learned bindings. [on_infeasible]
      reports positive evidence for the entire input. [on_loss] reports an
      unexplained loss even when another branch survives. *)
  val normalise_assertion :
    ?kind:Total_cases.kind ->
    ?inputs:Utils.Containers.SS.t ->
    ?on_infeasible:(string -> unit) ->
    ?on_loss:(string -> unit) ->
    pred_defs:MP.preds_tbl_t ->
    init_data:SPState.init_data ->
    ?pvars:Utils.Containers.SS.t ->
    Asrt.t ->
    ((SPState.t * SVal.SESubst.t) list, string) result
end
