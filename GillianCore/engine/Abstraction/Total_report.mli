(** Write an exclusive, versioned JSON file. [expected] comes from the original
    inventory before preprocessing. Call the supplied emitter once per final
    case. Exceptions and missing or repeated identities leave no complete
    report. A normal run may return analysis failures or local proof errors. *)
val write :
  path:string ->
  witnesses:Containers.SS.t ->
  expected:Total_cases.identity list ->
  ((Total_cases.slot -> unit) -> unit Gillian_result.t) ->
  unit Gillian_result.t
