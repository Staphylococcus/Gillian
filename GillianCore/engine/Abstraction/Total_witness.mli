(** Selected scalar evidence for one original total verification case. *)

type t = private {
  identity : Total_cases.identity;
  diagnostic : Gillian_result.Error.analysis_failure;
  bindings : (string * Literal.t option) list;
}

(** Call after verification finishes. An empty selection or a verdict other than
    [Unproved] gives no witness. Otherwise each requested logical name occurs
    once, with [None] when its scalar value is unavailable. *)
val project : requested:Containers.SS.t -> Total_cases.slot -> t option

(** The bindings object only. Keep it with [identity] and [diagnostic]. *)
val bindings_to_yojson : t -> Yojson.Safe.t
