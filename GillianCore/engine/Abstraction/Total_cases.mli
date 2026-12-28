(** Run-local accounting for total verification. No verdicts or proof authority:
    even an empty or interrupted case must retain its original identity. *)
open Containers

type kind = Procedure | Lemma
type identity = { kind : kind; name : string; index : int }

type failure = {
  diagnostic : Gillian_result.Error.analysis_failure;
  model : Smt.model option;
}

type outcome =
  | Passed
  | Vanished
  | Failed of failure
  | Incomplete of Gillian_result.Error.t

type check = private {
  mutable outcomes : outcome list;
  mutable result : unit Gillian_result.t option;
}

type slot = private {
  identity : identity;
  skipped : bool;
  mutable checks : check list;
  mutable preparation_errors : string list;
}

type t

(** Allocate before logic preprocessing. Reuse this value for preprocessing and
    verification of the same linked program only. *)
val create : ('a, int) Prog.t -> t

val slots : t -> slot list
val select : ('a, int) Prog.t -> SS.t * SS.t

(** The following functions connect internal preprocessing and test indices to
    their owners. Only [slots] exposes the source-level view. *)
val expand :
  t option -> kind -> string -> (int -> 'a -> 'b list) -> 'a list -> 'b list

val preparation_error : t option -> kind -> string -> int -> string -> unit

val preparation_exception :
  ?part:int ->
  t option ->
  kind ->
  string ->
  int ->
  Gillian_result.Error.t ->
  unit

val prepare : t option -> kind -> string -> int -> int -> unit
val find : t option -> kind -> string -> int * int -> check option
val record : check option -> outcome -> unit

val run :
  check option -> (unit -> unit Gillian_result.t) -> unit Gillian_result.t
