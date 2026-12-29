(** Run-local evidence for total verification. Case verdicts are usable only
    after the enclosing verification has finished. *)
open Containers

type kind = Procedure | Lemma
type identity = { kind : kind; name : string; index : int }

type failure = {
  diagnostic : Gillian_result.Error.analysis_failure;
  model : Smt.model option;
}

type verdict =
  | Vacuously_proved of string
  | Unproved of failure
  | Unknown of string
  | Proved

type outcome =
  | Passed
  | Vanished
  | Failed of failure
  | Incomplete of Gillian_result.Error.t

type check = private {
  mutable uses_induction : bool;
  mutable outcomes : outcome list;
  mutable result : unit Gillian_result.t option;
}

type slot = private {
  identity : identity;
  inputs : SS.t;
  skipped : bool;
  mutable checks : check list;
  mutable preparation_errors : string list;
  mutable input_error : Gillian_result.Error.analysis_failure option;
  mutable pending : int;
  mutable infeasible : string option;
}

type t

(** Allocate before logic preprocessing. Reuse this value for preprocessing and
    verification of the same linked program only. *)
val create : ('a, int) Prog.t -> t

val with_input_names : t option -> (unit -> 'a) -> 'a
val slots : t -> slot list

(** Observe original slots after the group resolves its induction hypotheses.
    The returned inventory shares the same slots. *)
val observe : t -> (slot -> unit) -> t

(** Preserve the source dependency decision across unfolding. Rejected cases
    still need the declarations during elaboration, but never a matching plan. *)
val exclude_predicates : t -> SS.t -> unit
val planned_predicates :
  t option -> (string, Pred.t) Hashtbl.t -> (string, Pred.t) Hashtbl.t

(** Resolve an original case across all its expansions. An [Unproved] value
    carries the actual failed check's diagnostic and optional model. *)
val verdict : slot -> verdict

(** Check every original before making a procedure or lemma callable. *)
val finish_group :
  t -> kind -> string -> unit Gillian_result.t -> unit Gillian_result.t

val use_induction : check option -> unit
val select : ('a, int) Prog.t -> SS.t * SS.t

(** The following functions connect internal preprocessing and test indices to
    their owners. Only [slots] exposes the source-level view. *)
val expand :
  t option -> kind -> string -> (int -> 'a -> 'b list) -> 'a list -> 'b list

(** Free variables of the original precondition and implicit lemma inputs. Every
    expansion shares these inputs, regardless of their spelling. *)
val inputs : t -> kind -> string -> int -> SS.t

val preparation_error : t option -> kind -> string -> int -> string -> unit

val preparation_exception :
  ?part:int ->
  t option ->
  kind ->
  string ->
  int ->
  Gillian_result.Error.t ->
  unit

val infeasible : t -> kind -> string -> int -> string -> unit
val prepare : t option -> kind -> string -> int -> int -> unit
val find : t option -> kind -> string -> int * int -> check option
val record : check option -> outcome -> unit

(** Stop one execution path on a local error. Merge [execution_result] with the
    analysis of all surviving paths. *)
val branch : check option -> (unit -> 'a list) -> 'a list

val execution_result : check option -> unit Gillian_result.t

(** Analyse a single final state within [run]. *)
val analyse :
  check option -> (unit -> unit Gillian_result.t) -> unit Gillian_result.t

val run :
  check option -> (unit -> unit Gillian_result.t) -> unit Gillian_result.t

(** Record a PRE error against the original owner of this expansion.
    Without an inventory the verifier raises the same diagnostic directly. *)
val reject_input : t option -> string -> int -> Location.t option -> string -> unit
val rejected_input : t option -> string -> int -> bool
(** One invalid case prevents summary reuse. Independent checked siblings
    still run unless the entire procedure lacks admissible tests. *)
val invalid_summary : t option -> string -> bool
val blocked_inputs : t option -> string -> bool
