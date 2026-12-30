(** Static procedure and predicate decisions for a linked program, before
    unfolding. The plan carries no proof results or reporting state. *)
open Containers
module Source = Procedure_input_validation

type mode = Partial | Total | Closed_entry
type selection = Unselected | Excluded | Selected
type trust = Checked | Trusted | Skipped

type case = { input : Source.case; trust : trust }

type contract = {
  origin : Source.origin;
  inputs : string list;
  raw_args : bool;
  incomplete : bool;
  cases : case list;
}

type reason =
  | No_contract
  | Empty_contract
  | Invalid_inputs
  | Raw_args_unavailable
  | Closed_entry_mode
  | No_body
  | Incomplete
  | Unchecked_cases
  | Not_selected

(** A candidate still requires all applicable proof and call-site checks. *)
type summary = Candidate | Ineligible of reason

type procedure = {
  has_body : bool;
  selection : selection;
  contracts : contract list;
  shadowed_axiom : bool;
  summary : summary;
}

type predicates = {
  live_roots : SS.t;
  rejected_pre_roots : SS.t;
  live : SS.t;
  rejected : SS.t;
}
(** Roots are direct references before unfolding. [rejected] follows every
    rejected PRE transitively. [live] follows live roots and all declarations
    outside that graph. A shared dependency belongs to both sets. *)

type t = private {
  procedures : procedure StringMap.t;
  predicates : predicates;
}

(** Supply the linked source after declaration and metadata checks. Pass
    [entry_points] containing the configured entry and closed initializers,
    and requested procedure names before exclusions. An absent key means unknown,
    even if requested. A bodyless axiom always has a key. *)
val create :
  mode:mode ->
  entry_points:SS.t ->
  requested:SS.t ->
  ?excluded:SS.t ->
  ('a, int) Prog.t ->
  t

(** Source cases to attempt independently of group reuse. Only a selected
    procedure with a nonempty command array has body obligations. Case numbers
    are local to the originating declaration. *)
val obligations : procedure -> (Source.origin * int) list
