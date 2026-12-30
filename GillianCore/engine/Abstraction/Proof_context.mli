(** Evidence for guarded operations. Traversal supplies the path and the
    original operation. The proof context owns the facts and proof method. *)

type mode = Executable | Total | Partial
type role = Value | Premise | Assertion
type quantifier = Universal | Existential
type bindings = (string * Type.t option) list
type frame = { outer : Expr.t; quantifier : quantifier; bindings : bindings }
type path = private { guard : Expr.t; scope : frame list }

val root : path

(** [under path condition] adds the condition for taking this branch. Supply the
    negated left operand for the right side of a disjunction. *)
val under : path -> Expr.t -> path

(** Save the outer guard before entering the binder. [scope] stores the
    innermost frame first and retains the source quantifier. *)
val bind : path -> quantifier -> bindings -> path

(** Proof of [exclusion path] rules out the entire path. Close each frame
    universally, even inside an existential, with its outer guard outside the
    binder so that shadowing cannot capture it. *)
val exclusion : path -> Expr.t

type domain
type omission
type _ goal =
  | Domain : Expr.t -> domain goal
  | Index : Index_domain.t -> domain goal
      (** Resolve a partial proof offset after capture-safe store substitution. *)
  | Omit : omission goal

(** On [Unresolved], leave an optional check pending. An unresolved required
    check blocks proof. Neither result permits omission. *)
type necessity = Optional | Required

type 'a request = {
  operation : Expr.t;
  goal : 'a goal;
  path : path;
  mode : mode;
  role : role;
  loc : Location.t option;
  necessity : necessity;
}

(** [Established] proves only the guarded domain goal. Keep subsequent checks
    under the same guard. [Unreachable] requires proof of [exclusion] for this
    path. Success on the guarded implication alone cannot show that. [Rejected]
    reports a definitive failure at [operation]. [Unresolved] carries the reason
    evidence is missing. *)
type _ outcome =
  | Established : domain outcome
  | Unreachable : 'a outcome
  | Rejected : string -> 'a outcome
  | Unresolved : string -> 'a outcome

type t = { answer : 'a. 'a request -> 'a outcome }
type 'a decision = private { request : 'a request; outcome : 'a outcome }

(** Close a guarded domain implication or the path exclusion for [Omit]. *)
val obligation : 'a request -> Expr.t

(** One answer for this request only. Callback exceptions propagate. *)
val ask : t -> 'a request -> 'a decision

(** Only [Unreachable] permits omission on the decision's own path. *)
val can_omit : 'a decision -> bool
