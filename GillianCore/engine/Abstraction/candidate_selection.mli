(** [select] chooses a candidate without consuming it. Each candidate pairs a
    caller-owned identifier with its arguments. [ins] marks required inputs.
    Known outputs guide selection and the caller must check them afterwards.
    [`Immediate] checks known outputs under the current path condition.
    [`After_unfold] preserves partial scores because unfolding may establish new
    output equalities. [on_error] handles ordinary candidate errors only. *)
val select :
  ?outputs:[ `Immediate | `After_unfold ] ->
  args:Expr.t option list ->
  ins:Containers.SI.t ->
  on_error:(exn -> unit) ->
  semantic_eq:(Expr.t -> Expr.t -> bool) ->
  ('a * Expr.t list) list ->
  'a option

(** Single comparison pass for the wand scoring API. *)
val highest_score :
  args:Expr.t option list ->
  ins:Containers.SI.t ->
  equal:(Expr.t -> Expr.t -> bool) ->
  ('a * Expr.t list) list ->
  ('a * int) option
