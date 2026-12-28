open Containers

type outs = (Expr.t * Expr.t) list

val outs_pp : outs Fmt.t

(** The [step] type represents a matching plan step, consisting of an assertion
    together with the possible learned outs *)
type step = Asrt.atom * outs [@@deriving yojson]

type label = string * SS.t [@@deriving yojson]
type post = Flag.t * Asrt.t list [@@deriving yojson]

val pp_step : step Fmt.t

type t =
  | Choice of t * t
  | ConsumeStep of step * t
  | LabelStep of label * t
      (** Labels provide additional existentials to be bound manually by the
          user *)
  | Finished of post option
      (** The optional assertion corresponds to some post-condition that may be
          produced after successfuly matching. For example, a matching plan
          corresponding to a set of specifications will contain leaves that are
          respectively anntated with the corresponding post. *)
[@@deriving yojson]

type pred = { pred : Pred.t; def_mp : t; guard_mp : t option }
type 'a with_mp = { mp : t; data : 'a }
type spec = Spec.t with_mp
type lemma = Lemma.t with_mp

type 'annot prog = {
  preds : (string, pred) Hashtbl.t;
  specs : (string, spec) Hashtbl.t;
  lemmas : (string, lemma) Hashtbl.t;
  coverage : (string * int, int) Hashtbl.t;
  current_check : Total_cases.check option;
  proved_lemmas : Containers.SS.t;
  lemma_induction : ProofDependencies.induction option;
  totality : Totality.context option;
  proved_total_procs : SS.t;
  unsupported_totality_nodes : (string * int, string) Hashtbl.t;
  prog : ('annot, int) Prog.t;
}

type preds_tbl_t = (string, pred) Hashtbl.t

type err_ =
  | MPSpec of string * Asrt.t list
  | MPPred of string * Asrt.t list
  | MPLemma of string * Asrt.t list
  | MPAssert of Asrt.t * Asrt.t list
  | MPInvariant of Asrt.t * Asrt.t list
[@@deriving show]

type err = err_ Location.located [@@deriving show]

module KB = Expr.Set

val learn_expr :
  ?top_level:bool -> KB.t -> Gil_syntax.Expr.t -> Gil_syntax.Expr.t -> outs

val ins_outs_expr : KB.t -> Expr.t -> Expr.t -> (KB.t * outs) list
val simplify_asrts : ?sorted:bool -> Asrt.t -> Asrt.t

val s_init_atoms :
  preds:(string, int list) Hashtbl.t ->
  KB.t ->
  Asrt.t ->
  (step list, Asrt.t) result

val of_step_list : ?post:post -> ?label:label -> step list -> t

val init :
  ?use_params:bool ->
  KB.t ->
  KB.t ->
  (string, int list) Hashtbl.t ->
  (Asrt.t * ((string * SS.t) option * (Flag.t * Asrt.t list) option)) list ->
  (t, Asrt.t list) result

(** The original matching plan plus lazy retries for total postconditions.
    Forcing the sequence does not build the next plan until its thunk runs. *)
type post_plans = { initial : t; alternatives : (unit -> t) Seq.t }

val init_post :
  KB.t ->
  (string, int list) Hashtbl.t ->
  (Asrt.t * (label option * post option)) list ->
  (post_plans, Asrt.t list) result

(** Use the same input witnesses when proving a case and calling it.
    Post-only variables stay local to the postcondition in total mode. *)
val summary_label : Spec.st -> label option

val init_prog :
  ?preds_tbl:(string, pred) Hashtbl.t ->
  ?selected_total_procs:SS.t ->
  ?unavailable:(SS.t * SS.t) ->
  ('a, int) Prog.t ->
  'a prog

val init_preds :
  (string, Pred.t) Hashtbl.t -> ((string, pred) Hashtbl.t, err) result

val pp : Format.formatter -> t -> unit
val get_pred_def : preds_tbl_t -> string -> pred
val init_pred_defs : unit -> preds_tbl_t
val pp_pred_defs : Format.formatter -> preds_tbl_t -> unit
val get_procs : 'a prog -> ('a, int) Proc.t list
val get_bispecs : 'a prog -> BiSpec.t list

val pp_asrt :
  ?preds_printer:(Format.formatter -> string * Expr.t list -> unit) ->
  preds:preds_tbl_t ->
  Format.formatter ->
  Asrt.t ->
  unit

val pp_spec :
  ?preds_printer:(Format.formatter -> string * Expr.t list -> unit) ->
  preds:preds_tbl_t ->
  Format.formatter ->
  Spec.t ->
  unit

val pp_normal_spec :
  ?preds_printer:(Format.formatter -> string * Expr.t list -> unit) ->
  preds:preds_tbl_t ->
  Format.formatter ->
  Spec.t ->
  unit

val add_spec : 'a prog -> Spec.t -> unit
val remove_spec : 'a prog -> string -> unit
val get_lemma : 'a prog -> string -> (lemma, unit) result
val update_coverage : 'a prog -> string -> int -> unit
val first_time_running : 'a prog -> string -> int -> bool

(** Preserve authored pure/type preconditions when exporting normalized
    states for summary matching, which can rebind abstract locations. The
    normalization bindings connect source witnesses to the exported heap. *)
val retain_precondition_guards :
  original:Asrt.t -> bindings:(Expr.t * Expr.t) list -> Asrt.t -> Asrt.t
