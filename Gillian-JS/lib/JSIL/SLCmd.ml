module SSubst = Gillian.Symbolic.Subst
module Expr = Gillian.Gil_syntax.Expr
module SS = Containers.SS

(***************************************************************)
(** Separation Logic Commmands **)

(***************************************************************)

type folding_info = string * (string * Expr.t) list
type unfold_info = (string * string) list

(** {b JSIL Separation Logic commands}. *)
type t =
  | Fold of string * Expr.t list * folding_info option  (** Fold *)
  | Unfold of string * Expr.t list * unfold_info option * bool  (** Unfold *)
  | GUnfold of string  (** Global Unfold *)
  | ApplyLem of string * Expr.t list * string list  (** Apply lemma *)
  | SepAssert of Asrt.t * string list  (** Assert *)
  | LoopVariant of Expr.t  (** Check each iteration without abstraction *)
  | Invariant of Asrt.t * string list * Expr.t option  (** Invariant *)
  | InvariantListLength of Asrt.t * string list * string
      (** Exact List-length loop measure; proof syntax only. *)

let pp_folding_info =
  let pp_ui f (v, le) = Fmt.pf f "(%s := %a)" v Expr.pp le in
  let pp_non_opt f (id, uil) =
    Fmt.pf f " [ %s with %a ]" id (Fmt.list ~sep:(Fmt.any " and ") pp_ui) uil
  in
  Fmt.option pp_non_opt

let pp_unfold_info =
  let pp_ui f (v1, v2) = Fmt.pf f "(%s := %s)" v1 v2 in
  let pp_non_opt f uil =
    Fmt.pf f " [bind: %a]" (Fmt.list ~sep:(Fmt.any " and ") pp_ui) uil
  in
  Fmt.option pp_non_opt

let pp fmt (lcmd : t) : unit =
  let pp_args = Fmt.list ~sep:Fmt.comma Expr.pp in
  let pp_binders f b =
    match b with
    | [] -> ()
    | _ -> Fmt.pf f "[bind: %a]" (Fmt.list ~sep:Fmt.comma Fmt.string) b
  in
  match lcmd with
  | Fold (name, les, fold_info) ->
      Fmt.pf fmt "fold %s(%a)%a" name pp_args les pp_folding_info fold_info
  | Unfold (name, les, unfold_info, b) ->
      let keyword = if b then "unfold*" else "unfold" in
      Fmt.pf fmt "%s %s(%a) %a" keyword name pp_args les pp_unfold_info
        unfold_info
  | GUnfold name -> Fmt.pf fmt "unfold_all %s" name
  | ApplyLem (lem_name, lparams, binders) ->
      Fmt.pf fmt "apply %s(%a) %a" lem_name pp_args lparams pp_binders binders
  | SepAssert (a, binders) ->
      Fmt.pf fmt "sep_assert (%a) %a" Asrt.pp a pp_binders binders
  | LoopVariant e -> Fmt.pf fmt "variant(%a)" Expr.pp e
  | Invariant (a, binders, rank) ->
      Fmt.pf fmt "invariant %a %a%a" (Fmt.parens Asrt.pp) a pp_binders binders
        (Fmt.option (fun fmt e -> Fmt.pf fmt " variant(%a)" Expr.pp e))
        rank
  | InvariantListLength (a, binders, param) ->
      Fmt.pf fmt "invariant %a %a variant(l-len-int %s)" (Fmt.parens Asrt.pp) a
        pp_binders binders param
