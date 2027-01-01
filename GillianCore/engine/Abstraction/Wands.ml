module Subst = SVal.SESubst
module L = Logging

type wand = { lhs : string * Expr.t list; rhs : string * Expr.t list }
[@@deriving yojson]

type query = {
  lname : string;
  rname : string;
  largs : Expr.t list;
  r_ins : Expr.t list;
  r_outs : Expr.t option list;
}

let query_ins_outs query = (query.largs @ query.r_ins, query.r_outs)

(** The in-parameters of a magic wand of the form [P(_) -* Q(_)] are:
    - all the parameters of P
    - the in parameters of Q *)
let make_query ~pred_defs ~subst wand =
  let { lhs = lname, largs; rhs = rname, rargs } = wand in
  let largs = List.map subst largs in
  let rargs = List.map subst rargs in
  let rpred = MP.get_pred_def pred_defs rname in
  let r_ins = Pred.in_args rpred.pred rargs in
  let r_outs = Pred.out_args rpred.pred rargs in
  match (Option_utils.all largs, Option_utils.all r_ins) with
  | Some largs, Some r_ins -> Some { lname; rname; largs; r_ins; r_outs }
  | _ -> None

let pp_query ft query =
  Fmt.pf ft "%s(%a) -* %s(%a; %a)" query.lname (pp_list Expr.pp) query.largs
    query.rname (pp_list Expr.pp) query.r_ins
    (pp_list @@ Fmt.Dump.option Expr.pp)
    query.r_outs

type t = wand list ref [@@deriving yojson]

let sure_is_nonempty wands =
  match !wands with
  | [] -> false
  | _ -> true

(** Returns the number of wand assertions *)
let length x = List.length !x

let init (wands : wand list) : t = ref wands
let to_list wands = !wands
let copy wands = ref !wands

let is_empty wands =
  match !wands with
  | [] -> true
  | _ -> false

let substitution_in_place subst wands =
  let subst_in_val (v : Expr.t) : Expr.t =
    Subst.subst_in_expr subst ~partial:true v
  in

  let subst_wand { lhs = lname, largs; rhs = rname, rargs } =
    {
      lhs = (lname, List.map subst_in_val largs);
      rhs = (rname, List.map subst_in_val rargs);
    }
  in
  wands := List.map subst_wand !wands

let pp_wand ft t =
  let { lhs = lname, largs; rhs = rname, rargs } = t in
  Fmt.pf ft "%s(%a) -* %s(%a)" lname
    (Fmt.list ~sep:(Fmt.any ", ") Expr.pp)
    largs rname
    (Fmt.list ~sep:(Fmt.any ", ") Expr.pp)
    rargs

let pp ft t = (Fmt.list ~sep:(Fmt.any "@\n") pp_wand) ft !t
let extend wands new_wand = wands := new_wand :: !wands

let get_lvars t =
  let lvars_val_list el =
    List.fold_left (fun acc expr -> SS.union acc (Expr.lvars expr)) SS.empty el
  in
  List.fold_left
    (fun acc { lhs = _, largs; rhs = _, rargs } ->
      acc |> SS.union (lvars_val_list largs) |> SS.union (lvars_val_list rargs))
    SS.empty !t

let get_alocs t =
  let alocs_val_list el =
    List.fold_left (fun acc v -> SS.union acc (Expr.alocs v)) SS.empty el
  in
  List.fold_left
    (fun acc { lhs = _, largs; rhs = _, rargs } ->
      acc |> SS.union (alocs_val_list largs) |> SS.union (alocs_val_list rargs))
    SS.empty !t

let to_assertions (wands : t) =
  let pred_defs = MP.get_pred_defs () in
  let wand_to_asrt { lhs = lname, largs; rhs = rname, rargs } =
    (* The wand's semantic outs are the rhs out-args; its ins are the lhs args
       together with the rhs in-args. *)
    let rpred = MP.get_pred_def pred_defs rname in
    let r_ins = Pred.in_args rpred.pred rargs in
    let r_outs = Pred.out_args rpred.pred rargs in
    Asrt.wand (lname, largs) (rname, r_ins) r_outs
  in
  List.map wand_to_asrt !wands

let wand_ins_outs ~pred_defs { lhs = _, largs; rhs = rname, rargs } =
  let rpred = MP.get_pred_def pred_defs rname in
  let r_ins = Pred.in_args rpred.pred rargs in
  let r_outs = Pred.out_args rpred.pred rargs in
  let ins = largs @ r_ins in
  let outs = r_outs in
  (ins, outs)

let pop_nth n wands =
  let ith, rest = List_utils.get_and_remove_nth n !wands in
  wands := rest;
  ith

module Consume_wand = struct
  (* All lhs arguments and the rhs inputs are required. Only rhs outputs
     are hints. Keep the original index so selection removes the right wand. *)
  let arguments (inputs, outputs) =
    let ins = Containers.SI.of_list (List.init (List.length inputs) Fun.id) in
    (List.map Option.some inputs @ outputs, ins)

  let row (inputs, outputs) (i, cand_ins, cand_outs) =
    (* Check arities before flattening so an output cannot fill an input. *)
    if
      List.compare_lengths inputs cand_ins <> 0
      || List.compare_lengths outputs cand_outs <> 0
    then invalid_arg "Wands: inconsistent argument counts";
    (i, cand_ins @ cand_outs)

  let find_highest_scoring_match
      (candidates : (int * Expr.t list * Expr.t list) list)
      query
      equal =
    let args, ins = arguments query in
    let rows = List.map (row query) candidates in
    Candidate_selection.highest_score ~args ~ins ~equal rows

  let score_candidate (inputs, outputs) query equal =
    find_highest_scoring_match [ (0, inputs, outputs) ] query equal
    |> Option.map snd

  let consume_wand ~pred_defs ~semantic_eq (wands : t) (query : query) =
    L.verbose (fun m -> m "Wands.consume_wand: Looking for %a" pp_query query);
    let target = query_ins_outs query in
    let args, ins = arguments target in
    let candidates =
      List_utils.filter_mapi
        (fun i ({ lhs = lname, _; rhs = rname, _ } as wand) ->
          if [%eq: string * string] (lname, rname) (query.lname, query.rname)
          then
            let inputs, outputs = wand_ins_outs ~pred_defs wand in
            Some (row target (i, inputs, outputs))
          else None)
        !wands
    in
    let selected =
      Candidate_selection.select ~args ~ins ~on_error:raise ~semantic_eq
        candidates
    in
    Option.bind selected (fun i -> pop_nth i wands)
end

let consume_wand :
    pred_defs:MP.preds_tbl_t ->
    semantic_eq:(Expr.t -> Expr.t -> bool) ->
    t ->
    query ->
    wand option =
  Consume_wand.consume_wand
