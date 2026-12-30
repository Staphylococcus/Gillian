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

type t = {
  procedures : procedure StringMap.t;
  predicates : predicates;
}

let obligations procedure =
  if not procedure.has_body || procedure.selection <> Selected then []
  else
    List.concat_map
      (fun c ->
        List.filter_map
          (fun { input; trust } ->
            if trust = Checked && Option.is_none input.error then
              Some (c.origin, input.index)
            else None)
          c.cases)
      procedure.contracts

(* Visit the source before predicate expansion or type elaboration. A
   predicate name in a logic command need not occur in an assertion. *)
let references () =
  object
    inherit [_] Visitors.reduce
    inherit Visitors.Utils.ss_monoid
    method! visit_CorePred _ name _ _ =
      Option.fold ~none:SS.empty ~some:SS.singleton (Asrt.as_user_pred_name name)
    method! visit_Wand _ (l, _) (r, _) = SS.of_list [ l; r ]
    method! visit_Package _ (l, _) (r, _) = SS.of_list [ l; r ]
    method! visit_Fold _ name _ _ = SS.singleton name
    method! visit_Unfold _ name _ _ _ = SS.singleton name
    method! visit_GUnfold _ name = SS.singleton name
  end

let predicate_dependencies (prog : ('a, int) Prog.t) contracts =
  let references = references () in
  let live = ref SS.empty and rejected = ref SS.empty in
  let keep names = live := SS.union names !live in
  List.iter
    (fun (contract : Source.contract) ->
      List.iter2
        (fun (input : Source.case) (case : Spec.st) ->
          match input.error with
          | None -> keep (references#visit_single_spec () case)
          | Some _ ->
              let pre = references#visit_assertion () (fst case.ss_pre) in
              rejected := SS.union pre !rejected)
        contract.cases contract.spec.spec_sspecs)
    contracts;
  (* Only effective contracts above contribute roots. Every body survives,
     including those of unselected, skipped and rejected procedures. *)
  Hashtbl.iter
    (fun _ (proc : ('a, int) Proc.t) ->
      keep (references#visit_proc () { proc with proc_spec = None }))
    prog.procs;
  let roots visit table = Hashtbl.iter (fun _ x -> keep (visit () x)) table in
  roots references#visit_lemma prog.lemmas;
  roots references#visit_macro prog.macros;
  roots references#visit_bispec prog.bi_specs;
  let closure roots =
    let rec loop seen pending =
      match SS.choose_opt pending with
      | None -> seen
      | Some name ->
          let seen = SS.add name seen in
          let pending = SS.remove name pending in
          let add pending pred =
            SS.union pending (SS.diff (references#visit_pred () pred) seen)
          in
          loop seen (List.fold_left add pending (Hashtbl.find_all prog.preds name))
    in
    loop SS.empty roots
  in
  let live_roots = !live and rejected_pre_roots = !rejected in
  let rejected = closure rejected_pre_roots in
  (* Unrelated declarations still need plans, including their references
     back into the rejected graph. Keep missing names visible to consumers. *)
  let declared = SS.of_seq (Hashtbl.to_seq_keys prog.preds) in
  let live = closure (SS.union live_roots (SS.diff declared rejected)) in
  { live_roots; rejected_pre_roots; live; rejected }

let contract (source : Source.contract) =
  let cases =
    List.map2
      (fun input (s : Spec.st) ->
        let trust =
          if source.origin = Axiomatic || not source.spec.spec_to_verify then Skipped
          else if not s.ss_to_verify then Trusted
          else Checked
        in
        { input; trust })
      source.cases source.spec.spec_sspecs
  in
  { origin = source.origin; inputs = source.inputs;
    raw_args = Option.is_some source.spec.spec_raw_args;
    incomplete = source.spec.spec_incomplete; cases }

let eligibility ~mode ~entry has_body selection contracts =
  let any_case f = List.exists (fun c -> List.exists f c.cases) contracts in
  if contracts = [] then Ineligible No_contract
  else if any_case (fun c -> Option.is_some c.input.error) then Ineligible Invalid_inputs
  else if List.exists (fun c -> c.cases = []) contracts then Ineligible Empty_contract
  else if (mode = Partial || entry) && List.exists (fun c -> c.raw_args) contracts then
    Ineligible Raw_args_unavailable
  else
    match mode with
    | Partial -> Candidate
    | Closed_entry -> Ineligible Closed_entry_mode
    | Total when not has_body -> Ineligible No_body
    | Total when List.exists (fun c -> c.incomplete) contracts -> Ineligible Incomplete
    | Total when any_case (fun c -> c.trust <> Checked) -> Ineligible Unchecked_cases
    | Total when selection <> Selected -> Ineligible Not_selected
    | Total -> Candidate

let create ~mode ~entry_points ~requested ?(excluded = SS.empty) prog =
  let total = mode <> Partial in
  let facts = Source.inspect ~total prog in
  let predicates = predicate_dependencies prog facts in
  let by_owner =
    (* Keep attached cases before any coexisting partial axiom. *)
    List.fold_left
      (fun owners (s : Source.contract) ->
        StringMap.update s.owner
          (fun previous -> Some (contract s :: Option.value ~default:[] previous))
          owners)
      StringMap.empty (List.rev facts)
  in
  let names table = SS.of_seq (Hashtbl.to_seq_keys table) in
  let declarations = SS.union (names prog.procs) (names prog.only_specs) in
  let selectable = SS.of_list (Prog.get_noninternal_proc_names prog) in
  let plan name acc =
    let proc = Prog.get_proc prog name in
    let has_body = Source.has_body proc in
    let selection =
      if not (SS.mem name requested && SS.mem name selectable) then Unselected
      else if SS.mem name excluded then Excluded
      else Selected
    in
    let shadowed_axiom =
      Hashtbl.mem prog.only_specs name && not (Source.uses_axiom ~total proc)
    in
    let contracts = Option.value ~default:[] (StringMap.find_opt name by_owner) in
    let summary =
      eligibility ~mode ~entry:(SS.mem name entry_points) has_body selection contracts
    in
    StringMap.add name { has_body; selection; contracts; shadowed_axiom; summary } acc
  in
  { procedures = SS.fold plan declarations StringMap.empty; predicates }
