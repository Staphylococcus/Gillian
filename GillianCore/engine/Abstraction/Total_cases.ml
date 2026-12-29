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

type check = {
  mutable uses_induction : bool;
  mutable outcomes : outcome list;
  mutable result : unit Gillian_result.t option;
}

type slot = {
  identity : identity;
  inputs : SS.t;
  skipped : bool;
  mutable checks : check list;
  mutable preparation_errors : string list;
  mutable input_error : Gillian_result.Error.analysis_failure option;
  mutable pending : int;
  mutable infeasible : string option;
}

type expansion = { slot : slot; mutable generated : check array }

let expansion slot = { slot; generated = [||] }

type target = { original : slot array; mutable expanded : expansion array }
type t = {
  targets : (kind * string, target) Hashtbl.t;
  reserved : SS.t;
  excluded_preds : SS.t ref;
  on_result : (slot -> unit) option;
}

let observe t on_result = { t with on_result = Some on_result }

let exclude_predicates t names =
  t.excluded_preds := SS.union names !(t.excluded_preds)

let planned_predicates cases preds =
  match cases with
  | Some t when not (SS.is_empty !(t.excluded_preds)) ->
      let copy = Hashtbl.copy preds in
      Hashtbl.filter_map_inplace
        (fun name p -> if SS.mem name !(t.excluded_preds) then None else Some p)
        copy;
      copy
  | _ -> preds

let with_input_names cases f =
  match cases with
  | None -> f ()
  | Some t -> LVar.with_reserved t.reserved f

let requested prog =
  let procedures = SS.of_list (Prog.get_noninternal_proc_names prog) in
  let lemmas = SS.of_list (Prog.get_noninternal_lemma_names prog) in
  let module C = Config.Verification in
  let require kind available name =
    if not (SS.mem name available) then
      Totality.unsupported ("unknown requested " ^ kind ^ " " ^ name ^ ".")
  in
  if !C.total && !C.things_to_verify = Specific then (
    List.iter (require "procedure" procedures) !C.procs_to_verify;
    List.iter (require "lemma" lemmas) !C.lemmas_to_verify);
  Preparation_provenance.requested_names ~procs_to_verify:procedures
    ~lemmas_to_verify:lemmas

let select prog = Preparation_provenance.exclude_names (requested prog)

let create prog : t =
  Prog.validate_axioms prog;
  let procedures, lemmas = requested prog in
  let targets = Hashtbl.create 16 in
  let add kind name cases =
    let excluded = SS.mem name !Config.Verification.things_to_exclude in
    let original =
      Array.of_list
        (List.mapi
           (fun index (inputs, skipped) ->
             {
               identity = { kind; name; index };
               inputs;
               skipped = skipped || excluded;
               checks = [];
               preparation_errors = [];
               input_error = None;
               pending = 1;
               infeasible = None;
             })
           cases)
    in
    (* Type elaboration preserves order. With no unfolding the map is identity. *)
    Hashtbl.add targets (kind, name)
      { original; expanded = Array.map expansion original }
  in
  SS.iter
    (fun name ->
      let proc = Prog.get_proc_exn prog name in
      let spec =
        match proc.proc_spec with
        | Some _ as spec -> spec
        | None -> Hashtbl.find_opt prog.only_specs name
      in
      match spec with
      | None -> add Procedure name []
      | Some spec ->
          add Procedure name
            (List.map
               (fun (s : Spec.st) ->
                 ( Asrt.lvars (fst s.ss_pre),
                   not (spec.spec_to_verify && s.ss_to_verify) ))
               spec.spec_sspecs))
    procedures;
  SS.iter
    (fun name ->
      let lemma = Prog.get_lemma_exn prog name in
      let params =
        SS.of_list (List.map Names.make_svar_name lemma.lemma_params)
      in
      add Lemma name
        (List.map
           (fun (s : Lemma.spec) ->
             ( SS.union params (Asrt.lvars (fst s.lemma_hyp)),
               Option.is_none lemma.lemma_proof ))
           lemma.lemma_specs))
    lemmas;
  { targets; reserved = Prog.internal_lvars prog; excluded_preds = ref SS.empty;
    on_result = None }

let slots (t : t) =
  Hashtbl.fold
    (fun _ target acc -> Array.to_list target.original @ acc)
    t.targets []
  |> List.sort (fun a b -> Stdlib.compare a.identity b.identity)

let check_reason check =
  match (check.result, check.outcomes) with
  | None, _ -> Some "Check did not finish"
  | Some (Error error), _ -> Some (Gillian_result.Error.show_brief error)
  | Some (Ok ()), [] -> Some "Check produced no outcomes"
  | Some (Ok ()), outcomes ->
      List.find_map
        (function
          | Vanished ->
              Some "Final state lost during simplification or matching"
          | Incomplete error -> Some (Gillian_result.Error.show_brief error)
          | Passed | Failed _ -> None)
        outcomes

(* Select one whole failure, preferring one with its own model. No other
   outcome, including an unresolved query, can replace its diagnostic. *)
let failure checks =
  List.fold_left
    (fun best check ->
      List.fold_left
        (fun best outcome ->
          match (best, outcome) with
          | Some { model = Some _; _ }, _ -> best
          | _, Failed f -> Some f
          | _ -> best)
        best check.outcomes)
    None checks

let verdict slot =
  match (slot.input_error, slot.checks, slot.preparation_errors, slot.infeasible) with
  | _ when slot.skipped -> Unknown "Skipped verification"
  | Some diagnostic, _, _, _ -> Unproved { diagnostic; model = None }
  | None, [], [], Some why when slot.pending = 0 -> Vacuously_proved why
  | _ -> (
      match (failure slot.checks, slot.preparation_errors) with
      | Some f, _ -> Unproved f
      | _, why :: _ -> Unknown why
      | _ when slot.pending <> 0 ->
          Unknown "Precondition preparation did not finish"
      | _ when slot.checks = [] ->
          Unknown "No generated checks or evidence of infeasibility"
      | _ -> (
          match List.find_map check_reason slot.checks with
          | Some why -> Unknown why
          | None -> Proved))

(* Only feasible cases supply a callable plan. Preserve the legacy CLI's
   rejection of an entirely empty proof, independently of case verdicts. *)
let coverage (t : t) kind name =
  let original = (Hashtbl.find t.targets (kind, name)).original in
  (* Apply the same error precedence within a group as between groups.
     Prepend each diagnostic to keep source order without copying the tail. *)
  let check slot (feasible, result) =
    match verdict slot with
    | Proved -> (true, result)
    | Vacuously_proved _ -> (feasible, result)
    | Unknown why ->
        let error = Gillian_result.operation_error (name ^ ": " ^ why) in
        (feasible, Gillian_result.merge error result)
    | Unproved f ->
        let error = Error (Gillian_result.Error.AnalysisFailures [ f.diagnostic ]) in
        (feasible, Gillian_result.merge error result)
  in
  match Array.fold_right check original (false, Ok ()) with
  | false, Ok () ->
      Gillian_result.operation_error
        (name
       ^ " precondition could not be normalized; proof coverage is \
          incomplete. No feasible cases.")
  | _, result -> result

let use_induction check =
  Option.iter (fun check -> check.uses_induction <- true) check

(* A recursive call uses the group's summary as its induction hypothesis.
   Until the whole group succeeds only direct proofs stand on their own. *)
let finish_group (t : t) kind name result =
  let original = (Hashtbl.find t.targets (kind, name)).original in
  let result =
    match result with
    | Ok () -> coverage t kind name
    | Error (Gillian_result.Error.AnalysisFailures _) ->
        (* Execution already reported the failing tests. Rejected inputs
           produced no test, so add their diagnostics once per original case. *)
        Array.fold_right
          (fun slot result ->
            match slot.input_error with
            | Some diagnostic when not slot.skipped ->
                Gillian_result.merge
                  (Error (Gillian_result.Error.AnalysisFailures [ diagnostic ]))
                  result
            | _ -> result)
          original result
    | Error _ -> result
  in
  (if Result.is_error result then
     let reason =
       Gillian_result.Error.OperationError
         (name ^ " induction hypothesis lacks a complete proof")
     in
     Array.iter
       (fun slot ->
         List.iter
           (fun check ->
             if check.uses_induction && check.result = Some (Ok ()) then
               check.outcomes <- Incomplete reason :: check.outcomes)
           slot.checks)
       original);
  (* A failed induction hypothesis can still change individual verdicts until
     the whole group has finished. *)
  Option.iter
    (fun emit -> Array.iter emit original)
    t.on_result;
  result

(* Assign ownership as the expander emits each group, including zero outputs.
   Never match on assertion contents or on the order tests later execute. *)
let expand (cases : t option) kind name f inputs =
  match
    Option.bind cases (fun t -> Hashtbl.find_opt t.targets (kind, name))
  with
  | None -> List.concat (List.mapi f inputs)
  | Some target ->
      if Array.length target.original <> List.length inputs then
        invalid_arg "Original verification case count changed before expansion";
      let owners = ref [] in
      let groups =
        List.mapi
          (fun i input ->
            let group = f i input in
            target.original.(i).pending <- List.length group;
            List.iter
              (fun _ -> owners := expansion target.original.(i) :: !owners)
              group;
            group)
          inputs
      in
      target.expanded <- Array.of_list (List.rev !owners);
      List.concat groups

let lookup (t : t) kind name index =
  (Hashtbl.find t.targets (kind, name)).expanded.(index)

let inputs t kind name index = (lookup t kind name index).slot.inputs

let preparation_error cases kind name index reason =
  Option.iter
    (fun t ->
      let slot = (lookup t kind name index).slot in
      slot.preparation_errors <- reason :: slot.preparation_errors)
    cases

(* Register before constructing tests. Early exits leave pending checks,
   distinct from zero outputs and from tests which returned an error. *)
let prepare cases kind name index count =
  Option.iter
    (fun t ->
      let parent = lookup t kind name index in
      if Array.length parent.generated <> 0 then
        invalid_arg "Repeated case preparation";
      if count > 0 then parent.slot.pending <- parent.slot.pending - 1;
      parent.generated <-
        Array.init count (fun _ ->
            let check =
              { uses_induction = false; outcomes = []; result = None }
            in
            parent.slot.checks <- check :: parent.slot.checks;
            check))
    cases

(* Resolve just this expansion. Its siblings may still be feasible. *)
let infeasible cases kind name index reason =
  let slot = (lookup cases kind name index).slot in
  slot.pending <- slot.pending - 1;
  slot.infeasible <- Some reason

let find cases kind name (index, part) =
  Option.map (fun t -> (lookup t kind name index).generated.(part)) cases

let record check (outcome : outcome) =
  Option.iter (fun check -> check.outcomes <- outcome :: check.outcomes) check

(* Before registration only the original slot exists. During construction,
   also mark the affected check incomplete without claiming a failed proof. *)
let preparation_exception ?part cases kind name index error =
  Option.iter
    (fun t ->
      let parent = lookup t kind name index in
      let reason = Gillian_result.Error.show_brief error in
      parent.slot.preparation_errors <- reason :: parent.slot.preparation_errors;
      (* Unchecked cases normalize without generating executable tests. *)
      match part with
      | Some part when Array.length parent.generated > 0 ->
          let check = parent.generated.(part) in
          check.outcomes <- [ Incomplete error ];
          check.result <- Some (Error error)
      | _ -> ())
    cases

(* Catch only a local proof error, before invoking the next continuation.
   Internal errors and untracked execution still interrupt the run. *)
let protect check ~on_error f =
  let incomplete error =
    record check (Incomplete error);
    on_error error
  in
  match f () with
  | result -> result
  | exception Smt.SMT_unknown when Option.is_some check ->
      incomplete
        (Gillian_result.Error.OperationError "Required solver query unresolved")
  | exception Gillian_result.Exc.Gillian_error (OperationError _ as error)
    when Option.is_some check -> incomplete error
  | exception
      Gillian_result.Exc.Gillian_error (AnalysisFailures errors as error)
    when Option.is_some check ->
      List.iter
        (fun diagnostic -> record check (Failed { diagnostic; model = None }))
        errors;
      on_error error

let analyse check f = protect check ~on_error:(fun e -> Error e) f
let branch check f = protect check ~on_error:(fun _ -> []) f

(* Before postcondition analysis the only recorded outcomes are errors
   from stopped branches. Preserve those in the native result too. *)
let execution_result = function
  | None -> Ok ()
  | Some check ->
      List.fold_left
        (fun acc -> function
          | Incomplete error -> Gillian_result.merge (Error error) acc
          | Failed f ->
              Gillian_result.merge
                (Error (Gillian_result.Error.AnalysisFailures [ f.diagnostic ]))
                acc
          | Passed | Vanished -> acc)
        (Ok ()) check.outcomes

let run check f =
  Option.iter
    (fun check ->
      if Option.is_some check.result then
        invalid_arg "Repeated verification check")
    check;
  let finish ~raised result =
    Option.iter
      (fun check ->
        (match result with
        | Error (Gillian_result.Error.AnalysisFailures errors) ->
            (* Normal returns include failures already recorded by post analysis.
               A raised diagnostic belongs to the interrupted state, even if an
               earlier state already produced an outcome. *)
            if raised || check.outcomes = [] then
              check.outcomes <-
                List.map
                  (fun diagnostic -> Failed { diagnostic; model = None })
                  errors
                @ check.outcomes
        | Error error ->
            if
              raised
              || not
                   (List.exists
                      (function
                        | Incomplete e -> e = error
                        | _ -> false)
                      check.outcomes)
            then check.outcomes <- Incomplete error :: check.outcomes
        | Ok () -> ());
        check.result <- Some result)
      check;
    result
  in
  match f () with
  | result -> finish ~raised:false result
  | exception Smt.SMT_unknown when Option.is_some check ->
      finish ~raised:true
        (Gillian_result.operation_error "Required solver query unresolved")
  | exception (Gillian_result.Exc.Gillian_error error as exn) ->
      let bt = Printexc.get_raw_backtrace () in
      ignore (finish ~raised:true (Error error));
      Printexc.raise_with_backtrace exn bt

(* Input errors belong to the original case even when no test can be built.
   The group still finishes normally and publishes its rows exactly once. *)
let procedure_target cases name =
  Option.bind cases (fun t -> Hashtbl.find_opt t.targets (Procedure, name))

let reject_input cases name index loc why =
  let diagnostic i =
    Gillian_result.Error.make_analysis_failure ~is_preprocessing:true
      ~in_target:name ?loc (Fmt.str "%s case %d PRE: %s" name i why)
  in
  match procedure_target cases name with
  | None ->
      raise (Gillian_result.Exc.Gillian_error (AnalysisFailures [ diagnostic index ]))
  | Some target ->
      let slot = target.expanded.(index).slot in
      if Option.is_none slot.input_error then (
        slot.input_error <- Some (diagnostic slot.identity.index);
        (* A group with a trusted sibling cannot be verified in total mode.
           Keep the original skipped row and explain the missing support. *)
        if Array.exists (fun s -> s.skipped) target.original then
          Array.iter
            (fun s ->
              if not s.skipped && s.preparation_errors = [] then
                s.preparation_errors <- [ "Procedure has unchecked cases" ])
            target.original)

let rejected_input cases name index =
  match procedure_target cases name with
  | None -> false
  | Some t -> Option.is_some t.expanded.(index).slot.input_error

let invalid_summary cases name =
  match procedure_target cases name with
  | None -> false
  | Some t -> Array.exists (fun s -> Option.is_some s.input_error) t.original

let blocked_inputs cases name =
  match procedure_target cases name with
  | None -> false
  | Some t ->
      Array.exists (fun s -> Option.is_some s.input_error) t.original
      && (Array.for_all (fun s -> Option.is_some s.input_error) t.original
          || Array.exists (fun s -> s.skipped) t.original)
