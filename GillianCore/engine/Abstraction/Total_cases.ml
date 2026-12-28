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

type check = {
  mutable outcomes : outcome list;
  mutable result : unit Gillian_result.t option;
}

type slot = {
  identity : identity;
  skipped : bool;
  mutable checks : check list;
  mutable preparation_errors : string list;
}

type expansion = { slot : slot; mutable generated : check array }

let expansion slot = { slot; generated = [||] }

type target = { original : slot array; mutable expanded : expansion array }
type t = (kind * string, target) Hashtbl.t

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
  let procedures, lemmas = requested prog in
  let targets = Hashtbl.create 16 in
  let add kind name skipped =
    let excluded = SS.mem name !Config.Verification.things_to_exclude in
    let original =
      Array.of_list
        (List.mapi
           (fun index skipped ->
             {
               identity = { kind; name; index };
               skipped = skipped || excluded;
               checks = [];
               preparation_errors = [];
             })
           skipped)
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
                 not (spec.spec_to_verify && s.ss_to_verify))
               spec.spec_sspecs))
    procedures;
  SS.iter
    (fun name ->
      let lemma = Prog.get_lemma_exn prog name in
      add Lemma name
        (List.map (fun _ -> Option.is_none lemma.lemma_proof) lemma.lemma_specs))
    lemmas;
  targets

let slots (t : t) =
  Hashtbl.fold (fun _ target acc -> Array.to_list target.original @ acc) t []
  |> List.sort (fun a b -> Stdlib.compare a.identity b.identity)

(* Assign ownership as the expander emits each group, including zero outputs.
   Never match on assertion contents or on the order tests later execute. *)
let expand (cases : t option) kind name f inputs =
  match Option.bind cases (fun t -> Hashtbl.find_opt t (kind, name)) with
  | None -> List.concat (List.mapi f inputs)
  | Some target ->
      if Array.length target.original <> List.length inputs then
        invalid_arg "Original verification case count changed before expansion";
      let owners = ref [] in
      let groups =
        List.mapi
          (fun i input ->
            let group = f i input in
            List.iter
              (fun _ -> owners := expansion target.original.(i) :: !owners)
              group;
            group)
          inputs
      in
      target.expanded <- Array.of_list (List.rev !owners);
      List.concat groups

let lookup (t : t) kind name index =
  (Hashtbl.find t (kind, name)).expanded.(index)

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
      parent.generated <-
        Array.init count (fun _ ->
            let check = { outcomes = []; result = None } in
            parent.slot.checks <- check :: parent.slot.checks;
            check))
    cases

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
        | Error error -> check.outcomes <- Incomplete error :: check.outcomes
        | Ok () -> ());
        check.result <- Some result)
      check;
    result
  in
  match f () with
  | result -> finish ~raised:false result
  | exception (Gillian_result.Exc.Gillian_error error as exn) ->
      let bt = Printexc.get_raw_backtrace () in
      ignore (finish ~raised:true (Error error));
      Printexc.raise_with_backtrace exn bt
