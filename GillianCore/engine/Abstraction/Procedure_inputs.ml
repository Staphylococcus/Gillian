(** Compatibility adapter for preprocessing and direct verification. Keep
    selection, diagnostic delivery and the legacy program view here. *)
open Containers
include Procedure_input_validation

let validate ?cases (prog : ('a, int) Prog.t) =
  (* Selection here concerns existing declarations only. Missing targets
     remain the responsibility of the verifier's inventory. *)
  let selected, _ =
    Preparation_provenance.select_procs_and_lemmas
      ~procs_to_verify:(SS.of_list (Prog.get_noninternal_proc_names prog))
      ~lemmas_to_verify:SS.empty
  in
  let contracts = inspect ~total:!Config.Verification.total prog in
  let bodies = ref SS.empty and axioms = ref SS.empty in
  List.iter
    (fun { owner; origin; spec; cases = checks; _ } ->
      let report =
        SS.mem owner selected && (spec.spec_to_verify || Option.is_some cases)
      in
      let rejected = match origin with Attached -> bodies | Axiomatic -> axioms in
      List.iter
        (fun { index; location; error } ->
          match error with
          | None -> ()
          | Some why ->
              rejected := SS.add owner !rejected;
              if report then Total_cases.reject_input cases owner index location why)
        checks)
    contracts;
  (* Preserve the executable body, and never reinstate a shadowed axiom. *)
  if SS.is_empty !bodies && SS.is_empty !axioms then prog
  else (
    let procs = Hashtbl.copy prog.procs and only_specs = Hashtbl.copy prog.only_specs in
    SS.iter (Hashtbl.remove only_specs) (SS.union !bodies !axioms);
    SS.iter
      (fun name ->
        let proc = Prog.get_proc_exn prog name in
        (* A selected checked body still needs proof. Dropping its header
           would make it eligible for unchecked inlining at a call. *)
        let proc_spec =
          if Total_cases.rejected_inputs cases name then
            Option.map
              (fun (spec : Spec.t) -> { spec with spec_name = name; spec_sspecs = [] })
              proc.proc_spec
          else None
        in
        Hashtbl.replace procs name { proc with proc_spec })
      !bodies;
    { prog with procs; only_specs })
