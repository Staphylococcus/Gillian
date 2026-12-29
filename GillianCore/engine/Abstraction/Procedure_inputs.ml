(** Check the linked contract before any pass can erase a name or turn a free
    program variable into a logical witness. Also used at verifier entry for
    expanded programs and clients that bypass logic preprocessing. *)
open Containers

let duplicate names =
  let rec find seen = function
    | [] -> None
    | x :: _ when SS.mem x seen -> Some x
    | x :: xs -> find (SS.add x seen) xs
  in
  find SS.empty names

let interface ~macros name proc (spec : Spec.t) =
  let inputs = Spec.input_params spec in
  let mismatch =
    Option.bind proc (fun p ->
        if p.Proc.proc_name <> name then
          Some (Fmt.str "contract name differs from procedure: %s vs %s"
                  spec.spec_name p.proc_name)
        else
          Spec.formal_mismatch spec ~label:"procedure" p.proc_params
          |> Option.map (fun why -> "ordered formals differ at " ^ why))
  in
  if spec.spec_name <> name then
    Some ("contract name differs: " ^ spec.spec_name)
  else if Option.is_some mismatch then mismatch
  else if List.mem Names.return_variable inputs then Some "reserved input ret"
  else
    match duplicate inputs with
    | Some x -> Some ("duplicate input " ^ x)
    | None ->
        (try
           (match proc with
           | Some p ->
               Proc.validate_raw_args ~macros { p with Proc.proc_spec = Some spec }
           | None -> Spec.validate_raw_args spec);
           None
         with Invalid_argument reason -> Some reason)

let undeclared allowed a = SS.min_elt_opt (SS.diff (Asrt.pvars a) allowed)

let check_pre preds inputs pre =
  (* Check actual expressions in their caller. A predicate's declarations
     have their own binders, so a cycle needs only one visit per name. *)
  let seen = Hashtbl.create 8 in
  let rec assertion context allowed a =
    match (undeclared allowed a, SS.min_elt_opt (Asrt.alocs a)) with
    | Some x, _ -> Some (context ^ "undeclared input " ^ x)
    | _, Some x -> Some (context ^ "explicit abstract location " ^ x)
    | _ ->
        List.find_map
          (function
            | Asrt.CorePred (name, _, _) ->
                Option.bind (Asrt.as_user_pred_name name) predicate
            | Wand { lhs = left, _; rhs = right, _ } ->
                List.find_map predicate [ left; right ]
            | _ -> None)
          a
  and predicate name =
    if Hashtbl.mem seen name then None
    else (
      Hashtbl.add seen name ();
      List.find_map
        (fun (p : Pred.t) ->
          let context = "predicate " ^ name ^ ": " in
          let params = List.map fst p.pred_params in
          match duplicate params with
          | Some x -> Some (context ^ "duplicate parameter " ^ x)
          | None ->
              let check = assertion context (SS.of_list params) in
              let facts = List.map (fun e -> Asrt.Pure e) p.pred_facts in
              List.find_map check
                ((facts :: Option.to_list p.pred_guard)
                @ List.map snd p.pred_definitions))
        (Hashtbl.find_all preds name))
  in
  assertion "" inputs pre

(* Use table keys as owners. A malformed header must never redirect a
   diagnostic or borrow another procedure's proof slots. *)
let validate ?cases (prog : ('a, int) Prog.t) =
  (* Selection here concerns existing declarations only. Missing targets
     remain the responsibility of the verifier's inventory. *)
  let selected, _ =
    Preparation_provenance.select_procs_and_lemmas
      ~procs_to_verify:(SS.of_list (Prog.get_noninternal_proc_names prog))
      ~lemmas_to_verify:SS.empty
  in
  let invalid name proc (spec : Spec.t) =
    let header = interface ~macros:prog.macros name proc spec in
    let params = SS.of_list (Spec.input_params spec) in
    let rejected = ref false in
    List.iteri
      (fun index (s : Spec.st) ->
        let pre, loc = s.ss_pre in
        let error =
          match header with
          | Some _ -> header
          | None -> check_pre prog.preds params pre
        in
        Option.iter
          (fun why ->
            rejected := true;
            if SS.mem name selected && (spec.spec_to_verify || Option.is_some cases)
            then
              let loc = match loc with None -> spec.spec_location | _ -> loc in
              Total_cases.reject_input cases name index loc why)
          error)
      spec.spec_sspecs;
    !rejected
  in
  (* Do not let an unchecked contract supply a precondition to a caller.
     Preserve the executable body, and never reinstate a shadowed axiom. *)
  let bodies = ref SS.empty and axioms = ref SS.empty in
  Hashtbl.iter
    (fun name (proc : ('a, int) Proc.t) ->
      if Option.fold ~none:false ~some:(invalid name (Some proc)) proc.proc_spec
      then bodies := SS.add name !bodies)
    prog.procs;
  Hashtbl.iter
    (fun name spec ->
      let proc = Prog.get_proc prog name in
      let shadowed =
        !Config.Verification.total
        && Option.is_some (Option.bind proc (fun p -> p.Proc.proc_spec))
      in
      if not shadowed && invalid name proc spec then axioms := SS.add name !axioms)
    prog.only_specs;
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
