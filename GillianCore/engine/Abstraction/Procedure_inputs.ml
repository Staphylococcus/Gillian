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

let interface name proc (spec : Spec.t) =
  let inputs = Spec.input_params spec in
  if spec.spec_name <> name then
    Some ("contract name differs: " ^ spec.spec_name)
  else if
    Option.fold ~none:false
      ~some:(fun p -> p.Proc.proc_params <> spec.spec_params)
      proc
  then Some "ordered formals differ from the procedure"
  else if List.mem Names.return_variable inputs then Some "reserved input ret"
  else Option.map (fun x -> "duplicate input " ^ x) (duplicate inputs)

let check_pre preds inputs pre =
  let seen = Hashtbl.create 8 in
  let rec assertion context allowed a =
    match
      ( SS.min_elt_opt (SS.diff (Asrt.pvars a) allowed),
        SS.min_elt_opt (Asrt.alocs a) )
    with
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

(* In total mode an attached contract owns all case indices for its name. *)
let iter_effective_axioms (prog : ('a, int) Prog.t) f =
  Hashtbl.iter
    (fun name spec ->
      let proc = Prog.get_proc prog name in
      if
        not
          (!Config.Verification.total
          && Option.is_some (Option.bind proc (fun p -> p.Proc.proc_spec)))
      then f name proc spec)
    prog.only_specs

(* Restrict exclusions to the dependency graph of rejected preconditions.
   Any other reference, including from an executable body, keeps the entire
   referenced subgraph live. Work from source names before unfolding. *)
let isolate_predicates cases rejected (prog : ('a, int) Prog.t) =
  let refs = object
    inherit [_] Visitors.reduce
    inherit Visitors.Utils.ss_monoid
    method! visit_CorePred _ name _ _ =
      Option.fold ~none:SS.empty ~some:SS.singleton (Asrt.as_user_pred_name name)
    method! visit_Wand _ (l, _) (r, _) = SS.of_list [ l; r ]
    method! visit_Package _ (l, _) (r, _) = SS.of_list [ l; r ]
    method! visit_Fold _ name _ _ = SS.singleton name
    method! visit_Unfold _ name _ _ _ = SS.singleton name
    method! visit_GUnfold _ name = SS.singleton name
  end in
  let closure roots =
    let seen = ref SS.empty in
    let rec visit name =
      if not (SS.mem name !seen) then (
        seen := SS.add name !seen;
        List.iter (fun p -> SS.iter visit (refs#visit_pred () p))
          (Hashtbl.find_all prog.preds name))
    in
    SS.iter visit roots;
    !seen
  in
  let candidates = List.fold_left
    (fun acc pre -> SS.union acc (refs#visit_assertion () pre)) SS.empty rejected in
  if SS.is_empty candidates then prog
  else
    let candidates = closure candidates in
    let live = ref SS.empty in
    let keep names = live := SS.union names !live in
    let usable name (spec : Spec.t) =
      let spec_sspecs =
        List.filteri
          (fun i _ -> not (Total_cases.rejected_input cases name i))
          spec.spec_sspecs
      in
      { spec with spec_sspecs }
    in
    Hashtbl.iter (fun name (proc : ('a, int) Proc.t) ->
        let proc_spec = Option.map (usable name) proc.proc_spec in
        keep (refs#visit_proc () { proc with proc_spec }))
      prog.procs;
    iter_effective_axioms prog (fun name _ spec ->
        keep (refs#visit_spec () (usable name spec)));
    let roots visit table = Hashtbl.iter (fun _ x -> keep (visit () x)) table in
    roots refs#visit_lemma prog.lemmas;
    roots refs#visit_macro prog.macros;
    roots refs#visit_bispec prog.bi_specs;
    Hashtbl.iter (fun name pred ->
        if not (SS.mem name candidates) then keep (refs#visit_pred () pred))
      prog.preds;
    let excluded = SS.diff candidates (closure !live) in
    match cases with
    | Some inventory -> Total_cases.exclude_predicates inventory excluded; prog
    | None ->
        (* Without an inventory the invalid contracts have already been
           removed, so no remaining declaration needs these definitions. *)
        let preds = Hashtbl.copy prog.preds in
        Hashtbl.filter_map_inplace
          (fun name p -> if SS.mem name excluded then None else Some p) preds;
        { prog with preds }

let validate ?cases (prog : ('a, int) Prog.t) =
  (* Total verification already checked this before allocating case slots. *)
  if Option.is_none cases then Prog.validate_axioms prog;
  (* Inspect only present procedures here. The verifier reports missing
     requested targets when it builds the proof inventory. *)
  let selected, _ =
    Preparation_provenance.select_procs_and_lemmas
      ~procs_to_verify:(SS.of_list (Prog.get_noninternal_proc_names prog))
      ~lemmas_to_verify:SS.empty
  in
  let bodies = ref SS.empty and axioms = ref SS.empty in
  let rejected = ref [] in
  let check unavailable name proc (spec : Spec.t) =
    let error = interface name proc spec in
    let params = SS.of_list (Spec.input_params spec) in
    List.iteri
      (fun index (s : Spec.st) ->
        let pre, loc = s.ss_pre in
        let problem =
          match error with
          | Some _ -> error
          | None -> check_pre prog.preds params pre
        in
        Option.iter
          (fun why ->
            if not (Total_cases.rejected_input cases name index) then
              rejected := pre :: !rejected;
            if
              SS.mem name selected
              && (Option.is_some cases || spec.spec_to_verify)
            then Total_cases.reject_input cases name index loc why
            else unavailable := SS.add name !unavailable)
          problem)
      spec.spec_sspecs
  in
  Hashtbl.iter
    (fun name (proc : (_, _) Proc.t) ->
      Option.iter (check bodies name (Some proc)) proc.proc_spec)
    prog.procs;
  iter_effective_axioms prog (check axioms);
  (* Never plan an invalid unchecked contract, even as an axiomatic fallback.
     Closed entry and ordinary body execution still need the actual code. *)
  let prog =
    if SS.is_empty !bodies && SS.is_empty !axioms then prog
    else
      let procs = Hashtbl.copy prog.procs
      and only_specs = Hashtbl.copy prog.only_specs in
      (* Where a body exists it still resolves the name. Otherwise retain just
         the declaration so a call can distinguish unavailable from unknown. *)
      Hashtbl.filter_map_inplace
        (fun name (spec : Spec.t) ->
          if SS.mem name !bodies || SS.mem name !axioms then
            if Hashtbl.mem procs name then None
            else Some { spec with spec_sspecs = [] }
          else Some spec)
        only_specs;
      SS.iter
        (fun name ->
          let p = Prog.get_proc_exn prog name in
          Hashtbl.replace procs name { p with Proc.proc_spec = None })
        !bodies;
      { prog with procs; only_specs }
  in
  if !rejected = [] then prog else isolate_predicates cases !rejected prog
