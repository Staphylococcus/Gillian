open Config
open Location
module L = Logging

(* Opt-in observer only. It never supplies proof facts or changes a result. *)
module InadmissibleOrigin = struct
  let enabled =
    Sys.getenv_opt "GILLIAN_DIAGNOSTIC_INADMISSIBLE_ORIGIN" = Some "1"
  let focus = Option.value ~default:"S05LifecycleFrame"
      (Sys.getenv_opt "GILLIAN_DIAGNOSTIC_INADMISSIBLE_ORIGIN_ROOT")
  type session = {
    mutable names : SS.t; mutable scope : (string * int) option;
    mutable stack : int list; mutable sequence : int; mutable bytes : int;
    mutable failed : bool; mutable notified : bool; mutable pass : int;
    finals : (string, int) Hashtbl.t;
  }
  let session = lazy {
    names = SS.empty; scope = None; stack = []; sequence = 0; bytes = 0;
    failed = false; notified = false; pass = 0; finals = Hashtbl.create 1;
  }
  let active () = enabled && (Lazy.force session).scope <> None
  let selected name = enabled && SS.mem name (Lazy.force session).names
  let label = function
    | None -> `Null
    | Some (name, vars) ->
        `List [`String name; `List (List.map (fun x -> `String x) vars)]
  let asts xs = `List (List.map Asrt.to_yojson xs)
  let parent () = match L.Parent.get () with
    | None -> `Null | Some id -> L.Report_id.to_yojson id
  let unavailable reason =
    if enabled then (
      let s = Lazy.force session in
      s.failed <- true;
      if not s.notified then (
        s.notified <- true;
        try L.normal (fun m ->
          m "INADMISSIBLE_ORIGIN_UNAVAILABLE reason=%s adequate=false" reason)
        with _ -> ()))
  let emit kind fields =
    if not enabled then None else
    let s = Lazy.force session in
    if s.failed then None else
    try
      let logging_parent = parent () in
      if logging_parent = `Null && kind = "rejected-production" then
        (unavailable "missing-runtime-parent"; None)
      else (
        let sequence = s.sequence in
        s.sequence <- sequence + 1;
        let context = match s.scope with
          | None -> `Null
          | Some (name, ordinal) ->
              `List [`String name; `Int ordinal] in
        let payload : Yojson.Safe.t = `Assoc (
          ["format", `String "gillian-inadmissible-origin-v1";
           "event", `String kind; "sequence", `Int sequence; "pass", `Int s.pass;
           "logging_parent", logging_parent;
           "logging_context", `String (if logging_parent = `Null
             then "preprocessing-root" else "active-report");
           "scope", context;
           "lineage_parent", (match s.stack with
             | [] -> `Null | id :: _ -> `Int id);
           "record_complete", `Bool true] @ fields ()) in
        let encoded = Yojson.Safe.to_string payload in
        let cost = String.length encoded + 80 in
        if cost > 524288 || s.bytes + cost > 4193280 then (
          unavailable "byte-budget"; None)
        else (
          let loggable = L.Loggable.make
            (fun fmt (_ : Yojson.Safe.t) ->
              Fmt.pf fmt "INADMISSIBLE_ORIGIN_BEGIN@\n%s@\nINADMISSIBLE_ORIGIN_END"
                encoded)
            (fun x -> Ok x) (fun x -> x) payload in
          match L.Specific.normal loggable L.Logging_constants.Content_type.debug with
          | None -> unavailable "logger-unavailable"; None
          | Some _ -> s.bytes <- s.bytes + cost; Some sequence))
    with _ -> unavailable "serialization-or-logging"; None
  let trace kind fields = if active () then ignore (emit kind fields)
  let save_subst subst =
    if not (active ()) then None else
    try Some (SVal.SSubst.to_list subst)
    with _ -> unavailable "substitution-snapshot"; None
  let subst_json = function
    | None -> `Null
    | Some entries -> `List (List.map (fun (name, value) ->
        `List [`String name; Expr.to_yojson value]) entries)
  let within id f =
    if not enabled then f () else
    let s = Lazy.force session in
    let previous = s.stack in
    (match id with None -> () | Some id -> s.stack <- id :: previous);
    try let result = f () in s.stack <- previous; result
    with e -> s.stack <- previous; raise e
  let with_scope name ordinal f =
    if not (selected name) then f () else
    let s = Lazy.force session in
    let previous = s.scope, s.stack in
    s.scope <- Some (name, ordinal); s.stack <- [];
    let restore () = s.scope <- fst previous; s.stack <- snd previous in
    try let result = f () in restore (); result
    with e -> restore (); raise e
  let with_auto input f =
    if not (active ()) then f () else
    let id = emit "auto-enter" (fun () -> ["input", Asrt.to_yojson input]) in
    within id (fun () ->
      let result = f () in
      ignore (emit "auto-exit" (fun () -> ["outputs", asts result]));
      result)
  let map_atoms f xs =
    if not (active ()) then List.map (f None) xs else
    List.mapi (fun ordinal atom ->
      let result = f (Some ordinal) atom in
      ignore (emit "atom-options" (fun () ->
        ["atom", `Int ordinal; "input", Asrt.atom_to_yojson atom;
         "outputs", asts result]));
      result) xs
  let map_defs f xs =
    if active () then List.mapi (fun i x -> f (Some i) x) xs
    else List.map (f None) xs
  let index = function None -> `Null | Some i -> `Int i
  let filter stage f xs =
    if not (active ()) then List.filter f xs else
    let ordinal = ref 0 in
    List.filter (fun a ->
      let i = !ordinal in incr ordinal;
      let keep = f a in
      ignore (emit "filter" (fun () ->
        ["stage", `String stage; "ordinal", `Int i;
         "input", Asrt.to_yojson a; "keep", `Bool keep]));
      keep) xs
  let product stage acc options =
    if not (active ()) then
      List.concat_map
        (fun a -> List.map (fun b -> b @ a) options) acc
    else
      let id = emit "cartesian-input" (fun () ->
        ["stage", `Int stage; "acc", asts acc; "options", asts options]) in
      within id (fun () ->
        List.concat (List.mapi (fun acc_ordinal a ->
          List.mapi (fun option_ordinal b ->
            let result = b @ a in
            ignore (emit "cartesian-choice" (fun () ->
              ["acc_ordinal", `Int acc_ordinal;
               "option_ordinal", `Int option_ordinal;
               "output_ordinal", `Int (acc_ordinal * List.length options + option_ordinal);
               "output", Asrt.to_yojson result]));
            result) options) acc))
  let pred_fields (pred : Pred.t) =
    ["predicate", `String pred.pred_name;
     "source_path", (match pred.pred_source_path with None -> `Null | Some x -> `String x);
     "source_location", (match pred.pred_loc with None -> `Null | Some x -> Location.to_yojson x);
     "facts", `List (List.map Expr.to_yojson pred.pred_facts);
     "parameters", `List (List.map (fun (x, _) -> `String x) pred.pred_params);
     "definitions", `List (List.mapi (fun ordinal (lab, a) ->
       `Assoc ["ordinal", `Int ordinal; "label", label lab;
               "assertion", Asrt.to_yojson a]) pred.pred_definitions)]
  let record_pred stage pred =
    if selected pred.Pred.pred_name then (
      let id = emit "predicate-stage" (fun () ->
        ("stage", `String stage) :: pred_fields pred) in
      if stage = "pruned" || stage = "installed" then
        Option.iter (fun id -> Hashtbl.replace (Lazy.force session).finals
          pred.pred_name id) id)
  let prepare preds =
    if enabled then
      try
        let s = Lazy.force session in
        s.pass <- s.pass + 1;
        s.names <- SS.empty; s.scope <- None; s.stack <- [];
        Hashtbl.clear s.finals;
        let rec visit name =
          if not (SS.mem name s.names) then (
            s.names <- SS.add name s.names;
            let pred = Hashtbl.find preds name in
            List.iter visit (List.concat_map
              (fun (_, a) -> Asrt.pred_names a) pred.Pred.pred_definitions))
        in
        visit focus;
        SS.iter (fun name -> record_pred "original" (Hashtbl.find preds name)) s.names
      with _ -> unavailable "focus-or-dependency-missing"
  let record_table stage preds =
    if enabled then
      SS.iter (fun name ->
        try record_pred stage (Hashtbl.find preds name)
        with _ -> unavailable "stage-predicate-missing") (Lazy.force session).names
  let final_event name =
    if not enabled then None else
    Hashtbl.find_opt (Lazy.force session).finals name
end


let unfolded_preds : (string, Pred.t) Hashtbl.t = Hashtbl.create small_tbl_size

(*
 *  Auto-Unfolding Non-recursive Predicates in Assertions
 * 	-----------------------------------------------------
 *)
let rec auto_unfold
    ?(unfold_rec_predicates = false)
    ?check_instantiation
    ?loc
    (predicates : (string, Pred.t) Hashtbl.t)
    (rec_tbl : (string, bool) Hashtbl.t)
    (asrt : Asrt.t) : Asrt.t list =
  InadmissibleOrigin.with_auto asrt (fun () ->
  (* Inspect each substituted clause in its caller's scope before a nested
     unfolding or admissibility check can erase an offending name. *)
  let instantiate subst definition =
    let result = SVal.SSubst.substitute_asrt subst ~partial:false definition in
    Option.iter (fun check -> check result) check_instantiation;
    result
  in
  let product_ordinal = if InadmissibleOrigin.active () then Some (ref 0) else None in
  let should_not_unfold name =
    (* We don't unfold:
       - Recursive predicates (except in some very specific cases)
       - predicates marked with no-unfold
       - predicates with a guard *)
    (Hashtbl.find rec_tbl name && not unfold_rec_predicates)
    ||
    let pred = Hashtbl.find predicates name in
    pred.pred_nounfold || Option.is_some pred.pred_guard
  in
  (* The original first arm's guard: a user predicate we must keep folded. *)
  let must_keep_folded cp_name =
    match Asrt.as_user_pred_name cp_name with
    | Some name -> should_not_unfold name
    | None -> false
  in
  (* The original second arm's guard: the assertion is a user predicate. *)
  let is_user_pred cp_name = Option.is_some (Asrt.as_user_pred_name cp_name) in
  (* The user predicate has already been unfolded (it is in [unfolded_preds]). *)
  let is_already_unfolded cp_name =
    match Asrt.as_user_pred_name cp_name with
    | Some name -> Hashtbl.mem unfolded_preds name
    | None -> false
  in
  asrt
  |> InadmissibleOrigin.map_atoms (fun atom_ordinal -> function
       | Asrt.CorePred (cp_name, ins, outs) as asrt
         when (not (must_keep_folded cp_name)) && is_already_unfolded cp_name ->
           let name = Option.get (Asrt.as_user_pred_name cp_name) in
           let args = ins @ outs in
           L.verbose (fun fmt ->
               fmt "Unfolding predicate: %s with nounfold %b" name
                 (Hashtbl.find predicates name).pred_nounfold);
           let pred = Hashtbl.find unfolded_preds name in
           let params, _ = List.split pred.pred_params in
           let combined =
             try List.combine params args
             with Invalid_argument _ ->
               let msg =
                 Fmt.str
                   "Impossible to auto unfold predicate %s. Used with %i args \
                    instead of %i"
                   name (List.length args) (List.length params)
               in
               raise
                 (Gillian_result.Exc.analysis_failure ~is_preprocessing:true
                    ?loc msg)
           in
           let subst = SVal.SSubst.init combined in
           let diagnostic_subst = InadmissibleOrigin.save_subst subst in
           let asrts =
             InadmissibleOrigin.map_defs
               (fun ordinal (lab, def) ->
                 let result = instantiate subst def in
                 InadmissibleOrigin.trace "cached-substitution" (fun () ->
                   ["atom", InadmissibleOrigin.index atom_ordinal;
                    "predicate", `String name;
                    "arguments", `List (List.map Expr.to_yojson args);
                    "ordinal", InadmissibleOrigin.index ordinal;
                    "label", InadmissibleOrigin.label lab;
                    "raw", Asrt.to_yojson def;
                    "substitution", InadmissibleOrigin.subst_json diagnostic_subst;
                    "result", Asrt.to_yojson result;
                    "source_final_event", (match InadmissibleOrigin.final_event name with
                      | None -> `Null | Some id -> `Int id)]);
                 result)
               pred.pred_definitions
           in
           L.tmi (fun m ->
               m "%a ->\n%a" Asrt.pp_atom asrt
                 (Fmt.list ~sep:(Fmt.any "\n;\n") Asrt.pp)
                 asrts);
           asrts
       | Asrt.CorePred (cp_name, ins, outs) as asrt
         when (not (must_keep_folded cp_name)) && is_user_pred cp_name -> (
           let name = Option.get (Asrt.as_user_pred_name cp_name) in
           let args = ins @ outs in
           try
             L.tmi (fun fmt -> fmt "AutoUnfold: %a : %s" Asrt.pp_atom asrt name);
             let pred : Pred.t = Hashtbl.find predicates name in
             (* If it is not, replace the predicate assertion for the list of its definitions
                substituting the formal parameters of the predicate with the corresponding
                logical expressions in the argument list *)
             let params, _ = List.split pred.pred_params in
             let subst = SVal.SSubst.init (List.combine params args) in
             L.tmi (fun fmt ->
                 fmt "PREDICATE %s has %d definitions" pred.pred_name
                   (List.length pred.pred_definitions));
             let diagnostic_subst = InadmissibleOrigin.save_subst subst in
             let new_asrts =
               InadmissibleOrigin.map_defs
                 (fun ordinal (lab, a) ->
                   let raw_definition = a in
                   L.tmi (fun fmt -> fmt "Before Auto Unfolding: %a" Asrt.pp a);
                   let facts =
                     List.map (fun fact -> Asrt.Pure fact) pred.pred_facts
                   in
                   let a = a @ facts in
                   let result = instantiate subst a in
                   InadmissibleOrigin.trace "substitution" (fun () ->
                     ["atom", InadmissibleOrigin.index atom_ordinal;
                      "predicate", `String name;
                      "arguments", `List (List.map Expr.to_yojson args);
                      "ordinal", InadmissibleOrigin.index ordinal;
                      "label", InadmissibleOrigin.label lab;
                      "raw", Asrt.to_yojson raw_definition;
                      "with_facts", Asrt.to_yojson a;
                      "substitution", InadmissibleOrigin.subst_json diagnostic_subst;
                      "result", Asrt.to_yojson result]);
                   L.tmi (fun fmt ->
                       fmt "After Auto Unfolding: %a" Asrt.pp result);
                   result)
                 pred.pred_definitions
             in

             (* FIXME:
                If we processed the predicate definitions in order the recursive call to auto unfold
                would be avoided *)
             let au_no_rec =
               auto_unfold ?check_instantiation ~unfold_rec_predicates:false predicates rec_tbl
             in
             let result =
               if not (InadmissibleOrigin.active ()) then
                 List.concat_map au_no_rec new_asrts
               else
                 List.concat (List.mapi (fun ordinal a ->
                   let edge = InadmissibleOrigin.emit "recursive-input" (fun () ->
                     ["atom", InadmissibleOrigin.index atom_ordinal;
                      "predicate", `String name; "definition", `Int ordinal;
                      "input", Asrt.to_yojson a]) in
                   InadmissibleOrigin.within edge (fun () -> au_no_rec a))
                   new_asrts)
             in
             InadmissibleOrigin.filter "recursive-result"
               Simplifications.admissible_assertion result
           with Not_found ->
             raise (Failure ("Error: Can't auto_unfold predicate " ^ name)))
       | asrt -> [ [ asrt ] ])
  (* Now that all assertions have been unfolded to multiple options, do the
     cross products of options
     e.g. [[a1; a2]; [b1; b2]] -> [[a1; b1]; [a1; b2]; [a2; b1]; [a2; b2]] *)
  |> List.fold_left
       (fun acc asrts ->
         match product_ordinal with
         | None ->
             List.concat_map
               (fun asrt -> List.map (fun asrt' -> asrt' @ asrt) asrts)
               acc
         | Some ordinal ->
             let stage = !ordinal in incr ordinal;
             InadmissibleOrigin.product stage acc asrts)
       [ [] ]
  |> InadmissibleOrigin.filter "auto-result" Simplifications.admissible_assertion)

(*
 * Return: Hashtbl from predicate name to boolean
 * meaning "recursive" or "not recursive"
 *)
let find_recursive_preds (preds : (string, Pred.t) Hashtbl.t) :
    (string, bool) Hashtbl.t =
  let count = ref 0 in
  let max_index = 100_000 in

  (* mark visited predicates and remember the smallest index they can go to *)
  let is_recursive_pred = Hashtbl.create small_tbl_size in
  let open_pred = Hashtbl.create small_tbl_size in
  let visited = Hashtbl.create small_tbl_size in

  (* remember which predicates are still in our DFS stack (to detect cycles) *)
  (* Tarjan's SCC algorithm on predicate nodes; if recursive,
     returns the index where recursion starts, otherwise None *)
  let rec explore pred_name =
    match Hashtbl.find_opt visited pred_name with
    | Some min_index ->
        (* Already explored *)
        if Hashtbl.find open_pred pred_name then
          (* Part of the current component: recursivity detected *)
          Some min_index
        else (* A previously explored component *)
          None
    | None ->
        (* Exploring for the first time *)
        let index = !count in
        incr count;
        Hashtbl.add visited pred_name index;
        Hashtbl.add open_pred pred_name true;
        (* make sure that the hash table is well-formed *)
        assert (Hashtbl.mem preds pred_name);
        let pred = Hashtbl.find preds pred_name in
        (* Find the names of all predicates that the current predicate uses *)
        let neighbours =
          List.concat
            (List.map
               (fun (_, asrt) -> Asrt.pred_names asrt)
               pred.pred_definitions)
        in
        (* Compute the smallest index reachable from its neighbours *)
        let min_index =
          List.fold_left
            (fun min_so_far neighbour_name ->
              match explore neighbour_name with
              | None -> min_so_far
              | Some index -> min min_so_far index)
            max_index neighbours
        in
        Hashtbl.replace open_pred pred_name false;
        (* This predicate is recursive if we have seen an index smaller or equal than its own *)
        if min_index <= index then (
          Hashtbl.replace visited pred_name min_index;
          Hashtbl.add is_recursive_pred pred_name true;
          Some min_index)
        else (
          Hashtbl.add is_recursive_pred pred_name false;
          None)
  in
  (* Launch the exploration from each predicate, unless it's already been visited in a previous one *)
  Hashtbl.iter
    (fun name _ -> if not (Hashtbl.mem visited name) then ignore (explore name))
    preds;
  is_recursive_pred

let simplify_and_prune (pred : Pred.t) : Pred.t =
  InadmissibleOrigin.with_scope pred.pred_name (-1) (fun () ->
  L.verbose (fun fmt ->
      fmt "Predicate %s has %d definitions before pruning." pred.pred_name
        (List.length pred.pred_definitions));
  let new_defs =
    InadmissibleOrigin.map_defs
      (fun ordinal (oc, x) ->
        let reduced = Reduction.reduce_assertion x in
        InadmissibleOrigin.trace "reduce" (fun () ->
          ["ordinal", InadmissibleOrigin.index ordinal;
           "label", InadmissibleOrigin.label oc;
           "input", Asrt.to_yojson x; "output", Asrt.to_yojson reduced]);
        (oc, reduced))
      pred.pred_definitions
  in
  let new_defs =
    if not (InadmissibleOrigin.active ()) then
      List.filter (fun (_, x) -> Simplifications.admissible_assertion x) new_defs
    else
      let before = ref 0 and after = ref 0 in
      List.filter (fun (lab, x) ->
        let ordinal = !before in incr before;
        let keep = Simplifications.admissible_assertion x in
        let output = if keep then (let n = !after in incr after; `Int n) else `Null in
        InadmissibleOrigin.trace "prune" (fun () ->
          ["ordinal", `Int ordinal; "output_ordinal", output;
           "label", InadmissibleOrigin.label lab; "assertion", Asrt.to_yojson x;
           "keep", `Bool keep]);
        keep) new_defs
  in
  L.verbose (fun fmt ->
      fmt "Predicate %s left with %d definitions after pruning." pred.pred_name
        (List.length new_defs));
  { pred with pred_definitions = new_defs })

(*
 * Return: Hashtbl from predicate name to boolean
 * meaning "pure" or "not pure"
 *)
let find_pure_preds (preds : (string, Pred.t) Hashtbl.t) :
    (string, bool) Hashtbl.t =
  let is_pure_pred = Hashtbl.create small_tbl_size in
  (* we mark visited predicates and remember their pureness at the same time *)
  let explore pred_name =
    match Hashtbl.find_opt is_pure_pred pred_name with
    | Some is_pure ->
        (* predicate already visited *)
        is_pure
    | None ->
        (* discovering new predicate *)
        Hashtbl.add is_pure_pred pred_name true;
        (* assume predicates are pure until proven otherwise,
             for recursive calls *)
        let pred = Hashtbl.find preds pred_name in
        let is_pure =
          List.for_all
            (fun (_, asrt) -> List.for_all Asrt.is_pure_asrt asrt)
            pred.pred_definitions
        in

        Hashtbl.replace is_pure_pred pred_name is_pure;
        is_pure
  in
  Hashtbl.iter (fun pred_name _ -> ignore (explore pred_name)) preds;
  is_pure_pred

let unfold_preds (preds : (string, Pred.t) Hashtbl.t) :
    (string, Pred.t) Hashtbl.t * (string, bool) Hashtbl.t =
  (* Detect recursive and pure predicates *)
  let copy_preds = Hashtbl.create small_tbl_size in
  let recursion_info = find_recursive_preds preds in

  let pred_dependency_info : (string * string list) list =
    Hashtbl.fold
      (fun name (pred : Pred.t) res ->
        let deps =
          List.sort_uniq compare
            (List.concat_map
               (fun (_, asrt) -> Asrt.pred_names asrt)
               pred.pred_definitions)
        in
        (name, deps) :: res)
      preds []
  in
  let pred_dependency_info =
    List.sort
      (fun (a, x) (b, y) ->
        match (List.mem b x, List.mem a y) with
        | true, true -> 0
        | true, false -> -1
        | false, true -> 1
        | false, false -> compare (List.length x) (List.length y))
      pred_dependency_info
  in
  L.verbose (fun fmt ->
      fmt "Unfold order: %a"
        Fmt.(list ~sep:comma string)
        (fst (List.split pred_dependency_info)));
  List.iter
    (fun (name, _) ->
      let pred = Hashtbl.find preds name in
      L.verbose (fun fmt -> fmt "Unfolding predicate: %s" pred.pred_name);
      let definitions' : ((string * string list) option * Asrt.t) list =
        if not (InadmissibleOrigin.selected name) then
          List.concat_map
            (fun (os, a) ->
              List.map (fun a -> (os, a)) (auto_unfold preds recursion_info a))
            pred.pred_definitions
        else
          List.concat (List.mapi (fun ordinal (os, a) ->
            InadmissibleOrigin.with_scope name ordinal (fun () ->
              let expanded = auto_unfold preds recursion_info a in
              InadmissibleOrigin.trace "expanded-group" (fun () ->
                ["original_ordinal", `Int ordinal;
                 "label", InadmissibleOrigin.label os;
                 "input", Asrt.to_yojson a;
                 "outputs", InadmissibleOrigin.asts expanded]);
              List.map (fun a -> (os, a)) expanded))
            pred.pred_definitions)
      in
      L.verbose (fun fmt ->
          fmt "Definitions' has a length of %d" (List.length definitions'));
      let ret_pred = { pred with pred_definitions = definitions' } in
      L.verbose (fun fmt -> fmt "Pruning.");
      let ret_pred = simplify_and_prune ret_pred in
      InadmissibleOrigin.record_pred "pruned" ret_pred;
      L.verbose (fun fmt -> fmt "Done pruning.");
      Hashtbl.replace copy_preds ret_pred.pred_name ret_pred;
      Hashtbl.replace unfolded_preds ret_pred.pred_name ret_pred)
    pred_dependency_info;
  (copy_preds, recursion_info)

(* Without a total case inventory, remember which names came from the source
   PRE. Unfolding can erase an argument or introduce predicate locals. Two
   identical expanded assertions can therefore have different inputs. Keep
   each association only as long as its immutable expansion lives. *)
module Expanded_inputs = Ephemeron.K1.Make (struct
  type t = Spec.st

  let equal a b = a == b
  let hash = Hashtbl.hash
end)

let expanded_inputs = Expanded_inputs.create 16

let procedure_inputs (s : Spec.st) =
  match Expanded_inputs.find_opt expanded_inputs s with
  | Some inputs -> inputs
  | None -> Asrt.lvars (fst s.ss_pre)

let unfold_spec
    ?cases
    ?(emit_provenance = true)
    (preds : (string, Pred.t) Hashtbl.t)
    (rec_info : (string, bool) Hashtbl.t)
    (spec : Spec.t) : Spec.t =
  let exception Undeclared_input of string in
  let check_instantiation =
    if emit_provenance && Exec_mode.is_verification_exec !Config.current_exec_mode then
      let allowed = SS.of_list (Spec.input_params spec) in
      Some (fun a ->
          match Procedure_inputs.undeclared allowed a with
          | None -> ()
          | Some name -> raise (Undeclared_input name))
    else None
  in
  let aux (sspec : Spec.st) : Spec.st list =
    let remember_inputs =
      Option.is_none cases && Exec_mode.is_verification_exec !Config.current_exec_mode
    in
    let inputs = if remember_inputs then procedure_inputs sspec else SS.empty in
    let pres : Asrt.t located list =
      concat_map_fst (auto_unfold ?check_instantiation preds rec_info) sspec.ss_pre
    in
    L.verbose (fun fmt -> fmt "Pre admissibility: %s" spec.spec_name);
    L.tmi (fun fmt ->
        fmt "@[<hov 2>Testing admissibility for assertions:@.%a@]"
          (Fmt.list Asrt.pp) (List.map fst pres));
    let pres =
      List.filter
        (fun (pre, _) -> Simplifications.admissible_assertion pre)
        pres
    in
    let posts : Asrt.t located list =
      List.concat_map
        (concat_map_fst @@ auto_unfold preds rec_info)
        sspec.ss_posts
    in
    let posts = List.map (map_fst (Reduction.reduce_assertion ~inputs)) posts in
    L.verbose (fun fmt -> fmt "Post admissibility: %s" spec.spec_name);
    L.tmi (fun fmt ->
        fmt "@[<hov 2>Testing admissibility for assertions:@.%a@]"
          (Fmt.list Asrt.pp) (List.map fst posts));
    let posts =
      List.filter
        (fun (post, _) -> Simplifications.admissible_assertion post)
        posts
    in
    (* The source scope has already passed validation. A synthetic false
       post has no public witness for the scope equality to bind. *)
    let ss_posts, ss_verifier_scope =
      match (sspec.ss_posts, posts) with
      | _ :: _, [] -> ([ ([ Asrt.Pure Expr.false_ ], spec.spec_location) ], None)
      | _ -> (posts, sspec.ss_verifier_scope)
    in
    let outputs =
      List.map
        (fun ss_pre -> Spec.{ sspec with ss_pre; ss_posts; ss_verifier_scope })
        pres
    in
    if remember_inputs then
      List.iter (fun s -> Expanded_inputs.replace expanded_inputs s inputs) outputs;
    outputs
  in
  let spec_sspecs =
    let cases = if emit_provenance then cases else None in
    Total_cases.expand cases Procedure spec.spec_name
      (fun ordinal (sspec : Spec.st) ->
        let outputs =
          try aux sspec with Undeclared_input name ->
            Total_cases.reject_input cases spec.spec_name ordinal (snd sspec.ss_pre)
              ("undeclared input " ^ name);
            (* Keep the rejected source slot until the proof group reports it. *)
            [ sspec ]
        in
        if emit_provenance && Preparation_provenance.captures "procedure" spec.spec_name then
          Preparation_provenance.spec_group spec.spec_name ordinal sspec.ss_pre outputs;
        outputs)
      spec.spec_sspecs
  in
  match spec_sspecs with
  | [] -> Fmt.failwith "unfolding in spec at preprocessing led to no spec!"
  | _ ->
      ();
      { spec with spec_sspecs }

let unfold_lemma
    ?cases
    (preds : (string, Pred.t) Hashtbl.t)
    (rec_info : (string, bool) Hashtbl.t)
    (lemma : Lemma.t) : Lemma.t =
  let unfold_lemma_spec (spec : Lemma.spec) =
    L.verbose (fun fmt ->
        fmt "Unfolding spec of lemma: %s with pre-condition\n%a"
          lemma.lemma_name Asrt.pp (fst spec.lemma_hyp));
    let lemma_hyps : Asrt.t located list =
      let unfolded_lemma_pre =
        concat_map_fst (auto_unfold preds rec_info) spec.lemma_hyp
      in
      List.filter
        (fun (pre, _) -> Simplifications.admissible_assertion pre)
        unfolded_lemma_pre
    in
    let lemma_concs : Asrt.t located list =
      List.concat_map
        (concat_map_fst (auto_unfold preds rec_info))
        spec.lemma_concs
    in
    List.map
      (fun lemma_hyp ->
        Lemma.
          { lemma_hyp; lemma_concs; lemma_spec_variant = lemma.lemma_variant })
      lemma_hyps
  in
  {
    lemma with
    lemma_specs =
      Total_cases.expand cases Lemma lemma.lemma_name
        (fun ordinal (spec : Lemma.spec) ->
          let outputs = unfold_lemma_spec spec in
          if Preparation_provenance.captures "lemma" lemma.lemma_name then
            Preparation_provenance.lemma_group lemma.lemma_name ordinal
              spec.lemma_hyp outputs;
          outputs)
        lemma.lemma_specs;
  }

let unfold_bispec
    (preds : (string, Pred.t) Hashtbl.t)
    (rec_info : (string, bool) Hashtbl.t)
    (bi_spec : BiSpec.t) : BiSpec.t =
  let depth = !bi_unfold_depth in
  let rec unfold_pres curr_depth curr_pres =
    if curr_depth <= 0 then curr_pres
    else
      let new_pres =
        List.concat_map
          (concat_map_fst
             (auto_unfold ~unfold_rec_predicates:true preds rec_info))
          curr_pres
      in
      unfold_pres (curr_depth - 1) new_pres
  in
  let bispec_pres : Asrt.t located list =
    unfold_pres depth bi_spec.bispec_pres
  in
  { bi_spec with bispec_pres }

let remove_equalities_between_binders_and_lvars binders assertion =
  let module Union_find = Preprocessing_utils.Union_find in
  let is_binder x = List.mem x binders in
  let priority x y =
    match (is_binder x, is_binder y) with
    | true, true | false, false -> `Eq
    | true, false -> `Greater
    | false, true -> `Lower
  in
  let equal = String.equal in
  let uf = Union_find.init ~priority ~equal in
  let rec union_expr (e1 : Expr.t) (e2 : Expr.t) =
    match (e1, e2) with
    | (LVar x | PVar x), (LVar y | PVar y) -> Union_find.union uf x y
    | EList x, EList y -> (
        try List.iter2 union_expr x y
        with Invalid_argument _ ->
          Fmt.failwith "Equality between two lists of different sizes")
    | _ -> ()
  in
  let uf_maker =
    object
      inherit [_] Visitors.iter
      method! visit_BinOp _ e1 op e2 = if op = Equal then union_expr e1 e2
    end
  in
  uf_maker#visit_assertion () assertion;
  let substitutor =
    object
      inherit [_] Visitors.endo as super

      method! visit_expr () e =
        match e with
        | LVar x | PVar x ->
            let rep = Union_find.rep uf x in
            if String.equal x rep then e else Expr.var_to_expr rep
        | _ -> super#visit_expr () e
    end
  in
  substitutor#visit_assertion () assertion

let unfold_cmd
    (preds : (string, Pred.t) Hashtbl.t)
    (rec_info : (string, bool) Hashtbl.t)
    (cmd : int Cmd.t) : int Cmd.t =
  match cmd with
  | Logic (SL (SepAssert (a, binders))) -> (
      let asrts = auto_unfold preds rec_info a in
      match asrts with
      | [ a ] -> Logic (SL (SepAssert (a, binders)))
      | _ -> Logic (SL (SepAssert (a, binders))))
  | Logic (SL (Invariant (a, binders, rank))) ->
      let a =
        match auto_unfold preds rec_info a with
        | [ a ] -> a
        | _ -> a
      in
      let a =
        if !Config.Verification.total then a
        else remove_equalities_between_binders_and_lvars binders a
      in
      Logic (SL (Invariant (a, binders, rank)))
  | _ -> cmd

let unfold_proc
    ?cases
    (preds : (string, Pred.t) Hashtbl.t)
    (rec_info : (string, bool) Hashtbl.t)
    (proc : ('a, int) Proc.t) : ('a, int) Proc.t =
  Logging.normal (fun f ->
      f "UNFOLD_PROC ! %a" (Proc.pp_indexed ~pp_annot:Fmt.nop) proc);
  let new_spec =
    if Total_cases.rejected_inputs cases proc.proc_name then proc.proc_spec
    else Option.map (unfold_spec ?cases preds rec_info) proc.proc_spec
  in
  let new_body =
    Array.map
      (fun (annot, lab, cmd) -> (annot, lab, unfold_cmd preds rec_info cmd))
      proc.proc_body
  in
  { proc with proc_spec = new_spec; proc_body = new_body }

let type_and_join_predicates preds =
  let copy_preds = Hashtbl.create small_tbl_size in
  let join_preds (pred1 : Pred.t) (pred2 : Pred.t) : Pred.t =
    L.tmi (fun fmt -> fmt "Join preds: %s, %s" pred1.pred_name pred2.pred_name);
    if
      pred1.pred_name <> pred2.pred_name
      || pred1.pred_num_params <> pred2.pred_num_params
    then
      let msg =
        Printf.sprintf
          "Incompatible predicate definitions for: %s\n\
           \tName:%s\tName:%s\n\
           \tParams:%d\tParams:%d"
          pred1.pred_name pred1.pred_name pred2.pred_name pred1.pred_num_params
          pred2.pred_num_params
      in
      Logging.fail msg
    else
      let p1_params, _ = List.split pred1.pred_params in
      let p2_params, _ = List.split pred2.pred_params in
      let subst =
        SVal.SSubst.init
          (List.combine p2_params
             (List.map (fun var -> Expr.PVar var) p1_params))
      in
      let defs =
        pred1.pred_definitions
        @ List.map
            (fun (oid, a) ->
              (oid, SVal.SSubst.substitute_asrt subst ~partial:true a))
            pred2.pred_definitions
      in
      (* A single clause can forbid automatic unfolding. Duplication and
         exemptions from tracking or scope checks require unanimous consent. *)
      {
        pred1 with
        pred_definitions = defs;
        pred_nounfold = pred1.pred_nounfold || pred2.pred_nounfold;
        pred_pure = pred1.pred_pure && pred2.pred_pure;
        pred_internal = pred1.pred_internal && pred2.pred_internal;
        pred_normalised = pred1.pred_normalised && pred2.pred_normalised;
      }
  in

  (* Explicit Parameter Types *)
  Hashtbl.iter
    (fun name pred ->
      (* Substitute literals in the head for logical variables *)
      let pred =
        match Pred.explicit_param_types preds pred with
        | Ok pred -> pred
        | Error msg ->
            raise
              (Gillian_result.Exc.analysis_failure ~is_preprocessing:true
                 ?loc:pred.pred_loc msg)
      in
      (* Join the new predicate definition with all previous for the same predicate (if any) *)
      try
        let current_pred = Hashtbl.find copy_preds name in
        Hashtbl.replace copy_preds name (join_preds current_pred pred)
      with
      | Not_found -> Hashtbl.replace copy_preds name pred
      | Failure reason ->
          raise (Failure ("Error in predicate " ^ name ^ ": " ^ reason)))
    preds;

  copy_preds

let explicit_param_types
    (procs : (string, ('a, int) Proc.t) Hashtbl.t)
    (preds : (string, Pred.t) Hashtbl.t)
    (lemmas : (string, Lemma.t) Hashtbl.t) :
    (string, ('a, int) Proc.t) Hashtbl.t
    * (string, Pred.t) Hashtbl.t
    * (string, Lemma.t) Hashtbl.t =
  let copy_preds = type_and_join_predicates preds in
  let copy_procs = Hashtbl.create small_tbl_size in
  let copy_lemmas = Hashtbl.create small_tbl_size in

  Hashtbl.iter
    (fun name (proc : ('a, int) Proc.t) ->
      match proc.proc_spec with
      | None -> Hashtbl.replace copy_procs name proc
      | Some spec ->
          let spec' = Spec.parameter_types preds spec in
          let proc' = { proc with proc_spec = Some spec' } in
          Hashtbl.replace copy_procs name proc')
    procs;

  Hashtbl.iter
    (fun name (lemma : Lemma.t) ->
      let lemma' = Lemma.parameter_types preds lemma in
      Hashtbl.replace copy_lemmas name lemma')
    lemmas;

  (copy_procs, copy_preds, copy_lemmas)

let unfold_procs
    ?cases
    (preds : (string, Pred.t) Hashtbl.t)
    (rec_info : (string, bool) Hashtbl.t)
    (procs : (string, ('a, int) Proc.t) Hashtbl.t) :
    (string, ('a, int) Proc.t) Hashtbl.t =
  let copy_procs = Hashtbl.create small_tbl_size in

  Hashtbl.iter
    (fun name (proc : ('a, int) Proc.t) ->
      let proc' = unfold_proc ?cases preds rec_info proc in
      Hashtbl.replace copy_procs name proc')
    procs;

  copy_procs

let unfold_specs
    ?cases
    ~emit_provenance
    (preds : (string, Pred.t) Hashtbl.t)
    (rec_info : (string, bool) Hashtbl.t)
    (specs : (string, Spec.t) Hashtbl.t) : (string, Spec.t) Hashtbl.t =
  let copy_specs = Hashtbl.create small_tbl_size in

  Hashtbl.iter
    (fun name (spec : Spec.t) ->
      let spec' = unfold_spec ?cases ~emit_provenance:(emit_provenance spec.spec_name) preds rec_info spec in
      Hashtbl.replace copy_specs name spec')
    specs;

  copy_specs

let unfold_lemmas
    ?cases
    (preds : (string, Pred.t) Hashtbl.t)
    (rec_info : (string, bool) Hashtbl.t)
    (lemmas : (string, Lemma.t) Hashtbl.t) : (string, Lemma.t) Hashtbl.t =
  let copy_lemmas = Hashtbl.create small_tbl_size in

  Hashtbl.iter
    (fun name (lemma : Lemma.t) ->
      let lemma' = unfold_lemma ?cases preds rec_info lemma in
      Hashtbl.replace copy_lemmas name lemma')
    lemmas;

  copy_lemmas

let unfold_bispecs
    (preds : (string, Pred.t) Hashtbl.t)
    (rec_info : (string, bool) Hashtbl.t)
    (bispecs : (string, BiSpec.t) Hashtbl.t) : (string, BiSpec.t) Hashtbl.t =
  let copy_bispecs = Hashtbl.create small_tbl_size in

  Hashtbl.iter
    (fun name (bispec : BiSpec.t) ->
      let bispec' = unfold_bispec preds rec_info bispec in
      Hashtbl.replace copy_bispecs name bispec')
    bispecs;

  copy_bispecs

(* let create_partial_matches
     (procs    : (string, Proc.t) Hashtbl.t) : unit =

   Hashtbl.iter
     (fun name (proc : Proc.t) ->
       match proc.spec with
         | None -> ()
         | Some spec ->
             match MP.create_partial_match_spec spec with
             | None -> ()
             | Some sspec ->
                 Hashtbl.replace procs name { proc with Proc.spec = Some { spec with sspecs = spec.sspecs @ [ sspec ] } }
     ) procs *)

(* For each guarded predicate, we add an abstract close token to the predicate table. *)
let add_closing_tokens preds =
  let guarded_predicates =
    Hashtbl.to_seq_values preds
    |> Seq.filter (fun (pred : Pred.t) -> Option.is_some pred.pred_guard)
    |> List.of_seq
    (* Can't keep the sequence, or we'd be modifying the hashtbl while iterating over it. *)
  in
  (* We add the the close_token to each definition. *)
  List.to_seq guarded_predicates
  |> Seq.map (fun (pred : Pred.t) ->
         {
           pred with
           pred_definitions =
             List.map
               (fun (x, def) -> (x, Pred.close_token_call pred :: def))
               pred.pred_definitions;
         })
  |> Seq.iter (fun (pred : Pred.t) -> Hashtbl.replace preds pred.pred_name pred);
  (* We add the close tokens to the table. *)
  List.iter
    (fun (pred : Pred.t) ->
      let pred_name = Pred.close_token_name pred in
      let pred_params = Pred.in_args pred pred.pred_params in
      let pred_num_params = List.length pred_params in
      let close_token =
        Pred.
          {
            pred_name;
            pred_source_path = pred.pred_source_path;
            pred_loc = pred.pred_loc;
            pred_internal = false;
            pred_num_params;
            pred_params;
            ins_number = pred_num_params;
            pred_facts = [];
            pred_definitions = [];
            pred_guard = None;
            pred_pure = false;
            pred_abstract = true;
            pred_nounfold = true;
            pred_normalised = false;
          }
      in
      Hashtbl.replace preds pred_name close_token)
    guarded_predicates

let validate_source_posts (spec : Spec.t) =
  if spec.spec_to_verify
     && List.exists (fun (s : Spec.st) -> s.ss_posts = []) spec.spec_sspecs
  then
    raise
      (Gillian_result.Exc.analysis_failure ~is_preprocessing:true
         ~in_target:spec.spec_name ?loc:spec.spec_location
         ("Specification without post-condition for function " ^ spec.spec_name))

let restrict_total_predicates preds =
  (* User facts and purity annotations are proof hints, not axioms for total
     verification. Keep definitions unchanged. Parameter type facts added below
     are justified by the same types explicitly added to every definition. *)
  (if !Config.Verification.total then
     let resource_free root =
       (* Type elaboration joins sibling declarations. Check every reachable
          clause before giving that join (or an alias) permission to duplicate. *)
       let seen = ref SS.empty in
       let rec visit name =
         if SS.mem name !seen then true
         else (
           seen := SS.add name !seen;
           match Hashtbl.find_all preds name with
           | [] -> false
           | declarations -> List.for_all check_declaration declarations)
       and check_declaration (pred : Pred.t) =
         not pred.pred_abstract
         && Option.is_none pred.pred_guard
         && List.for_all
              (fun (_, definition) -> List.for_all check_atom definition)
              pred.pred_definitions
       and check_atom = function
         | Asrt.Emp | Pure _ | Types _ -> true
         | CorePred (name, _, _) ->
             Option.fold ~none:false ~some:visit (Asrt.as_user_pred_name name)
         | Wand _ -> false
       in
       visit root
     in
     Hashtbl.filter_map_inplace
       (fun name (pred : Pred.t) ->
         Some
           {
             pred with
             Pred.pred_facts = [];
             pred_pure = pred.pred_pure && resource_free name;
           })
       preds)

let domain_visitor preds' =
  object
    inherit [_] Visitors.endo

    method! visit_assertion () a =
      (* Invariants and macro assertions need the same declared predicate
         parameter types already elaborated in specs and definitions. *)
      let a =
        match Pred.extend_asrt_pred_types preds' a with
        | Ok a -> a
        | Error msg ->
            raise
              (Gillian_result.Exc.analysis_failure ~is_preprocessing:true
                 msg)
      in
      Totality.preserve_assertion_domains a
  end

(* Raw matching-plan clients can bypass preprocessing. Only elaborate tables
   that still contain siblings. Re-elaborating a prepared table would duplicate
   type facts and domain checks. Never change the caller's raw declarations. *)
let predicates_for_planning preds =
  let has_siblings name =
    match Hashtbl.find_all preds name with _ :: _ :: _ -> true | _ -> false
  in
  if not (Seq.exists has_siblings (Hashtbl.to_seq_keys preds)) then preds
  else (
    Prog.validate_predicate_headers preds;
    let preds = Hashtbl.copy preds in
    restrict_total_predicates preds;
    let joined = type_and_join_predicates preds in
    (if !Config.Verification.total then (
       let preserve = domain_visitor joined in
       Hashtbl.filter_map_inplace
         (fun _ p -> Some (preserve#visit_pred () p))
         joined));
    add_closing_tokens joined;
    joined)

(* The same verifier API accepts source and preprocessed programs. Unfolding
   can decompose a scope list in a public post. Only the immutable cases we
   produced from checked source may use the witness check alone. Weak keys
   keep neither a program nor its proof data alive between runs. *)
module Reduced_scopes = Weak.Make (struct
  type t = Spec.st

  let equal a b = a == b
  let hash = Hashtbl.hash
end)

let reduced_scopes = Reduced_scopes.create 16

(* Inspect the linked declarations before input validation removes unavailable
   summaries or unfolding discards infeasible cases. *)
let validate_source_contracts ~at_source (prog : ('a, int) Prog.t) =
  let reject (spec : Spec.t) msg =
    raise (Gillian_result.Exc.analysis_failure ~is_preprocessing:true
      ~in_target:spec.spec_name ?loc:spec.spec_location msg)
  in
  let check_body spec =
    validate_source_posts spec;
    List.iter (fun (s : Spec.st) ->
      let exact_target =
        at_source || Option.is_none s.ss_verifier_scope
        || not (Reduced_scopes.mem reduced_scopes s)
      in
      (try Spec.validate_verifier_scope ~exact_target s
       with Invalid_argument msg -> reject spec msg);
      if Option.is_some s.ss_verifier_scope &&
         (not spec.Spec.spec_to_verify || spec.spec_name = !Config.entry_point)
      then reject spec "Verifier scope metadata requires a verified non-main body")
      spec.Spec.spec_sspecs
  in
  Hashtbl.iter (fun _ (p : ('a, int) Proc.t) ->
    Option.iter check_body p.proc_spec) prog.procs;
  Hashtbl.iter (fun _ (s : Spec.t) ->
    validate_source_posts s;
    if List.exists (fun (c : Spec.st) -> Option.is_some c.ss_verifier_scope)
         s.spec_sspecs then
      reject s "Verifier scope metadata is not allowed on only-spec declarations")
    prog.only_specs

let validate_inputs ?cases prog =
  Prog.validate_declarations prog;
  validate_source_contracts ~at_source:false prog;
  Procedure_inputs.validate ?cases prog

let preprocess ?cases (prog : ('a, int) Prog.t) (unfold : bool) : ('a, int) Prog.t =
  (* Direct callers may bypass both linking and case creation. *)
  if Exec_mode.is_verification_exec !Config.current_exec_mode && Option.is_none cases
  then Prog.validate_declarations prog;
  Total_cases.with_input_names ~prog cases @@ fun () ->
  Preparation_provenance.with_preprocess prog @@ fun () ->
  validate_source_contracts ~at_source:true prog;
  let prog =
    if Exec_mode.is_verification_exec !Config.current_exec_mode then
      Procedure_inputs.validate ?cases prog
    else prog
  in
  L.Phase.with_normal ~title:"Logic preprocessing" @@ fun () ->
  Prog_env.using_prog prog @@ fun () ->
  let procs = prog.procs in
  let preds = prog.preds in
  let lemmas = prog.lemmas in
  let onlyspecs = prog.only_specs in
  InadmissibleOrigin.prepare preds;

  restrict_total_predicates preds;

  let procs', preds', lemmas' = explicit_param_types procs preds lemmas in
  InadmissibleOrigin.record_table "typed" preds';

  let () =
    Hashtbl.filter_map_inplace
      (fun _ lemma ->
        let lemma = Lemma.add_param_bindings lemma in
        Some lemma)
      lemmas'
  in

  (* Do this after type elaboration but before auto-unfolding can drop an
     unused argument or reduction can erase a partial subexpression. *)
  let () =
    if !Config.Verification.total then (
      let preserve = domain_visitor preds' in
      Hashtbl.filter_map_inplace
        (fun _ p -> Some (preserve#visit_proc () p))
        procs';
      Hashtbl.filter_map_inplace
        (fun _ p -> Some (preserve#visit_pred () p))
        preds';
      Hashtbl.filter_map_inplace
        (fun _ l -> Some (preserve#visit_lemma () l))
        lemmas';
      Hashtbl.filter_map_inplace
        (fun _ s -> Some (preserve#visit_spec () s))
        onlyspecs;
      Hashtbl.filter_map_inplace
        (fun _ m -> Some (preserve#visit_macro () m))
        prog.macros)
  in

  InadmissibleOrigin.record_table "domains-preserved" preds';
  Preparation_provenance.before_expansion ~procs:procs' ~lemmas:lemmas';
  let preds'', procs'', bi_specs, lemmas'', onlyspecs' =
    match unfold with
    | false -> (preds', procs', prog.bi_specs, lemmas', onlyspecs)
    | true ->
        let preds'', rec_info = unfold_preds preds' in
        let procs'' = unfold_procs ?cases preds'' rec_info procs' in
        let bi_specs = unfold_bispecs preds'' rec_info prog.bi_specs in
        let lemmas'' = unfold_lemmas ?cases preds'' rec_info lemmas' in
        (* Total verification uses an attached body contract even when invalid
           or unchecked; never emit a second parent for its shadowed axiom.
           Unfold the axiom normally so passive capture cannot alter semantics. *)
        let emit_provenance name =
          not !Config.Verification.total ||
          match Hashtbl.find_opt procs' name with
          | Some proc -> Option.is_none proc.Proc.proc_spec
          | None -> true
        in
        let onlyspecs' = unfold_specs ?cases ~emit_provenance preds'' rec_info onlyspecs in
        (* create_partial_matches procs'';  *)
        (preds'', procs'', bi_specs, lemmas'', onlyspecs')
  in
  add_closing_tokens preds'';
  InadmissibleOrigin.record_table "installed" preds'';
  let result = {
    prog with
    preds = preds'';
    procs = procs'';
    bi_specs;
    lemmas = lemmas'';
    only_specs = onlyspecs';
  } in
  Preparation_provenance.preprocessed result ~unfold;
  if unfold then
    Hashtbl.iter
      (fun _ (proc : ('a, int) Proc.t) ->
        Option.iter
          (fun (spec : Spec.t) ->
            List.iter
              (fun (s : Spec.st) ->
                if Option.is_some s.ss_verifier_scope then
                  Reduced_scopes.add reduced_scopes s)
              spec.spec_sspecs)
          proc.proc_spec)
      result.procs;
  result
