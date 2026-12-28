(** Interface for GIL Predicate States. They are considered to be mutable. *)
module type S = sig
  type state_t
  type abs_t = string * SVal.M.t list

  module SMatcher : Matcher.S with type state_t = state_t

  type t = SMatcher.t = {
    state : state_t;
    preds : Preds.t;
    wands : Wands.t;
    pred_defs : MP.preds_tbl_t;
  }

  include SState.S with type t := t

  val make_p :
    preds:MP.preds_tbl_t ->
    init_data:init_data ->
    store:store_t ->
    pfs:PFS.t ->
    gamma:Type_env.t ->
    spec_vars:SS.t ->
    unit ->
    t

  val make_p_from_heap :
    pred_defs:MP.preds_tbl_t ->
    store:store_t ->
    heap:heap_t ->
    spec_vars:SS.t ->
    wands:Wands.t ->
    preds:Preds.t ->
    pfs:PFS.t ->
    gamma:Type_env.t ->
    t

  val init_with_pred_table : MP.preds_tbl_t -> init_data -> t

  (** Get preds of given symbolic state *)
  val get_preds : t -> Preds.t

  (** Set preds of given symbolic state *)
  val set_preds : t -> Preds.t -> t

  val get_wands : t -> Wands.t

  (** Set preds of given symbolic state *)
  val set_wands : t -> Wands.t -> t

  val matches : ?on_model:(Smt.model -> unit) -> t -> st -> MP.t -> Matcher.match_kind -> bool option
  val add_pred_defs : MP.preds_tbl_t -> t -> t
  val get_all_preds : ?keep:bool -> (abs_t -> bool) -> t -> abs_t list
  val set_pred : t -> abs_t -> unit
  val try_recovering : t -> vt Recovery_tactic.t -> (t list, string) result
end

module Make (State : SState.S) :
  S
    with type state_t = State.t
     and type heap_t = State.heap_t
     and type m_err_t = State.m_err_t
     and type init_data = State.init_data = struct
  open Containers
  open Literal
  module L = Logging
  module SMatcher = Matcher.Make (State)

  (* Passive opt-in context: print only literal stages, never a proof state. *)
  let lemma_stage name stage =
    try
      if Sys.getenv_opt "GILLIAN_LEMMA_STAGE_TARGET" = Some name then
        L.normal (fun m -> m "LEMMA_STAGE: %s" stage)
    with _ -> ()

  type init_data = State.init_data

  type t = SMatcher.t = {
    state : State.t;
    preds : Preds.t;
    wands : Wands.t;
    pred_defs : MP.preds_tbl_t;
  }

  type vt = Expr.t [@@deriving yojson, show]
  type st = SVal.SESubst.t
  type store_t = SStore.t
  type heap_t = State.heap_t
  type abs_t = Preds.abs_t
  type state_t = State.t
  type err_t = State.err_t [@@deriving yojson, show]
  type m_err_t = State.m_err_t [@@deriving yojson]

  exception Internal_State_Error of err_t list * t
  exception Preprocessing_Error of MP.err list

  let () =
    Printexc.register_printer (function
      | Preprocessing_Error mp_errs ->
          Some
            (Fmt.str "Preprocessing Error: %a" (Fmt.Dump.list MP.pp_err) mp_errs)
      | _ -> None)

  type action_ret = (t * vt list, err_t) Res_list.t

  (* Passive matching diagnostics: reserve space for both assertion and error,
     keep the complete message below 8 KiB, and never format the model contents. *)
  let matching_failure_message assertion error failing_model =
    let bounded pp value =
      let buffer = Buffer.create 256 in
      let remaining = ref 3584 in
      let exception Diagnostic_full in
      let write text offset length =
        let amount = min length !remaining in
        Buffer.add_substring buffer text offset amount;
        remaining := !remaining - amount;
        if amount < length then raise Diagnostic_full
      in
      let formatter = Format.make_formatter write (fun () -> ()) in
      let truncated =
        try
          pp formatter value;
          Format.pp_print_flush formatter ();
          false
        with Diagnostic_full -> true
      in
      if truncated then Buffer.add_string buffer "\n[diagnostic truncated]";
      Buffer.contents buffer
    in
    let assertion = bounded Asrt.pp assertion in
    let error = bounded State.pp_err error in
    Fmt.str
      "Assert failed with argument %s. matching failed.\nErrors:\n%s.\n\
       Failing Model: %s (contents omitted).\n"
      assertion error
      (if Option.is_some failing_model then "available" else "CANNOT CREATE MODEL")

  let init_with_pred_table pred_defs init_data =
    {
      state = State.init init_data;
      preds = Preds.init [];
      wands = Wands.init [];
      pred_defs;
    }

  let init init_data =
    let empty_pred_defs : MP.preds_tbl_t = MP.init_pred_defs () in
    {
      state = State.init init_data;
      preds = Preds.init [];
      wands = Wands.init [];
      pred_defs = empty_pred_defs;
    }

  let get_init_data astate = State.get_init_data astate.state
  let sure_is_nonempty t = State.sure_is_nonempty t.state
  let is_action_total = State.is_action_total

  let copy_with_state (astate : t) (state : state_t) =
    {
      state;
      preds = Preds.copy astate.preds;
      wands = Wands.copy astate.wands;
      pred_defs = astate.pred_defs;
    }

  let make_p
      ~(preds : MP.preds_tbl_t)
      ~(init_data : init_data)
      ~(store : store_t)
      ~(pfs : PFS.t)
      ~(gamma : Type_env.t)
      ~(spec_vars : SS.t)
      () : t =
    let state = State.make_s ~init_data ~store ~pfs ~gamma ~spec_vars in
    { state; preds = Preds.init []; wands = Wands.init []; pred_defs = preds }

  let make_s_from_heap ~heap:_ ~store:_ ~pfs:_ ~gamma:_ ~spec_vars:_ =
    failwith "Calling make_s_from_heap on SState"

  let make_p_from_heap
      ~pred_defs
      ~store
      ~heap
      ~spec_vars
      ~wands
      ~preds
      ~pfs
      ~gamma =
    let sstate = State.make_s_from_heap ~store ~heap ~spec_vars ~pfs ~gamma in
    { state = sstate; preds; wands; pred_defs }

  let make_s ~init_data:_ ~store:_ ~pfs:_ ~gamma:_ ~spec_vars:_ : t =
    failwith "Calling make_s on a PState"

  let lifecycle name astate fields =
    Owned_prefix_lifecycle.event name ~state:astate (fun () ->
      let tuples = Preds.to_list astate.preds |> List.filter (fun (name,_) ->
        Owned_prefix_lifecycle.focused name) in
      `Assoc ["tuples",`List (List.map (fun (name,args) ->
        `List [`String name;`List (List.map Expr.to_yojson args)]) tuples);
        "details",fields ()])

  (* Passive, bounded scalar observation. Never evaluates a proof expression. *)
  let summary_audit_calls = ref 0
  let summary_audit_events = ref 0
  let summary_activation ?tuple_mask audit branch phase astate =
    try match audit with
    | None -> ()
    | Some (id, _) ->
        if !summary_audit_events < 64 then (
          incr summary_audit_events;
          let owners = List.fold_left (fun n (name, _) ->
            if name = "S05CopyLeafActivation" then n + 1 else n)
              0 (Preds.to_list astate.preds) in
          match tuple_mask with
          | None -> L.normal (fun m -> m
              "SUMMARY_ACTIVATION id=%d branch=%d phase=%s owners=%d"
              id branch phase owners)
          | Some mask -> L.normal (fun m -> m
              "SUMMARY_ACTIVATION id=%d branch=%d phase=%s owners=%d tupleMask=%d"
              id branch phase owners mask))
        else if !summary_audit_events = 64 then (
          incr summary_audit_events;
          L.normal (fun m -> m "SUMMARY_ACTIVATION capped"))
    with _ -> ()

  let simplify
      ?(save = false)
      ?(kill_new_lvars : bool option)
      ?(matching = false)
      (astate : t) : SVal.SESubst.t * t list =
    let subst, states =
      State.simplify ~save ?kill_new_lvars ~matching astate.state
    in
    Preds.substitution_in_place subst astate.preds;
    Wands.substitution_in_place subst astate.wands;
    match states with
    | [] -> (subst, [])
    | [ state ] -> (subst, [ { astate with state } ])
    | states -> (subst, List.map (copy_with_state astate) states)

  let eval_expr (astate : t) (e : Expr.t) =
    try State.eval_expr astate.state e
    with State.Internal_State_Error (errs, _) ->
      raise (Internal_State_Error (errs, astate))

  let get_store (astate : t) : SStore.t = State.get_store astate.state

  let set_store (astate : t) (store : SStore.t) : t =
    { astate with state = State.set_store astate.state store }

  let get_preds (astate : t) : Preds.t = astate.preds
  let set_preds (astate : t) (preds : Preds.t) : t = { astate with preds }
  let set_wands astate wands = { astate with wands }
  let get_wands (astate : t) : Wands.t = astate.wands

  let assume ?(unfold = false) (astate : t) (v : Expr.t) : t list =
    let open Syntaxes.List in
    let* state = State.assume ~unfold astate.state v in
    let astate' = { astate with state } in
    match (!Config.unfolding && unfold, v) with
    | _, Lit (Bool true) -> [ astate' ]
    | false, _ -> [ astate' ]
    | true, _ -> (
        let unfold_vals = Expr.base_elements v in
        match
          SMatcher.unfold_with_vals ~auto_level:`Low astate' unfold_vals
        with
        | None -> [ astate' ]
        | Some next_states ->
            let* _, astate = next_states in
            let _, astates = simplify ~kill_new_lvars:false astate in
            astates)

  let assume_a
      ?(matching = false)
      ?(production = false)
      ?(time = "")
      (astate : t)
      (fs : Expr.t list) : t option =
    match State.assume_a ~matching ~production ~time astate.state fs with
    | Some state -> Some { astate with state }
    | None -> None

  let assume_t (astate : t) (v : Expr.t) (t : Type.t) : t option =
    State.assume_t astate.state v t
    |> Option.map (fun state -> { astate with state })

  let sat_check (astate : t) (v : Expr.t) : bool =
    State.sat_check astate.state v

  let sat_check_f (astate : t) (fs : Expr.t list) : SVal.SESubst.t option =
    State.sat_check_f astate.state fs

  let assert_a (astate : t) (fs : Expr.t list) : bool =
    State.assert_a astate.state fs

  let assert_with_model (astate : t) fs =
    State.assert_with_model astate.state fs

  let equals (astate : t) (v1 : Expr.t) (v2 : Expr.t) : bool =
    State.equals astate.state v1 v2

  let get_type (astate : t) (v : Expr.t) : Type.t option =
    State.get_type astate.state v

  let copy (astate : t) : t =
    let { state; preds; wands; pred_defs } = astate in
    {
      state = State.copy state;
      preds = Preds.copy preds;
      wands = Wands.copy wands;
      pred_defs;
    }

  let simplify_val (astate : t) (v : Expr.t) : Expr.t =
    State.simplify_val astate.state v

  let pp fmt (astate : t) : unit =
    let { state; preds; wands; _ } = astate in
    Fmt.pf fmt "%a@\n@[<v 2>PREDICATES:@\n%a@]@\n@[<v 2>WANDS:@\n%a@]@\n"
      State.pp state Preds.pp preds Wands.pp wands

  let pp_by_need pvars lvars locs fmt astate : unit =
    let { state; preds; wands; _ } = astate in
    (* TODO: Pred printing by need *)
    Fmt.pf fmt "%a@\n@[<v 2>PREDICATES:@\n%a@]@\n@[<v 2>WANDS:@\n%a@]@\n"
      (State.pp_by_need pvars lvars locs)
      state Preds.pp preds Wands.pp wands

  let add_spec_vars (astate : t) (vs : Var.Set.t) : t =
    let state = State.add_spec_vars astate.state vs in
    { astate with state }

  let push_call_pins (astate : t) pins : t =
    { astate with state = State.push_call_pins astate.state pins }

  let pop_call_pins (astate : t) : t =
    { astate with state = State.pop_call_pins astate.state }

  let get_spec_vars (astate : t) : Var.Set.t = State.get_spec_vars astate.state

  let get_lvars (astate : t) : Var.Set.t =
    let { state; preds; wands; _ } = astate in
    State.get_lvars state
    |> SS.union (Preds.get_lvars preds)
    |> SS.union (Wands.get_lvars wands)

  let to_assertions ?(to_keep : SS.t option) (astate : t) : Asrt.t =
    let { state; preds; wands; pred_defs; _ } = astate in
    let s_asrts = State.to_assertions ?to_keep state in
    let split_ins_outs name args =
      let pred = (MP.get_pred_def pred_defs name).pred in
      (Pred.in_args pred args, Pred.out_args pred args)
    in
    let p_asrts = Preds.to_assertions ~split_ins_outs preds in
    let w_asrts = Wands.to_assertions wands in
    List.sort Asrt.compare (p_asrts @ s_asrts @ w_asrts)

  let substitution_in_place ?(subst_all = false) (subst : st) (astate : t) :
      t list =
    let { state; preds; wands; pred_defs } = astate in
    Preds.substitution_in_place subst preds;
    Wands.substitution_in_place subst wands;
    List.map
      (fun state ->
        { state; preds = Preds.copy preds; wands = Wands.copy wands; pred_defs })
      (State.substitution_in_place ~subst_all subst state)

  let update_store (state : t) (x : string option) (v : Expr.t) : t =
    match x with
    | None -> state
    | Some x ->
        let store = get_store state in
        let _ = SStore.put store x v in
        let state' = set_store state store in
        state'

  (* FIXME: This needs to change -> we need to return a matching ret type, so we can
      compose with bi-abduction at the spec level *)
  let rec run_spec_aux
      ?(more_specs = [])
      ?(existential_bindings : (string * vt) list = [])
      (name : string)
      (params : string list)
      (mp : MP.t)
      (x : string option)
      (args : vt list)
      (astate : t) : (t * Flag.t, SMatcher.err_t) Res_list.t =
    let open Res_list.Syntax in
    let open Syntaxes.List in
    let audit =
      try if name = "AP_push" &&
         Sys.getenv_opt "GILLIAN_SUMMARY_ACTIVATION_PROFILE" = Some "1" &&
         (match List.rev args with
          | (Expr.LVar value | Expr.PVar value) :: _ ->
              Type_env.get (State.get_typ_env astate.state) value = Some Type.Utf16Type
          | Expr.Lit (Literal.Utf16String _) :: _ -> true
          | _ -> false) then (
        incr summary_audit_calls;
        Some (!summary_audit_calls, ref 0))
      else None
      with _ -> None
    in
    summary_activation audit 0 "entry" astate;
    L.verbose (fun m ->
        m "INSIDE RUN spec of %s (%d more) with the following MP:@\n%a@\n" name
          (List.length more_specs) MP.pp mp);
    let old_store = get_store astate in
    let** new_store =
      try SStore.init (List.combine params args) |> Res_list.return
      with Invalid_argument _ ->
        let msg =
          Fmt.str
            "Running spec of %s which takes %i parameters with the following \
             %i arguments : %a"
            name (List.length params) (List.length args) (Fmt.Dump.list Expr.pp)
            args
        in
        Res_list.error_with (StateErr.EOther msg)
    in

    let astate' = set_store astate new_store in
    let existential_bindings =
      List.map (fun (x, v) -> (Expr.LVar x, v)) existential_bindings
    in
    let store_bindings = SStore.bindings new_store in
    let store_bindings =
      List.map (fun (x, v) -> (Expr.PVar x, v)) store_bindings
    in
    let subst = SVal.SESubst.init (existential_bindings @ store_bindings) in

    L.verbose (fun m ->
        m "About to use the spec of %s with the following MP:@\n%a@\n" name
          MP.pp mp);

    lemma_stage name "pre";
    let res = SMatcher.match_ astate' subst mp (FunctionCall name) in
    if List.exists Result.is_error res then
      L.normal (fun m ->
          m "WARNING: Failed to match against the precondition of procedure %s"
            name);
    let** frame_state, subst, posts = res in
    let audit_branch = match audit with
      | None -> 0
      | Some (_, next) -> incr next; !next
    in
    summary_activation audit audit_branch "frame" frame_state;

    let fl, posts =
      match posts with
      | Some p -> p
      | None -> Fmt.kstr L.fail "Spec of %s has no postcondition" name
    in

    let** frame_state, frame_store =
      match more_specs with
      | [] -> Res_list.return (frame_state, old_store)
      | (name, params, mp, x, args, existential_bindings) :: more_specs ->
          let frame_state = set_store frame_state (SStore.copy old_store) in
          let++ frame_state, _ =
            run_spec_aux ~more_specs ?existential_bindings name params mp x args
              frame_state
          in
          let frame_store = get_store frame_state in
          let frame_state = set_store frame_state (SStore.copy new_store) in
          (frame_state, frame_store)
    in

    (* OK FOR DELAY ENTAILMENT *)
    lemma_stage name "post";
    let* final_state = SMatcher.produce_posts frame_state subst posts in
    if name = "S05CopyAppendCell" then
      lifecycle "apply-post-produced" final_state (fun () -> SVal.SESubst.to_yojson subst);

    let final_store = get_store final_state in
    let v_ret = SStore.get final_store Names.return_variable in
    let final_state = set_store final_state (SStore.copy frame_store) in
    let v_ret = Option.value ~default:(Lit Undefined) v_ret in
    let final_state = update_store final_state x v_ret in
    lemma_stage name "spec-simplify";
    let _, final_states = simplify ~matching:true final_state in
    final_states
    |> List.filter_map @@ fun final_state ->
       if name = "S05CopyAppendCell" then
         lifecycle "apply-post-simplified" final_state (fun () -> `Null);
       lemma_stage name "concrete-unfold";
       match SMatcher.unfold_concrete_preds final_state with
       | Some (_, with_unfolded_concrete) ->
           summary_activation audit audit_branch "return" with_unfolded_concrete;
           if name = "S05CopyAppendCell" then
             lifecycle "apply-post-concrete-unfold" with_unfolded_concrete (fun () -> `Null);
           Some (Ok (with_unfolded_concrete, fl))
       | None ->
           L.verbose (fun m -> m "WARNING: late unsat");
           None

  let fresh_subst (xs : SS.t) : SVal.SESubst.t =
    let xs = SS.elements xs in
    let bindings =
      List.map (fun x -> (Expr.LVar x, Expr.LVar (LVar.alloc ()))) xs
    in
    SVal.SESubst.init bindings

  let make_id_subst (a : Asrt.t) : SVal.SESubst.t =
    let lvars = Asrt.lvars a in
    let alocs = Asrt.alocs a in
    let lvars_subst =
      List.map (fun x -> (Expr.LVar x, Expr.LVar x)) (SS.elements lvars)
    in
    let alocs_subst =
      List.map (fun x -> (Expr.ALoc x, Expr.ALoc x)) (SS.elements alocs)
    in
    let subst_lst = lvars_subst @ alocs_subst in
    SVal.SESubst.init subst_lst

  let clear_resource (astate : t) =
    let { state; preds; wands = _; pred_defs } = astate in
    let state = State.clear_resource state in
    let preds_list = Preds.to_list preds in
    List.iter
      (fun (name, vs) ->
        let pred_def = Hashtbl.find pred_defs name in
        if not pred_def.pred.pred_pure then
          let _ =
            Preds.pop preds (fun (name', vs') -> name' = name && vs' = vs)
          in
          ())
      preds_list;
    { state; preds; wands = Wands.init []; pred_defs }

  let consume ~(prog : 'a MP.prog) astate (a : Asrt.t) binders =
    if not (List.for_all Names.is_lvar_name binders) then
      failwith "Binding of pure variables in *-assert.";
    let store = State.get_store astate.state in
    let pvars_store = SStore.domain store in
    let pvars_a = Asrt.pvars a in
    let pvars_diff = SS.diff pvars_a pvars_store in
    (if not (SS.is_empty pvars_diff) then
       let pvars_errs : err_t list =
         List.map (fun pvar : err_t -> EVar pvar) (SS.elements pvars_diff)
       in
       raise (Internal_State_Error (pvars_errs, astate)));
    let store_subst = SStore.to_ssubst store in
    let a = SVal.SESubst.substitute_asrt store_subst ~partial:true a in
    (* let known_vars   = SS.diff (SS.filter is_spec_var_name (Asrt.lvars a)) (SS.of_list binders) in *)
    let state_lvars = State.get_lvars astate.state in
    let known_lvars =
      SS.elements
        (SS.diff (SS.inter state_lvars (Asrt.lvars a)) (SS.of_list binders))
    in
    let known_lvars = List.map (fun x -> Expr.LVar x) known_lvars in
    let asrt_alocs =
      List.map (fun x -> Expr.ALoc x) (SS.elements (Asrt.alocs a))
    in
    let known_matchables = Expr.Set.of_list (known_lvars @ asrt_alocs) in

    let pred_ins =
      Hashtbl.fold
        (fun name (pred : Pred.t) pred_ins ->
          Hashtbl.add pred_ins name (Pred.ins_indexes pred);
          pred_ins)
        prog.prog.preds
        (Hashtbl.create Config.medium_tbl_size)
    in

    let mp =
      MP.init known_matchables Expr.Set.empty pred_ins [ (a, (None, None)) ]
    in
    let vars_to_forget = SS.inter state_lvars (SS.of_list binders) in
    if not (SS.is_empty vars_to_forget) then (
      let oblivion_subst = fresh_subst vars_to_forget in
      L.verbose (fun m ->
          m "Forget @[%a@] with subst: %a"
            Fmt.(iter ~sep:comma SS.iter string)
            vars_to_forget SVal.SESubst.pp oblivion_subst);

      (* TODO: THIS SUBST IN PLACE MUST NOT BRANCH *)
      let subst_in_place = substitution_in_place oblivion_subst astate in
      assert (List.length subst_in_place = 1);
      let astate = List.hd subst_in_place in

      L.verbose (fun m -> m "State after substitution:@\n@[%a@]\n" pp astate));
    let mp =
      match mp with
      | Error asrts ->
          raise (Preprocessing_Error [ (MPAssert (a, asrts), None) ])
      | Ok mp -> mp
    in
    let bindings =
      List.map
        (fun (e : Expr.t) ->
          let id =
            match e with
            | LVar _ | ALoc _ -> e
            | _ ->
                raise (Failure "Impossible: matchable not an lvar or an aloc")
          in
          (id, e))
        (Expr.Set.elements known_matchables)
    in
    (* let old_astate = copy astate in *)
    let subst = SVal.SESubst.init bindings in
    let open Syntaxes.List in
    let* matching_result = SMatcher.match_ astate subst mp LogicCommand in
    match matching_result with
    | Ok (new_state, subst', _) ->
        (* Successful matching *)
        let lbinders = List.map (fun x -> Expr.LVar x) binders in
        let new_bindings =
          List.map (fun e -> (e, SVal.SESubst.get subst' e)) lbinders
        in
        let success = List.for_all (fun (_, x_v) -> x_v <> None) new_bindings in
        if not success then
          raise (Failure "Assert failed - binders not captured");
        let additional_bindings =
          List.filter
            (fun (e, v) -> (not (List.mem e lbinders)) && not (Expr.equal e v))
            (SVal.SESubst.to_list subst')
        in
        let new_bindings =
          List.map (fun (x, y) -> (x, Option.get y)) new_bindings
          @ additional_bindings
        in
        let new_bindings =
          List.map
            (fun (e, e_v) -> Asrt.Pure (BinOp (e, ValueEqual, e_v)))
            new_bindings
        in
        let full_subst = make_id_subst a in
        let a_produce = new_bindings in
        let open Res_list.Syntax in
        let result =
          let** new_astate = SMatcher.produce new_state full_subst a_produce in
          let new_state' =
            State.add_spec_vars new_astate.state (SS.of_list binders)
          in
          let subst, new_states =
            State.simplify ~kill_new_lvars:true new_state'
          in
          let () = Preds.substitution_in_place subst new_astate.preds in
          let () = Wands.substitution_in_place subst new_astate.wands in
          let+ new_state = new_states in
          Ok (copy_with_state new_astate new_state)
        in
        Res_list.map_error
          (fun _ ->
            let msg =
              Fmt.str
                "Assert failed with argument %a. unable to produce variable \
                 bindings."
                Asrt.pp a
            in
            StateErr.EOther msg)
          result
    | Error err ->
        let fail_pfs : Expr.t = State.get_failing_constraint err in

        let failing_model = State.sat_check_f astate.state [ fail_pfs ] in
        let msg = matching_failure_message a err failing_model in
        L.print_to_all msg;
        Res_list.error_with (StateErr.EPure fail_pfs)

  let produce astate a =
    let store = State.get_store astate.state in
    let pvars_store = SStore.domain store in
    let pvars_a = Asrt.pvars a in
    let pvars_diff = SS.diff pvars_a pvars_store in
    (if not (SS.is_empty pvars_diff) then
       let pvars_errs : err_t list =
         List.map (fun pvar : err_t -> EVar pvar) (SS.elements pvars_diff)
       in
       raise (Internal_State_Error (pvars_errs, astate)));
    let store_subst = SStore.to_ssubst store in
    let a = SVal.SESubst.substitute_asrt store_subst ~partial:true a in
    let open Syntaxes.List in
    let open Res_list.Syntax in
    let full_subst = make_id_subst a in
    let** new_astate = SMatcher.produce astate full_subst a in
    let subst, new_states =
      State.simplify ~kill_new_lvars:true new_astate.state
    in
    let () = Preds.substitution_in_place subst new_astate.preds in
    let () = Wands.substitution_in_place subst new_astate.wands in
    let+ new_state = new_states in
    Ok (copy_with_state new_astate new_state)

  let match_invariant
      (prog : 'a MP.prog)
      (revisited : bool)
      (astate : t)
      (a : Asrt.t)
      (binders : string list)
      ~(measure : (Expr.t * (Type.t * Expr.t) option) option) :
      (t * t * (Type.t * Expr.t) option, err_t) Res_list.t =
    let store = State.get_store astate.state in
    let pvars_store = SStore.domain store in
    let pvars_a = Asrt.pvars a in
    let required_pvars =
      if !Config.Verification.total then
        SS.union pvars_a
          (SS.of_list
             (List.filter (fun x -> not (Names.is_lvar_name x)) binders))
      else pvars_a
    in
    let pvars_diff = SS.diff required_pvars pvars_store in
    L.verbose (fun m -> m "%s" (String.concat ", " (SS.elements pvars_diff)));
    (if not (SS.is_empty pvars_diff) then
       let pvars_errs : err_t list =
         List.map (fun pvar : err_t -> EVar pvar) (SS.elements pvars_diff)
       in
       raise (Internal_State_Error (pvars_errs, astate)));
    let lvar_binders, pvar_binders =
      List.partition Names.is_lvar_name binders
    in
    let known_pvars = List.map Expr.from_var_name (SS.elements pvars_a) in
    let state_lvars = State.get_lvars astate.state in
    let known_lvars =
      SS.elements
        (SS.diff
           (SS.inter state_lvars (Asrt.lvars a))
           (SS.of_list lvar_binders))
    in
    let known_lvars = List.map (fun x -> Expr.LVar x) known_lvars in
    let asrt_alocs =
      List.map (fun x -> Expr.ALoc x) (SS.elements (Asrt.alocs a))
    in
    let known_matchables =
      Expr.Set.of_list (known_pvars @ known_lvars @ asrt_alocs)
    in
    let pred_ins =
      Hashtbl.fold
        (fun name (pred : Pred.t) pred_ins ->
          Hashtbl.add pred_ins name (Pred.ins_indexes pred);
          pred_ins)
        prog.prog.preds
        (Hashtbl.create Config.medium_tbl_size)
    in
    let mp =
      (* FIXME: UNDERSTAND IF THE OX SHOULD BE [] *)
      MP.init known_matchables Expr.Set.empty pred_ins [ (a, (None, None)) ]
    in
    (* This will not do anything in the original pass,
       but will do precisely what is needed in the re-establishment *)
    let vars_to_forget = SS.inter state_lvars (SS.of_list lvar_binders) in
    let astate =
      if vars_to_forget <> SS.empty then (
        let oblivion_subst = fresh_subst vars_to_forget in
        L.verbose (fun m ->
            m "Forget @[%a@] with subst: %a"
              Fmt.(iter ~sep:comma SS.iter string)
              vars_to_forget SVal.SESubst.pp oblivion_subst);

        (* TODO: THIS SUBST IN PLACE MUST NOT BRANCH *)
        let subst_in_place =
          substitution_in_place ~subst_all:true oblivion_subst astate
        in
        assert (List.length subst_in_place = 1);
        let astate = List.hd subst_in_place in

        L.verbose (fun m -> m "State after substitution:@\n@[%a@]\n" pp astate);
        astate)
      else astate
    in
    let mp =
      match mp with
      | Error asrts ->
          raise (Preprocessing_Error [ (MPAssert (a, asrts), None) ])
      | Ok mp -> mp
    in
    let bindings =
      List.map
        (fun (e : Expr.t) ->
          let binding =
            match e with
            | PVar x -> SStore.get (State.get_store astate.state) x
            | LVar _ | ALoc _ -> Some e
            | _ ->
                raise
                  (Failure
                     "Impossible: matchable not a pvar or an lvar or an aloc")
          in
          (e, Option.get binding))
        (Expr.Set.elements known_matchables)
    in
    let subst = SVal.SESubst.init bindings in
    let open Res_list.Syntax in
    let open Syntaxes.List in
    let** new_state, subst', _ =
      L.verbose (fun m -> m "State before matching:@\n@[%a@]\n" pp astate);
      let+ result = SMatcher.match_ astate subst mp Invariant in
      match result with
      | Ok state -> Ok state
      | Error err ->
          let fail_pfs : Expr.t = State.get_failing_constraint err in
          let failing_model = State.sat_check_f astate.state [ fail_pfs ] in
          let () =
            L.print_to_all
              (Format.asprintf
                 "MATCH INVARIANT FAILURE: with argument @[<h>%a@]. matching \
                  failed.@\n\
                  @[<v 2>Errors:@\n\
                  %a.@]@\n\
                  @[<v 2>Failing Model:@\n\
                  %a@]@\n"
                 Asrt.pp a State.pp_err err
                 Fmt.(option ~none:(any "CANNOT CREATE MODEL") SVal.SESubst.pp)
                 failing_model)
          in
          Error err
    in
    (* Bind the measure to the current heap/local values learned by matching.
       The old logical binder names still describe the preceding iteration. *)
    (match measure with
    | Some (variant, Some (typ, entry)) ->
        let rank = SVal.SESubst.subst_in_expr subst' ~partial:true variant in
        Totality.check_proof_expression ~context:"Loop revisit variant"
          ~evaluate:(State.eval_expr new_state.state)
          ~assertion:(fun condition ->
            State.assert_a new_state.state [ condition ])
          rank;
        let rank = State.eval_expr new_state.state rank in
        if
          State.get_type new_state.state rank <> Some typ
          || not
               (State.assert_a new_state.state
                  [
                    Totality.natural_rank typ rank;
                    Totality.rank_decreases typ rank entry;
                  ])
        then
          raise
            (Gillian_result.Exc.analysis_failure
               "Loop variant is not a strictly smaller natural integer")
    | _ -> ());
    (* Successful matching *)
    (* TODO: Should the frame state have the subst produced? *)
    let frame_state = copy new_state in
    let frame_state = set_store frame_state (SStore.init []) in

    let lbinders = List.map (fun x -> Expr.LVar x) lvar_binders in
    let new_bindings =
      List.map (fun e -> (e, SVal.SESubst.get subst' e)) lbinders
    in
    let success = List.for_all (fun (_, x_v) -> x_v <> None) new_bindings in
    if not success then
      raise (Failure "MATCH INVARIANT FAILURE: binders not captured")
    else if revisited then
      (* Preservation and descent were checked on every matched branch above.
         The interpreter cuts this path; no abstract continuation is needed. *)
      Res_list.return (frame_state, new_state, None)
    else
      let new_bindings =
        List.map (fun (x, x_v) -> (x, Option.get x_v)) new_bindings
      in
      let bindings =
        List.filter
          (fun (e, v) -> (not (List.mem e lbinders)) && not (Expr.equal e v))
          (SVal.SESubst.to_list subst')
      in
      L.verbose (fun fmt ->
          fmt "Additional bindings: %a"
            Fmt.(
              brackets
                (list ~sep:semi (parens (pair ~sep:comma Expr.pp Expr.pp))))
            bindings);
      let known_pvars =
        SS.elements (SS.diff pvars_a (SS.of_list pvar_binders))
      in
      let bindings =
        (if revisited then new_bindings @ bindings else bindings)
        |> List.filter (fun (x, _) ->
               match x with
               | Expr.PVar x when List.mem x pvar_binders -> false
               | UnOp (LstLen, _) -> false
               | _ -> true)
        |> List.map (fun (e, e_v) -> Asrt.Pure (BinOp (e, ValueEqual, e_v)))
      in
      let subst_bindings = make_id_subst bindings in
      let pvar_subst_list_known =
        List.map
          (fun x ->
            ( Expr.PVar x,
              Option.get (SStore.get (State.get_store astate.state) x) ))
          known_pvars
      in
      let pvar_subst_list_bound =
        List.map
          (fun x -> (Expr.PVar x, Expr.LVar (LVar.alloc ())))
          pvar_binders
      in
      let full_subst = make_id_subst a in
      let pvar_subst_list = pvar_subst_list_known @ pvar_subst_list_bound in
      let pvar_subst = SVal.SESubst.init pvar_subst_list in
      let _ = SVal.SESubst.merge_left full_subst subst_bindings in
      let _ = SVal.SESubst.merge_left full_subst pvar_subst in
      L.verbose (fun fmt -> fmt "Invariant v1: %a" Asrt.pp a);
      let a_substed =
        Reduction.reduce_assertion
          (SVal.SESubst.substitute_asrt subst_bindings ~partial:true a)
      in
      L.verbose (fun fmt -> fmt "Invariant v2: %a" Asrt.pp a_substed);
      let a_produce = Reduction.reduce_assertion (bindings @ a_substed) in
      L.verbose (fun fmt -> fmt "Invariant v3: %a" Asrt.pp a_produce);
      (* Overlapping resources survive consumption in the frame. Retain their
         identities while abstracting the invariant too: unfolding an opaque
         predicate must reuse shared outputs, not create fresh locations that
         contradict the saved frame on exit. Exclusive resources stay framed. *)
      let shared =
        to_assertions frame_state
        |> List.filter (function
             | Asrt.CorePred (name, _, _) -> State.is_overlapping_asrt name
             | _ -> false)
      in
      let shared_subst = make_id_subst shared in
      (* Create empty state *)
      let invariant_state : t = clear_resource new_state in
      let invariant_state =
        add_spec_vars invariant_state (Asrt.alocs (to_assertions frame_state))
      in
      let () =
        List.iter
          (fun (x, v) ->
            let x =
              match x with
              | Expr.PVar x -> x
              | _ -> failwith "Impossible"
            in
            SStore.put store x v)
          pvar_subst_list
      in
      let invariant_state = set_store invariant_state store in
      let** invariant_state =
        SMatcher.produce invariant_state shared_subst shared
      in
      let* res = SMatcher.produce invariant_state full_subst a_produce in
      match res with
      | Ok new_astate ->
          let new_state' =
            State.add_spec_vars new_astate.state (SS.of_list lvar_binders)
          in
          let invariant_state = { new_astate with state = new_state' } in
          let _, invariant_states =
            simplify ~kill_new_lvars:true invariant_state
          in
          let+ invariant_state = invariant_states in
          let invariant_state, rank =
            match measure with
            | Some (variant, None) ->
                let state = invariant_state.state in
                Totality.check_proof_expression ~context:"Loop entry variant"
                  ~evaluate:(State.eval_expr state)
                  ~assertion:(fun condition ->
                    State.assert_a state [ condition ])
                  variant;
                let rank = State.eval_expr state variant in
                let typ =
                  Option.value ~default:Type.UndefinedType
                    (State.get_type state rank)
                in
                if not (State.assert_a state [ Totality.natural_rank typ rank ])
                then
                  raise
                    (Gillian_result.Exc.analysis_failure
                       "Loop entry variant is not a natural integer");
                let name = LVar.alloc () in
                let entry = Expr.LVar name in
                let state = State.add_spec_vars state (SS.singleton name) in
                let state =
                  match State.assume_t state entry typ with
                  | Some state -> state
                  | None ->
                      Totality.unsupported
                        "could not type captured loop measure."
                in
                let state =
                  match
                    State.assume_a state
                      [ Expr.BinOp (entry, ValueEqual, rank) ]
                  with
                  | Some state -> state
                  | None ->
                      Totality.unsupported
                        "could not capture loop entry measure."
                in
                ({ invariant_state with state }, Some (typ, entry))
            | _ -> (invariant_state, None)
          in
          Ok (copy frame_state, invariant_state, rank)
      | Error e ->
          let msg =
            Fmt.str
              "MATCH INVARIANT FAILURE: %a\n\
               unable to produce variable bindings: %a."
              Asrt.pp a pp_err_t e
          in
          L.print_to_all msg;
          Res_list.error_with e

  let frame_on (astate : t) (iframes : (string * t) list) (ids : string list) :
      (t, err_t) Res_list.t =
    let rec get_relevant_frames iframes ids =
      match (iframes, ids) with
      | [], _ | _, [] -> []
      | (id, frame) :: ar, id' :: br ->
          if String.equal id id' then (id, frame) :: get_relevant_frames ar br
          else L.fail "Framing: Malformed loop identifiers."
    in
    let open Syntaxes.List in
    let open Res_list.Syntax in
    let frames = get_relevant_frames iframes ids in
    List.fold_left
      (fun astates (id, frame) ->
        let** astate = astates in
        let** astate =
          let frame_asrt = to_assertions frame in
          let full_subst = make_id_subst frame_asrt in
          let+ produced = SMatcher.produce astate full_subst frame_asrt in
          match produced with
          | Error err ->
              L.print_to_all
                (Fmt.str "Unable to produce frame for loop %s, because of :\n%a"
                   id pp_err_t err);
              Error err
          | Ok succ -> Ok succ
        in
        let _, states = simplify ~kill_new_lvars:true astate in
        List.map Result.ok states)
      (Res_list.return astate) frames

  (* An output witness must not constrain the incoming proof state, including
     inputs that simplification removed and pins from suspended callers. *)
  let check_binders kind state_lvars binders =
    let targets = SS.of_list binders in
    if List.length binders <> SS.cardinal targets then
      Totality.unsupported ("duplicate " ^ kind ^ " binders.");
    if not (SS.is_empty (SS.inter state_lvars targets)) then
      Totality.unsupported (kind ^ " binders must be fresh.")

  let proof_names state = SS.union (get_lvars state) (get_spec_vars state)

  (** Evaluation of logic commands

      @param prog GIL program
      @param lcmd Logic command to be evaluated
      @param state Current state
      @param preds Current predicate set
      @return List of states/predicate sets resulting from the evaluation *)
  let evaluate_slcmd_impl (prog : 'a MP.prog) (lcmd : SLCmd.t) (astate : t) :
      (t, err_t) Res_list.t =
    let prune_known_false = !Config.Verification.total
      && not !Config.under_approximation
      && Option.is_some prog.totality && Option.is_none prog.lemma_induction
      && (match lcmd with Unfold (_, _, _, false) -> true | _ -> false) in
    Owned_prefix_lifecycle.scope "logic-command" ~state:astate
      (fun () -> Cmd.to_yojson (fun (_ : unit) -> `Null) (Cmd.Logic (LCmd.SL lcmd))) @@ fun () ->
    let eval_expr e =
      try State.eval_expr astate.state e
      with State.Internal_State_Error (errs, _) ->
        raise (Internal_State_Error (errs, astate))
    in
    let eval_proof_expr context e =
      (* Check the original term against the incoming state, before reduction
         or predicate matching can erase it or supply its missing domain. *)
      Totality.check_proof_expression ~context ~evaluate:eval_expr
        ~assertion:(fun condition -> assert_a astate [ condition ])
        e;
      eval_expr e
    in
    let open Res_list.Syntax in
    let** resulting_astate =
      match lcmd with
      | SymbExec -> failwith "Impossible: Untreated SymbExec"
      | Fold (pname, les, fold_info) ->
          let audit =
            try if !summary_audit_calls > 0 && !summary_audit_events <= 64 &&
              Sys.getenv_opt "GILLIAN_SUMMARY_ACTIVATION_PROFILE" = Some "1" &&
              (pname = "S05CopyStringBox" || pname = "S05CompactFreshStep")
            then Some (0, ref 0) else None with _ -> None
          in
          let vs = List.map (eval_proof_expr "Fold argument") les in
          let pred = MP.get_pred_def prog.preds pname in
          let () = try match audit with
            | None -> ()
            | Some _ when pname = "S05CopyStringBox" ->
                summary_activation audit 0 "box-entry" astate
            | Some _ ->
                (* Syntactic value/path/S/M comparison only. Derive the
                   expected tuple from the existing definition, never reduce
                   an expression, allocate a witness or query the solver. *)
                let tuple_mask = try
                  let tuples = List.concat_map (fun (_, body) ->
                    List.filter_map (function
                      | Asrt.CorePred (name, [v; p; s; m], _)
                        when Asrt.as_user_pred_name name = Some "S05CopyLeafActivation" ->
                          Some [v; p; s; m]
                      | _ -> None) body) pred.pred.pred_definitions in
                  let held = List.filter (fun (name, _) ->
                    name = "S05CopyLeafActivation") (Preds.to_list astate.preds) in
                  match tuples, held with
                  | [expected], [(_, [v; p; s; m; _; _])] ->
                      let bindings = List.map2 (fun (name, _) value ->
                        (Expr.PVar name, value)) pred.pred.pred_params vs in
                      let subst = SVal.SESubst.init bindings in
                      let expected = List.map (fun e ->
                        Option.get (SVal.SESubst.subst_in_expr_opt subst e)) expected in
                      snd (List.fold_left2 (fun (bit, mask) actual wanted ->
                        (bit lsl 1, if Expr.equal actual wanted then mask lor bit else mask))
                        (1, 0) [v; p; s; m] expected)
                  | _ -> -1
                with _ -> -1 in
                summary_activation ~tuple_mask audit 0 "fresh-entry" astate
            with _ -> ()
          in
          let additional_bindings =
            Option.fold
              ~some:(fun (_, bindings) ->
                List.map
                  (fun (x, e) ->
                    (Expr.LVar x, eval_proof_expr "Fold binding" e))
                  bindings)
              ~none:[] fold_info
          in
          let result = SMatcher.fold ~additional_bindings ~match_kind:LogicCommand
            ~state:astate pred vs
          in
          let () = try match audit with
            | None -> ()
            | Some _ -> List.iter (function
                | Ok state -> summary_activation audit 0
                    (if pname = "S05CopyStringBox" then "box-return" else "fresh-return") state
                | Error _ -> ()) result
            with _ -> ()
          in
          result
      | Unfold (pname, les, additional_bindings, b) ->
          (if !Config.Verification.total then
             Option.iter
               (fun bindings ->
                 check_binders "unfold" (proof_names astate) (List.map fst bindings))
               additional_bindings);
          (* Unfolding predicate with name [pname] and arguments [les].
             [additional_bindings] is the set set of additional bindings that may be learned when unfolding,
             and [b] says if the predicate should be unfolded entirely (up to 10 times, otherwise failure) *)
          (* 1) We retrieve the definition of the predicate to unfold and make sure
             it is not abstract and hence can be unfolded. *)
          let pred = MP.get_pred_def prog.preds pname in
          if pred.pred.pred_abstract then
            Fmt.failwith "Impossible: Unfold of abstract predicate %s" pname;
          (* 2) We evaluate the arguments, filter to keep only the in-parameters
             (which are sufficient to trigger the unfold) *)
          let vs = List.map (eval_proof_expr "Unfold argument") les in
          let vs_ins = Pred.in_args pred.pred vs in
          let vs = List.map Option.some vs in
          (* FIXME: make sure correct number of params *)
          (* 3) We consume the predicate from the state. *)
          let cons_res = SMatcher.consume_pred astate pname vs in
          let () =
            match (cons_res, !Config.under_approximation) with
            | [], false ->
                Fmt.failwith
                  "HORROR - unfold vanished while consuming folded predicate: \
                   %a"
                  SLCmd.pp lcmd
            | _ -> ()
          in
          let** astate, vs' = cons_res in
          L.verbose (fun m ->
              m "@[<h>Returned values: %a@]" Fmt.(list ~sep:comma Expr.pp) vs');
          let vs = Pred.combine_ins_outs pred.pred vs_ins vs' in
          L.verbose (fun m ->
              m "@[<h>LCMD Unfold about to happen with rec %b info: %a@]" b
                SLCmd.pp_unfold_info additional_bindings);
          if b then SMatcher.rec_unfold astate pname vs
          else (
            L.verbose (fun m ->
                m "@[<h>Values: %a@]" Fmt.(list ~sep:comma Expr.pp) vs);
            (* Opt-in infeasible-unfold tracking, limited to explicit
               nonrecursive unfolds in nonrecursive total lemma proofs:
               total mode, no under-approximation, no totality context and
               no lemma induction. Typed EInfeasibleUnfold errors are
               preserved to the final collector by the Res_list bind. *)
            let track_infeasible =
              !Config.Verification.total
              && (not !Config.under_approximation)
              && Option.is_none prog.totality
              && Option.is_none prog.lemma_induction
            in
            (* One-step explicit total-procedure unfolds prune proved-false
               definitions locally, never through the lemma error collector. *)
            let** _, state =
              SMatcher.unfold ~track_infeasible ~prune_known_false ?additional_bindings astate
                pname vs
            in
            let _, states =
              simplify ~kill_new_lvars:true ~matching:true state
            in
            if (track_infeasible || prune_known_false) && states = [] then
              Totality.unsupported
                "Unclassified state loss during explicit unfold PState \
                 simplification";
            Res_list.just_oks states)
      | Package { lhs; rhs } ->
          let++ astate =
            let res = SMatcher.package_wand astate { lhs; rhs } in
            L.verbose (fun m ->
                m "wand package returned %a"
                  (List_res.pp ~ok:pp ~err:pp_err_t)
                  res);
            Res_list.of_list_res res
          in
          Wands.extend astate.wands { lhs; rhs };
          astate
      | GUnfold pname ->
          let** astate = SMatcher.unfold_all astate pname in
          let _, astates = simplify ~kill_new_lvars:true astate in
          Res_list.just_oks astates
      | SepAssert (a, binders) -> (
          let logical_binders, outputs =
            List.partition Names.is_lvar_name binders
          in
          if outputs <> []
             && (Option.is_none prog.totality || not (List.for_all Names.is_pvar_name outputs))
          then
            failwith "Binding of pure variables in *-assert.";
          (* Total assertions are observations with fresh witnesses. Rebinding
             an existing logical name would also have to rename suspended
             callers/loop frames; keep that separate from this fragment. *)
          let state_lvars =
            if !Config.Verification.total then
              proof_names astate
            else State.get_lvars astate.state
          in
          if !Config.Verification.total then (
            check_binders "separation assertion" state_lvars binders;
            if
              List.exists
                (function
                  | Asrt.Wand _ -> true
                  | _ -> false)
                a
            then Totality.unsupported "separation assertions with magic wands.");
          (* Totality checks that these slots occur only in proof commands in
             the current procedure. Match into fresh witnesses before
             restoring the assertion and saving the observed values. *)
          let output_bindings =
            List.map (fun name -> (name, LVar.alloc ())) outputs
          in
          let a =
            if output_bindings = [] then a
            else
              let subst =
                output_bindings
                |> List.map (fun (slot, witness) -> (Expr.PVar slot, Expr.LVar witness))
                |> SVal.SESubst.init
              in
              SVal.SESubst.substitute_asrt subst ~partial:true a
          in
          let binders = logical_binders @ List.map snd output_bindings in
          let store = State.get_store astate.state in
          let pvars_store = SStore.domain store in
          let pvars_a = Asrt.pvars a in
          let pvars_diff = SS.diff pvars_a pvars_store in
          L.verbose (fun m ->
              m "%s" (String.concat ", " (SS.elements pvars_diff)));
          (if not (SS.is_empty pvars_diff) then
             let pvars_errs : err_t list =
               List.map (fun pvar : err_t -> EVar pvar) (SS.elements pvars_diff)
             in
             raise (Internal_State_Error (pvars_errs, astate)));
          let store_subst = SStore.to_ssubst store in
          let a = SVal.SESubst.substitute_asrt store_subst ~partial:true a in
          (* let known_vars   = SS.diff (SS.filter is_spec_var_name (Asrt.lvars a)) (SS.of_list binders) in *)
          let known_lvars =
            SS.elements
              (SS.diff
                 (SS.inter state_lvars (Asrt.lvars a))
                 (SS.of_list binders))
          in
          let known_lvars = List.map (fun x -> Expr.LVar x) known_lvars in
          let asrt_alocs =
            List.map (fun x -> Expr.ALoc x) (SS.elements (Asrt.alocs a))
          in
          let known_matchables = Expr.Set.of_list (known_lvars @ asrt_alocs) in

          let pred_ins =
            Hashtbl.fold
              (fun name (pred : Pred.t) pred_ins ->
                Hashtbl.add pred_ins name (Pred.ins_indexes pred);
                pred_ins)
              prog.prog.preds
              (Hashtbl.create Config.medium_tbl_size)
          in

          let mp =
            MP.init known_matchables Expr.Set.empty pred_ins
              [ (a, (None, None)) ]
          in
          let vars_to_forget = SS.inter state_lvars (SS.of_list binders) in
          if not (SS.is_empty vars_to_forget) then (
            let oblivion_subst = fresh_subst vars_to_forget in
            L.verbose (fun m ->
                m "Forget @[%a@] with subst: %a"
                  Fmt.(iter ~sep:comma SS.iter string)
                  vars_to_forget SVal.SESubst.pp oblivion_subst);

            (* TODO: THIS SUBST IN PLACE MUST NOT BRANCH *)
            let subst_in_place = substitution_in_place oblivion_subst astate in
            assert (List.length subst_in_place = 1);
            let astate = List.hd subst_in_place in

            L.verbose (fun m ->
                m "State after substitution:@\n@[%a@]\n" pp astate));
          let mp =
            match mp with
            | Error asrts ->
                raise (Preprocessing_Error [ (MPAssert (a, asrts), None) ])
            | Ok mp -> mp
          in
          let bindings =
            List.map
              (fun (e : Expr.t) ->
                let id =
                  match e with
                  | LVar _ | ALoc _ -> e
                  | _ ->
                      raise
                        (Failure "Impossible: matchable not an lvar or an aloc")
                in
                (id, e))
              (Expr.Set.elements known_matchables)
          in
          (* let old_astate = copy astate in *)
          let subst = SVal.SESubst.init bindings in
          let open Syntaxes.List in
          let* matching_result = SMatcher.match_ astate subst mp LogicCommand in
          match matching_result with
          | Ok (new_state, subst', _) ->
              (* Successful matching *)
              let lbinders = List.map (fun x -> Expr.LVar x) binders in
              let new_bindings =
                List.map (fun e -> (e, SVal.SESubst.get subst' e)) lbinders
              in
              let success =
                List.for_all (fun (_, x_v) -> x_v <> None) new_bindings
              in
              if not success then
                if !Config.Verification.total then
                  Totality.unsupported
                    "separation assertion binder was not captured."
                else raise (Failure "Assert failed - binders not captured");
              let additional_bindings =
                List.filter
                  (fun (e, v) ->
                    (not (List.mem e lbinders)) && not (Expr.equal e v))
                  (SVal.SESubst.to_list subst')
              in
              let new_bindings =
                List.map (fun (x, y) -> (x, Option.get y)) new_bindings
                @ additional_bindings
              in
              let new_bindings =
                List.map
                  (fun (e, e_v) -> Asrt.Pure (BinOp (e, ValueEqual, e_v)))
                  new_bindings
              in
              let a_new_bindings = new_bindings in
              let subst_bindings = make_id_subst a_new_bindings in
              let full_subst = make_id_subst a in
              let _ = SVal.SESubst.merge_left full_subst subst_bindings in
              let a_substed =
                SVal.SESubst.substitute_asrt subst_bindings ~partial:true a
              in
              let a_produce = a_new_bindings @ a_substed in
              let result =
                let** new_astate =
                  SMatcher.produce new_state full_subst a_produce
                in
                let new_state' =
                  State.add_spec_vars new_astate.state (SS.of_list logical_binders)
                in
                let new_state' =
                  if output_bindings = [] then new_state'
                  else
                    let store = SStore.copy (State.get_store new_state') in
                    List.iter
                      (fun (slot, witness) ->
                        let value = Option.get (SVal.SESubst.get subst' (Expr.LVar witness)) in
                        SStore.put store slot value)
                      output_bindings;
                    State.set_store new_state' store
                in
                let subst, new_states =
                  State.simplify ~kill_new_lvars:true new_state'
                in
                let () = Preds.substitution_in_place subst new_astate.preds in
                let () = Wands.substitution_in_place subst new_astate.wands in
                let+ new_state = new_states in

                Ok (copy_with_state new_astate new_state)
              in
              (match result with
              | [] when !Config.Verification.total ->
                  Totality.unsupported
                    "separation assertion restoration produced no state."
              | _ -> ());
              Res_list.map_error
                (fun _ ->
                  let msg =
                    Fmt.str
                      "Assert failed with argument %a. unable to produce \
                       variable bindings."
                      Asrt.pp a
                  in
                  StateErr.EOther msg)
                result
          | Error err ->
              let fail_pfs : Expr.t = State.get_failing_constraint err in

              let failing_model = State.sat_check_f astate.state [ fail_pfs ] in
              let msg = matching_failure_message a err failing_model in
              L.print_to_all msg;
              Res_list.error_with (StateErr.EPure fail_pfs))
      | Consume (asrt, binders) -> consume ~prog astate asrt binders
      | Produce asrt -> produce astate asrt
      | ApplyLem (lname, args, binders) ->
          if
            !Config.Verification.total
            && (not (SS.mem lname prog.proved_lemmas))
            && not
                 (Option.fold ~none:false
                    ~some:(fun ctx -> ctx.ProofDependencies.name = lname)
                    prog.lemma_induction)
          then
            Totality.unsupported
              (lname ^ " has not passed every lemma proof case in this run.");
          ProofDependencies.check_lemma ~proved:prog.proved_lemmas
            ~induction:prog.lemma_induction prog.prog lname;
          if not (List.for_all Names.is_lvar_name binders) then
            failwith "Binding of pure variables in lemma application.";
          if !Config.Verification.total && binders <> [] then
            check_binders "lemma application" (proof_names astate) binders;
          let lemma =
            match MP.get_lemma prog lname with
            | Error _ -> Fmt.failwith "Lemma %s does not exist" lname
            | Ok lemma -> lemma
          in
          lemma_stage lname "args";
          let v_args : vt list =
            List.map
              (fun arg ->
                (* Validate before argument reduction can erase a partial term
                   from the subsequently instantiated induction measure. *)
                Totality.check_proof_expression ~context:"Lemma argument"
                  ~evaluate:eval_expr
                  ~assertion:(fun condition -> assert_a astate [ condition ])
                  arg;
                eval_expr arg)
              args
          in
          (* Check before consuming the precondition or producing any conclusion:
             the induction hypothesis is available only at smaller arguments. *)
          let** () =
            match prog.lemma_induction with
            | Some ctx when ctx.name = lname ->
                if List.length v_args <> List.length lemma.data.lemma_params
                then
                  Res_list.error_with
                    (StateErr.EOther "Lemma variant argument count mismatch")
                else
                  let rank =
                    ProofDependencies.instantiate_variant lemma.data v_args
                  in
                  Totality.check_proof_expression
                    ~context:"Lemma recursive variant" ~evaluate:eval_expr
                    ~assertion:(fun condition -> assert_a astate [ condition ])
                    rank;
                  if
                    get_type astate rank = Some Type.IntType
                    && assert_a astate
                         [
                           ProofDependencies.nonnegative rank;
                           ProofDependencies.decreases rank ctx.entry_rank;
                         ]
                  then (
                    Total_cases.use_induction prog.current_check;
                    Res_list.return ())
                  else
                    Res_list.error_with
                      (StateErr.EOther
                         (Fmt.str
                            "Lemma %s variant is not a strictly smaller \
                             natural integer: %a < %a"
                            lname Expr.pp rank Expr.pp ctx.entry_rank))
            | _ -> Res_list.return ()
          in
          (* Printf.printf "apply lemma. binders: %s. existentials: %s\n\n"
             (String.concat ", " binders) (String.concat ", " lemma.lemma.existentials); *)
          let existential_bindings =
            List.map2
              (fun x y -> (x, Expr.LVar y))
              lemma.data.lemma_existentials binders
          in
          (* Returned names must survive the simplification inside run_spec_aux;
             protecting them afterwards cannot restore an eliminated alias. *)
          let astate = add_spec_vars astate (Var.Set.of_list binders) in
          let** astate, _ =
            run_spec_aux ~existential_bindings lname lemma.data.lemma_params
              lemma.mp None v_args astate
          in
          lemma_stage lname "apply-simplify";
          let _, astates = simplify ~matching:true astate in
          if lname = "S05CopyAppendCell" && Owned_prefix_lifecycle.active () then List.iter (fun state ->
            lifecycle "apply-return" state (fun () -> `Null)) astates;
          Res_list.just_oks astates
      | Invariant _ ->
          raise
            (Failure "Invariant must be treated by the match_invariant function")
    in
    (match lcmd with ApplyLem (name, _, _) -> lemma_stage name "logic-simplify" | _ -> ());
    let _, astates = simplify resulting_astate in
    if prune_known_false && astates = [] then
      Totality.unsupported
        "Unclassified state loss during explicit unfold final PState simplification";
    if Owned_prefix_lifecycle.active () then
      List.iter (fun state -> lifecycle "logic-return" state (fun () -> `Null)) astates;
    (match lcmd with ApplyLem (name, _, _) -> lemma_stage name "return" | _ -> ());
    Res_list.just_oks astates

  let evaluate_slcmd prog lcmd astate =
    try evaluate_slcmd_impl prog lcmd astate with exn ->
      let backtrace = Printexc.get_raw_backtrace () in
      (* Only the command, after failure: never serialize the proof state. A
         diagnostic failure must not replace the original exception/backtrace. *)
      (try
         let command = Fmt.str "%a" SLCmd.pp lcmd in
         let command = String.sub command 0 (min 1024 (String.length command)) in
         let command = String.map (function '\n' | '\r' -> ' ' | c -> c) command in
         L.normal (fun m -> m "PROOF_COMMAND_FAILURE: %s" command)
       with _ -> ());
      Printexc.raise_with_backtrace exn backtrace

  (* A call's substitution belongs only to the named case. Unlabelled
     alternatives may use the very same names as post-only witnesses. *)
  let call_plan (spec : MP.spec) subst =
    match subst with
    | Some (label, bindings) when !Config.Verification.total ->
        let names = SS.of_list (List.map fst bindings) in
        if SS.cardinal names <> List.length bindings then
          Totality.unsupported "duplicate summary substitution bindings.";
        List.iter
          (fun (case : Spec.st) ->
            match case.ss_label with
            | Some (name, _) when String.equal name label ->
                let outside_pre = SS.diff names (Asrt.lvars (fst case.ss_pre)) in
                if List.exists
                     (fun (post, _) ->
                       not (SS.is_empty (SS.inter outside_pre (Asrt.lvars post))))
                     case.ss_posts
                then Totality.unsupported "summary substitution for a post-only witness."
            | _ -> ())
          spec.data.spec_sspecs;
        let rec select = function
          | MP.Choice (left, right) -> (
              match (select left, select right) with
              | Some l, Some r -> Some (MP.Choice (l, r))
              | None, other | other, None -> other)
          | MP.LabelStep ((name, declared), _) as plan
            when String.equal name label && SS.subset names declared ->
              Some plan
          | _ -> None
        in
        (match select spec.mp with
        | Some plan -> (plan, Some bindings)
        | None ->
            Totality.unsupported
              "summary substitution requires a matching label and declared witnesses.")
    | _ -> (spec.mp, Option.map snd subst)

  let run_spec
      (spec : MP.spec)
      (x : string)
      (args : vt list)
      (subst : (string * (string * vt) list) option)
      (astate : t) : (t * Flag.t, err_t) Res_list.t =
    let mp, existential_bindings = call_plan spec subst in
    run_spec_aux ?existential_bindings spec.data.spec_name
      (Spec.input_params spec.data) mp (Some x) args astate

  let run_par_spec specs astate =
    let specs =
      List.map
        (fun ((spec, x, args, subst) :
               MP.spec * string * vt list * (string * (string * vt) list) option)
           ->
          let mp, bindings = call_plan spec subst in
          (spec.data.spec_name, Spec.input_params spec.data, mp, Some x, args, bindings))
        specs
    in
    match specs with
    | [] -> Res_list.return (astate, Flag.Normal)
    | (a, b, c, d, e, f) :: more_specs ->
        run_spec_aux ~more_specs ?existential_bindings:f a b c d e astate

  (* Opt-in terminal POST errors only: no state dump or extra solver calls. *)
  let post_match_reports = ref 0

  let log_post_match_errors name results =
    if Sys.getenv_opt "GILLIAN_POSTCONDITION_DIAGNOSTIC" = Some name
       && !post_match_reports < 3 then (
      incr post_match_reports;
      let errors = List.filter_map (function Error err -> Some err | Ok _ -> None) results in
      let buffer = Buffer.create 256 in
      let remaining = ref 2048 in
      let exception Diagnostic_full in
      let write text offset length =
        let amount = min length !remaining in
        Buffer.add_substring buffer text offset amount;
        remaining := !remaining - amount;
        if amount < length then raise Diagnostic_full
      in
      let formatter = Format.make_formatter write (fun () -> ()) in
      let truncated =
        try
          Fmt.(list ~sep:(any "; ") State.pp_err) formatter errors;
          Format.pp_print_flush formatter ();
          false
        with
        | Diagnostic_full -> true
        | _ -> Buffer.clear buffer;
            Buffer.add_string buffer "diagnostic formatting unavailable";
            true
      in
      L.normal (fun m ->
          m "POSTCONDITION_MATCH_FAILURE target=%s report=%d/3 branches=%d errors=%d truncated=%b: %S"
            name !post_match_reports (List.length results) (List.length errors)
            truncated (Buffer.contents buffer)))

  let matches
      ?on_model
      (astate : t)
      (subst : st)
      (mp : MP.t)
      (match_type : Matcher.match_kind) : bool option =
    if !Config.under_approximation then
      failwith
        "WE CAN'T CHECK IF SOMETHING FULLY MATCHES IN UNDER-APPROXIMATION MODE";
    let matching_results = SMatcher.match_ ?on_model astate subst mp match_type in
    match matching_results with
    | [] ->
        let () =
          L.verbose (fun fmt -> fmt "PSTATE.matches: no matching outcomes")
        in
        None
    | _ ->
        let success = List.for_all Result.is_ok matching_results in
        let () =
          L.verbose (fun fmt -> fmt "PSTATE.matches: Success: %b" success)
        in
        (match match_type with
        | Postcondition name when not success -> log_post_match_errors name matching_results
        | _ -> ());
        Some success

  let unfolding_vals (astate : t) (fs : Expr.t list) : vt list =
    State.unfolding_vals astate.state fs

  let add_pred_defs (pred_defs : MP.preds_tbl_t) (astate : t) : t =
    { astate with pred_defs }

  let fresh_loc ?(loc : vt option) (astate : t) : vt =
    State.fresh_loc ?loc astate.state

  let clean_up ?keep:_ (astate : t) : unit = State.clean_up astate.state

  let produce (astate : t) (subst : st) (a : Asrt.t) : (t, err_t) Res_list.t =
    SMatcher.produce astate subst a

  let match_assertion (astate : t) (subst : st) (step : MP.step) =
    SMatcher.match_assertion astate subst step

  let produce_posts (astate : t) (subst : st) (asrts : Asrt.t list) : t list =
    SMatcher.produce_posts astate subst asrts

  let get_all_preds ?(keep : bool option) (sel : abs_t -> bool) (astate : t) :
      abs_t list =
    Preds.get_all ~maintain:(Option.value ~default:true keep) sel astate.preds

  let set_pred (astate : t) (pred : abs_t) : unit =
    let { preds; pred_defs; _ } = astate in
    let pred_name, _ = pred in
    let pure = (Hashtbl.find pred_defs pred_name).pred.pred_pure in
    Preds.extend ~pure preds pred

  let update_subst (astate : t) (subst : st) : unit =
    State.update_subst astate.state subst

  let execute_action (action : string) (astate : t) (args : vt list) :
      action_ret =
    let open Syntaxes.List in
    let+ result = State.execute_action action astate.state args in
    match result with
    | Ok (state, outs) -> Ok (copy_with_state astate state, outs)
    | Error err -> Error err

  let consume_core_pred core_pred astate in_args =
    let open Syntaxes.List in
    let+ result = State.consume_core_pred core_pred astate.state in_args in
    match result with
    | Ok (state, outs) -> Ok (copy_with_state astate state, outs)
    | Error err -> Error err

  let produce_core_pred core_pred astate args =
    let open Syntaxes.List in
    let+ state = State.produce_core_pred core_pred astate.state args in
    copy_with_state astate state

  let split_core_pred_further astate core_pred ins err =
    State.split_core_pred_further astate.state core_pred ins err

  let mem_constraints (astate : t) : Expr.t list =
    State.mem_constraints astate.state

  let is_overlapping_asrt (a : string) : bool = State.is_overlapping_asrt a
  let pp_err = State.pp_err
  let get_recovery_tactic astate vs = State.get_recovery_tactic astate.state vs

  let try_recovering (astate : t) (tactic : vt Recovery_tactic.t) :
      (t list, string) result =
    SMatcher.try_recovering astate tactic |> Result.map fst

  let get_failing_constraint = State.get_failing_constraint
  let can_fix = State.can_fix

  let get_fixes (errs : err_t) =
    L.verbose (fun m -> m "AState: get_fixes");
    State.get_fixes errs

  let get_equal_values astate = State.get_equal_values astate.state
  let get_heap astate = State.get_heap astate.state
  let get_typ_env astate = State.get_typ_env astate.state
  let get_pfs astate = State.get_pfs astate.state

  let of_yojson (yojson : Yojson.Safe.t) : (t, string) result =
    (* TODO: Deserialize other components of pstate *)
    let open Syntaxes.Result in
    let rec aux = function
      | Some state, Some preds, Some wands, [] ->
          Ok { state; preds; pred_defs = MP.init_pred_defs (); wands }
      | None, preds, wands, ("state", state_yojson) :: rest ->
          let* state = State.of_yojson state_yojson in
          aux (Some state, preds, wands, rest)
      | state, None, wands, ("preds", preds_yojson) :: rest ->
          let* preds = Preds.of_yojson preds_yojson in
          aux (state, Some preds, wands, rest)
      | state, preds, None, ("wands", wands_yojson) :: rest ->
          let* wands = Wands.of_yojson wands_yojson in
          aux (state, preds, Some wands, rest)
      | _ -> Error "Cannot parse yojson into PState"
    in
    match yojson with
    | `Assoc sections -> aux (None, None, None, sections)
    | _ -> Error "Cannot parse yojson into PState"

  let to_yojson pstate =
    (* TODO: Serialize other components of pstate *)
    let { state; preds; wands; _ } = pstate in
    `Assoc
      [
        ("state", State.to_yojson state);
        ("preds", Preds.to_yojson preds);
        ("wands", Wands.to_yojson wands);
      ]
end
