type match_kind =
  | Postcondition of string
  | Fold of string
  | FunctionCall of string
  | Invariant
  | LogicCommand
  | PredicateGuard
[@@deriving yojson]

type recovery_tactic =
  | Try_fold of string * Expr.t list
  | Try_unfold of string * Expr.t list
[@@deriving yojson]

module Postcondition_diagnostic = struct
  let reports = ref 0

  let emit name atoms =
    if !reports < 3 && atoms <> [] then (
      incr reports;
      try
        let buffer = Buffer.create 128 in
        let remaining = ref 1024 in
        let exception Full in
        let write text offset length =
          let amount = min length !remaining in
          Buffer.add_substring buffer text offset amount;
          remaining := !remaining - amount;
          if amount < length then raise Full
        in
        let formatter = Format.make_formatter write (fun () -> ()) in
        let truncated =
          try
            Fmt.(list ~sep:(any "; ") Asrt.pp_atom) formatter atoms;
            Format.pp_print_flush formatter ();
            false
          with Full -> true
        in
        Logging.normal (fun m ->
          m "POSTCONDITION_FAILED_ASSERTIONS target=%s truncated=%b: %S"
            name truncated (Buffer.contents buffer))
      with _ -> ())
end

module Unclassified_unfold_diagnostic = struct
  type site = string * int * string option

  let enabled =
    Sys.getenv_opt "GILLIAN_UNCLASSIFIED_UNFOLD_DIAGNOSTIC" = Some "1"

  let attempted = ref false

  let safe text =
    if String.length text <= 128
       && String.for_all (function
            | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '.' | '-' -> true
            | _ -> false) text
    then text else "-"

  (* At most 384 raw bytes become at most 1536 escaped ASCII bytes. The
     bounded scalar prefix keeps the entire single-line record below 2 KiB. *)
  let message ?site ~assertion ~kind print =
    try
      let predicate, definition, label =
        Option.value ~default:("-", -1, None) site
      in
      let buffer = Buffer.create 128 and remaining = ref 384 in
      let exception Full in
      let formatter = Format.make_formatter (fun text offset length ->
        let amount = min length !remaining in
        Buffer.add_substring buffer text offset amount;
        remaining := !remaining - amount;
        if amount < length then raise Full) (fun () -> ()) in
      let truncated =
        try print formatter; Format.pp_print_flush formatter (); false
        with Full -> true
      in
      let text = Printf.sprintf
          "UNCLASSIFIED_UNFOLD_ASSERTION predicate=%s definition=%d label=%s assertion=%d kind=%s truncated=%b text=\"%s\""
          (safe predicate) definition (safe (Option.value ~default:"-" label))
          assertion (safe kind) truncated (String.escaped (Buffer.contents buffer)) in
      if String.length text <= 2048 then Some text else None
    with _ -> None

  let emit ?site ~assertion atom =
    if enabled && not !attempted then (
      attempted := true;
      try
        let kind = match atom with
          | Asrt.Emp -> "emp" | Types _ -> "types" | Pure _ -> "pure"
          | Wand _ -> "wand"
          | CorePred (name, _, _) ->
              if Option.is_some (Asrt.as_user_pred_name name) then "predicate"
              else "core"
        in
        let text = message ?site ~assertion ~kind (fun fmt -> Asrt.pp_atom fmt atom)
          |> Option.value ~default:"UNCLASSIFIED_UNFOLD_ASSERTION unavailable=format" in
        Logging.normal (fun m -> m "%s" text)
      with _ -> ())
end

module Definedness_match_exception = struct
  let enabled = Sys.getenv_opt "GILLIAN_DEFINEDNESS_MATCH_EXCEPTION" = Some "1"
  let attempted = ref false

  let emit atom error =
    if enabled && not !attempted then
      try
        match Asrt.as_definedness atom with
        | Some (_, expression)
          when let paired variables left right =
            Containers.SS.mem left variables && Containers.SS.mem right variables in
            paired (Expr.pvars expression) "entryCopied" "successMapBefore"
            || paired (Expr.lvars expression)
                 "#successMapEntrySlot0" "#successMapCurrentSlot0" ->
            attempted := true;
            let backtrace = Printexc.get_raw_backtrace () in
            let safe = Unclassified_unfold_diagnostic.safe in
            let frames = match Printexc.backtrace_slots backtrace with
              | None -> []
              | Some slots ->
                  let locations = Array.to_list slots |> List.filter_map (fun slot ->
                    Option.map (fun location -> Printexc.Slot.is_raise slot, location)
                      (Printexc.Slot.location slot)) in
                  let first_throw = List.find_opt fst locations in
                  let find file = List.find_opt (fun (_, location) ->
                    Filename.basename location.Printexc.filename = file) locations in
                  let context = match find "Totality.ml" with
                    | Some _ as frame -> frame | None -> find "SState.ml" in
                  List.fold_left (fun frames -> function
                    | None -> frames
                    | Some (_, location) ->
                        let frame = `String (Printf.sprintf "%s:%d:%d-%d"
                          (safe (Filename.basename location.Printexc.filename))
                          location.line_number location.start_char location.end_char) in
                        if List.mem frame frames then frames else frames @ [frame])
                    [] [first_throw; find "FOSolver.ml"; context]
            in
            (* Class and source locations only: never invoke an exception
               printer, render operands, or inspect an execution state. *)
            let text = "DEFINEDNESS_MATCH_EXCEPTION " ^ Yojson.Safe.to_string
              (`Assoc ["exceptionClass", `String (safe (Printexc.exn_slot_name error));
                "sourceFrames", `List frames; "exactCaseIDAvailable", `Bool false;
                "proofCredit", `Bool false]) in
            if String.length text < 2048 then Logging.print_to_all text
        | _ -> ()
      with _ -> ()
end

module type S = sig
  type err_t
  type state_t

  type t = {
    state : state_t;
    preds : Preds.t;
    wands : Wands.t;
    pred_defs : MP.preds_tbl_t;
  }

  type post_res = (Flag.t * Asrt.t list) option
  type search_state = (t * SVal.SESubst.t * MP.t) list * err_t list

  module Logging : sig
    module AstateRec : sig
      type t = { state : state_t; preds : Preds.t; wands : Wands.t }
      [@@deriving yojson]
    end

    module AssertionReport : sig
      type t = { step : MP.step; subst : SVal.SESubst.t; astate : AstateRec.t }
      [@@deriving yojson]
    end

    module MatchReport : sig
      type t = {
        astate : AstateRec.t;
        subst : SVal.SESubst.t;
        mp : MP.t;
        match_kind : match_kind;
      }
      [@@deriving yojson]
    end

    module MatchRecoveryReport : sig
      type t = {
        astate : AstateRec.t;
        tactic : recovery_tactic;
        num_results : int;
      }
      [@@deriving yojson]
    end

    module MatchResultReport : sig
      type remaining_state = {
        astate : AstateRec.t;
        subst : SVal.SESubst.t;
        mp : MP.t;
      }
      [@@deriving yojson]

      type t =
        | Success of {
            astate : AstateRec.t;
            subst : SVal.SESubst.t;
            posts : (Flag.t * Asrt.t list) option;
            remaining_states : remaining_state list;
          }
        | Failure of {
            cur_step : MP.step option;
            subst : SVal.SESubst.t;
            astate : AstateRec.t;
            errors : err_t list;
          }
      [@@deriving yojson]
    end
  end

  type unfold_info_t = (string * string) list

  val produce_assertion :
    t -> SVal.SESubst.t -> Asrt.atom -> (t, err_t) Res_list.t

  val produce :
    ?track_infeasible:bool ->
    t ->
    SVal.SESubst.t ->
    Asrt.t ->
    (t, err_t) Res_list.t

  val produce_posts : t -> SVal.SESubst.t -> Asrt.t list -> t list

  val unfold :
    ?track_infeasible:bool ->
    ?prune_known_false:bool ->
    ?additional_bindings:unfold_info_t ->
    t ->
    string ->
    Expr.t list ->
    (SVal.SESubst.t * t, err_t) Res_list.t

  val rec_unfold :
    ?fuel:int -> t -> string -> Expr.t list -> (t, err_t) Res_list.t

  val unfold_all : t -> string -> (t, err_t) Res_list.t

  val try_recovering :
    t -> Expr.t Recovery_tactic.t -> (t list * recovery_tactic, string) result

  val unfold_with_vals :
    auto_level:[ `High | `Low ] ->
    t ->
    Expr.t list ->
    (SVal.SESubst.t * t) list option

  val unfold_concrete_preds : t -> (SVal.SESubst.t option * t) option

  val match_assertion :
    ?no_auto_fold:bool ->
    t ->
    SVal.SESubst.t ->
    MP.step ->
    (t, err_t) Res_list.t

  val match_ :
    ?on_model:(Smt.model -> unit) ->
    ?in_matching:bool ->
    t ->
    SVal.SESubst.t ->
    MP.t ->
    match_kind ->
    (t * SVal.SESubst.t * post_res, err_t) Res_list.t

  val fold :
    ?in_matching:bool ->
    ?additional_bindings:(Expr.t * Expr.t) list ->
    match_kind:match_kind ->
    state:t ->
    MP.pred ->
    Expr.t list ->
    (t, err_t) Res_list.t

  val consume_pred :
    ?in_matching:bool ->
    ?fold_outs_info:SVal.SESubst.t * MP.step * Expr.t list ->
    ?no_auto_fold:bool ->
    t ->
    string ->
    Expr.t option list ->
    (t * Expr.t list, err_t) Res_list.t

  val package_wand : t -> Wands.wand -> (t, err_t) List_res.t
end

module Make (State : SState.S) :
  S with type state_t = State.t and type err_t = State.err_t = struct
  open Literal
  open Containers
  module L = Logging
  module Origin = LogicPreprocessing.InadmissibleOrigin

  let matching_profile_enabled =
    Sys.getenv_opt "GILLIAN_SMT_COST_PROFILE" = Some "1"

  let matching_profile op name =
    if matching_profile_enabled then (
      let safe = String.length name <= 128 && String.for_all (function
        | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '.' | '$' | ':' | '-' -> true
        | _ -> false) name in
      let op, name = if safe && name <> "" then op, name else "unavailable", "-" in
      try L.normal (fun m -> m "MATCH_PROFILE op=%s name=%s" op name)
      with _ -> ())

  type state_t = State.t [@@deriving yojson]
  type abs_t = string * Expr.t list
  type err_t = State.err_t [@@deriving yojson, show]

  type t = {
    state : State.t;
    preds : Preds.t;
    wands : Wands.t;
    pred_defs : MP.preds_tbl_t;
  }

  (* Private to production: an empty result without this certificate remains
     unclassified state loss. Never send it through the lemma error collector. *)
  type produced_branch = Produced of t | Final_unsat

  type post_res = (Flag.t * Asrt.t list) option
  type s_state = t * SVal.SESubst.t * MP.t
  type search_state = s_state list * err_t list
  type search_state' = (s_state * L.Report_id.t option) list * err_t list
  type unfold_info_t = (string * string) list

  (* This is mostly to do with Gillian legacy.
     We have to handle UX and OX separately, or otherwise
     we'd have to refactor the entirety of the code... *)
  type internal_mp_u_res = (t * SVal.SESubst.t * post_res, err_t) List_res.t

  module Logging = struct
    let pp_astate fmt astate =
      let { state; preds; wands; _ } = astate in
      Fmt.pf fmt "%a@\nPREDS:@\n%a@\nWANDS:@\n%a@\n" State.pp state Preds.pp
        preds Wands.pp wands

    let pp_astate_by_need (pvars : SS.t) (lvars : SS.t) (locs : SS.t) fmt astate
        =
      let { state; preds; wands; _ } = astate in
      Fmt.pf fmt "%a@\n@\nPREDS:@\n%a@\nWANDS:@\n%a@\n"
        (State.pp_by_need pvars lvars locs)
        state Preds.pp preds Wands.pp wands

    module AstateRec = struct
      type t' = t

      type t = { state : state_t; preds : Preds.t; wands : Wands.t }
      [@@deriving yojson]

      let from ({ state; preds; wands; _ } : t') = { state; preds; wands }

      let pp_custom pp_astate fmt { state; preds; wands } =
        pp_astate fmt { state; preds; wands; pred_defs = Hashtbl.create 0 }

      let pp = pp_custom pp_astate
    end

    module AssertionReport = struct
      type t = { step : MP.step; subst : SVal.SESubst.t; astate : AstateRec.t }
      [@@deriving yojson]

      let pp_custom pp_astate pp_subst fmt { step; subst; astate } =
        Fmt.pf fmt
          "Match assertion: @[<h>%a@]@\nSubst:@\n%a@\n@[<v 2>STATE:@\n%a@]"
          MP.pp_step step pp_subst subst
          (AstateRec.pp_custom pp_astate)
          astate

      let to_loggable pp_astate pp_subst =
        L.Loggable.make (pp_custom pp_astate pp_subst) of_yojson to_yojson
    end

    module MatchReport = struct
      type t = {
        astate : AstateRec.t;
        subst : SVal.SESubst.t;
        mp : MP.t;
        match_kind : match_kind;
      }
      [@@deriving yojson]

      let pp fmt _ = Fmt.pf fmt "Matcher.match_: about to match MP."
      let to_loggable = L.Loggable.make pp of_yojson to_yojson

      let as_parent report f =
        L.Parent.with_specific
          (Some (to_loggable report))
          L.Logging_constants.Content_type.match_ f
    end

    module MatchRecoveryReport = struct
      type t = {
        astate : AstateRec.t;
        tactic : recovery_tactic;
        num_results : int;
      }
      [@@deriving yojson]

      let pp fmt { tactic; num_results; _ } =
        match tactic with
        | Try_unfold _ ->
            Fmt.pf fmt "Unfolding successful: %d results" num_results
        | Try_fold _ -> Fmt.pf fmt "Folding successful"

      let to_loggable = L.Loggable.make pp of_yojson to_yojson

      let log report =
        L.Specific.normal (to_loggable report)
          L.Logging_constants.Content_type.match_recovery
    end

    module MatchResultReport = struct
      type remaining_state = {
        astate : AstateRec.t;
        subst : SVal.SESubst.t;
        mp : MP.t;
      }
      [@@deriving yojson]

      type t =
        | Success of {
            astate : AstateRec.t;
            subst : SVal.SESubst.t;
            posts : (Flag.t * Asrt.t list) option;
            remaining_states : remaining_state list;
          }
        | Failure of {
            cur_step : MP.step option;
            subst : SVal.SESubst.t;
            astate : AstateRec.t;
            errors : err_t list;
          }
      [@@deriving yojson]

      let pp fmt report =
        match report with
        | Success data ->
            Fmt.pf fmt "Matcher.match_mp: Matching successful: %d states left"
              (1 + List.length data.remaining_states)
        | Failure { cur_step; subst; astate; errors } ->
            Fmt.pf fmt
              "@[<v 2>WARNING: Match Assertion Failed: @[<h>%a@] with subst @\n\
               %a in state @\n\
               %a with errors:@\n\
               %a@]"
              Fmt.(option ~none:(any "no assertion - phantom node") MP.pp_step)
              cur_step SVal.SESubst.pp subst AstateRec.pp astate
              Fmt.(list ~sep:(any "@\n") State.pp_err)
              errors

      let to_loggable = L.Loggable.make pp of_yojson to_yojson

      let log report =
        L.Specific.normal (to_loggable report)
          L.Logging_constants.Content_type.match_result
    end
  end

  open Logging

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

  type cons_pure_result = Success of state_t | Abort of Expr.t | Vanish

  let cons_pure (state : state_t) (f : Expr.t) : cons_pure_result =
    if !Config.under_approximation then
      match State.assume_a ~matching:true state [ f ] with
      | Some state -> Success state
      | None -> Vanish
    else if State.assert_a state [ f ] then Success state
    else Abort f

  let update_store (astate : t) (x : string) (v : Expr.t) : t =
    let store = State.get_store astate.state in
    let () = SStore.put store x v in
    let state' = State.set_store astate.state store in
    { astate with state = state' }

  let lifecycle name astate fields =
    Owned_prefix_lifecycle.event name ~state:astate (fun () ->
      let tuples = Preds.to_list astate.preds |> List.filter (fun (name,_) ->
        Owned_prefix_lifecycle.focused name) in
      `Assoc ["tuples",`List (List.map (fun (name,args) ->
        `List [`String name;`List (List.map Expr.to_yojson args)]) tuples);
        "details",fields ()])

  let simplify_astate ?(save = false) ?(matching = false) (astate : t) :
      SVal.SESubst.t * t list =
    let { state; preds; wands; pred_defs } = astate in
    let subst, states =
      State.simplify ~save ~kill_new_lvars:false ~matching state
    in
    Preds.substitution_in_place subst preds;
    Wands.substitution_in_place subst wands;
    match states with
    | [] -> (subst, [])
    | [ state ] -> (subst, [ { astate with state } ])
    | states ->
        ( subst,
          List.map
            (fun state ->
              {
                state;
                preds = Preds.copy preds;
                pred_defs;
                wands = Wands.copy wands;
              })
            states )

  let copy_astate (astate : t) : t =
    {
      state = State.copy astate.state;
      preds = Preds.copy astate.preds;
      wands = Wands.copy astate.wands;
      pred_defs = astate.pred_defs;
    }

  let subst_in_expr_opt (astate : t) (subst : SVal.SESubst.t) (e : Expr.t) :
      Expr.t option =
    let v = SVal.SESubst.subst_in_expr_opt subst e in
    Option.map (State.simplify_val astate.state) v

  let subst_in_expr (subst : SVal.SESubst.t) (le : Expr.t) : Expr.t =
    SVal.SESubst.subst_in_expr subst ~partial:false le

  let domain_subst subst =
    SVal.SESubst.filter subst (fun e _ ->
        match e with
        | Expr.PVar _ | LVar _ | ALoc _ -> true
        | _ -> false)

  module Predicate_selection_strategies = struct
    let print_local_info (i : int) (name : string) (args : Expr.t list) : unit =
      L.verbose (fun m ->
          m "Strategy %d: Examining %s(@[<h>%a@])" i name
            Fmt.(list ~sep:comma Expr.pp)
            args)

    let get_pred_def ~pred_defs (name : string) : Pred.t =
      match Hashtbl.find_opt pred_defs name with
      | Some pred -> pred.MP.pred
      | None -> failwith "ERROR: get_pred_with_vs: Predicate doesn't exist."

    (* Strategy 1: The values that we are looking for are in the in-parameters *)
    let strategy_1
        ~pred_defs
        ~state
        ~values
        ((name, args) : string * Expr.t list) : int =
      print_local_info 1 name args;
      let pred_def = get_pred_def ~pred_defs name in
      let one_level_list_expander args =
        List.concat_map
          (fun (x : Expr.t) ->
            match x with
            | EList ls -> ls
            | _ -> [ x ])
          args
      in
      let in_args = one_level_list_expander (Pred.in_args pred_def args) in

      L.verbose (fun fmt ->
          fmt "Original values: %a"
            Fmt.(brackets (list ~sep:comma Expr.pp))
            values);
      let vs = State.get_equal_values state values in
      let vs = vs @ List.concat_map Expr.base_elements vs in
      let vs = List.sort_uniq compare vs in
      L.verbose (fun fmt ->
          fmt "Extended values: %a" Fmt.(brackets (list ~sep:comma Expr.pp)) vs);
      let vs_inter = List_utils.intersect vs in_args in
      let es_inter =
        List.fold_left (fun ac e -> Expr.Set.add e ac) Expr.Set.empty vs_inter
      in
      let es_inter =
        Expr.Set.filter
          (fun e ->
            match e with
            | Lit _ -> false
            | _ -> true)
          es_inter
      in
      L.verbose (fun m ->
          m "get_pred_with_vs. Strategy 1. Intersection of cardinal %i: %a"
            (Expr.Set.cardinal es_inter)
            (Fmt.Dump.list Expr.pp)
            (Expr.Set.elements es_inter));

      Expr.Set.cardinal es_inter

    (* Strategy 2: Predicate has all literals as in-parameters *)
    let strategy_2 ~pred_defs ((name, args) : string * Expr.t list) : int =
      print_local_info 2 name args;
      let pred_def = get_pred_def ~pred_defs name in
      let in_args = Pred.in_args pred_def args in
      let all_literals =
        List.for_all
          (fun (x : Expr.t) ->
            match x with
            | Lit _ -> true
            | _ -> false)
          in_args
      in
      if all_literals then 1 else 0

    (* Strategy 3: The values that we are looking for are in the out-parameters *)
    let strategy_3 ~pred_defs ~values ((name, args) : string * Expr.t list) :
        int =
      print_local_info 3 name args;
      let pred_def = get_pred_def ~pred_defs name in
      let out_args = Pred.out_args pred_def args in
      let vs_inter = List_utils.intersect values out_args in
      let es_inter =
        List.fold_left (fun ac e -> Expr.Set.add e ac) Expr.Set.empty vs_inter
      in
      let es_inter =
        Expr.Set.filter
          (fun e ->
            match e with
            | Lit _ -> false
            | _ -> true)
          es_inter
      in
      L.verbose (fun m ->
          m "get_pred_with_vs. Strategy 3. Intersection: %s"
            (String.concat ", "
               (List.map (Fmt.to_to_string Expr.pp)
                  (Expr.Set.elements es_inter))));
      Expr.Set.cardinal es_inter

    (* Strategy 4: Predicate has non-literal parameters in pure formulae *)
    let strategy_4 ~state ((name, args) : string * Expr.t list) : int =
      print_local_info 4 name args;
      let lvars_state = State.get_spec_vars state in
      let lvars_args =
        List.fold_left SS.union SS.empty (List.map Expr.lvars args)
      in
      let inter = SS.inter lvars_args lvars_state in
      SS.cardinal inter
  end

  let recovery_unfold_diagnostics = ref 0

  let consume_pred_with_vs
      ~(auto_level : [ `Low | `High ])
      (astate : t)
      (values : Expr.t list) : (abs_t * int) option =
    let { state; preds; pred_defs; _ } = astate in

    let wrap_strategy f (name, args) =
      let pred = Predicate_selection_strategies.get_pred_def ~pred_defs name in
      (* Branch assumptions must not eagerly consume opaque predicates. In
         particular, a loop condition can mention a spatial segment's bounds
         without needing its cells. Explicit unfolds and High resource recovery
         still expose those cells and outputs when they are actually demanded. *)
      let defer_predicate = auto_level = `Low && pred.pred_nounfold in
      if pred.pred_abstract || defer_predicate then 0 else f (name, args)
    in

    let apply_strategies (strategies : (string * Expr.t list -> int) list) :
        (abs_t * int) option =
      List.find_mapi (fun index strategy ->
          Preds.strategic_choice ~consume:true preds strategy
          |> Option.map (fun chosen -> chosen, index + 1)) strategies
    in
    let open Predicate_selection_strategies in
    let strategies =
      match auto_level with
      | `High ->
          [
            strategy_1 ~state ~values ~pred_defs;
            strategy_2 ~pred_defs;
            strategy_3 ~pred_defs ~values;
            strategy_4 ~state;
          ]
      | `Low -> [ strategy_1 ~state ~values ~pred_defs; strategy_2 ~pred_defs ]
    in
    let strategies = List.map wrap_strategy strategies in
    lifecycle "selection-before" astate (fun () ->
      `String (match auto_level with `Low -> "Low" | `High -> "High"));
    let selected = apply_strategies strategies in
    lifecycle "selection-after" astate (fun () -> `Assoc [
      "level",`String (match auto_level with `Low -> "Low" | `High -> "High");
      "selected",(match selected with None -> `Null
        | Some ((name,args),_) when Owned_prefix_lifecycle.focused name ->
            `List [`String name;`List (List.map Expr.to_yojson args)]
        | Some ((name,_),_) -> `Assoc ["other_predicate",`String name])]);
    selected

  let select_guarded_predicate_to_fold (astate : t) (values : Expr.t list) :
      abs_t option =
    let { state; preds; pred_defs; _ } = astate in
    let wrap_strat f (name, args) =
      if Option.is_some (Pred.pred_name_from_close_token_name name) then
        f (name, args)
      else 0
    in
    let strategies =
      let open Predicate_selection_strategies in
      List.map wrap_strat
        [
          strategy_1 ~state ~values ~pred_defs;
          strategy_2 ~pred_defs;
          strategy_3 ~pred_defs ~values;
          strategy_4 ~state;
        ]
    in
    let close_token =
      List.find_map (Preds.strategic_choice ~consume:false preds) strategies
    in
    match close_token with
    | None -> None
    | Some (close_token, args) ->
        let actual_pred =
          Option.get (Pred.pred_name_from_close_token_name close_token)
        in
        Some (actual_pred, args)

  let guard_unclassified_loss tracking context outcomes =
    match outcomes with
    | [] when tracking ->
        Totality.unsupported ("Unclassified state loss during " ^ context)
    | _ -> outcomes

  let rec produce_assertion
      (astate : t)
      (subst : SVal.SESubst.t)
      (a : Asrt.atom) : (t, err_t) Res_list.t =
    let open Res_list.Syntax in
    let { state; preds; pred_defs; wands } = astate in
    let other_state_err msg = [ Error (StateErr.EOther msg) ] in

    L.verbose (fun m ->
        m
          "-------------------------@\n\
           Produce simple assertion: @[<h>%a@]@\n\
           With subst: %a\n\
          \           -------------------------@\n"
          Asrt.pp_atom a SVal.SESubst.pp subst);

    L.verbose (fun m -> m "STATE: %a" pp_astate astate);

    match (a : Asrt.atom) with
    | a when Option.is_some (Asrt.as_definedness a) ->
        (* Checked together against independently defined original facts by
           [produce], before any assertion is assumed. *)
        Res_list.return astate
    | Emp ->
        L.verbose (fun fmt -> fmt "Emp assertion.");
        [ Ok astate ]
    | CorePred (a_id, ins, outs)
      when Option.is_none (Asrt.as_user_pred_name a_id) ->
        L.verbose (fun fmt -> fmt "Memory producer.");

        let vs = List.map (subst_in_expr subst) (ins @ outs) in
        (* We filter action errors, in theory, production cannot fail, it may only vanish. *)
        State.produce_core_pred a_id state vs
        |> List.map (fun state' ->
               Ok
                 {
                   state = state';
                   preds = Preds.copy preds;
                   wands = Wands.copy wands;
                   pred_defs;
                 })
    | Types les -> (
        L.verbose (fun fmt -> fmt "Types assertion.");
        let state' =
          List.fold_left
            (fun state (le, t) ->
              Option.bind state (fun state ->
                  let v = subst_in_expr subst le in
                  State.assume_t state v t))
            (Some state) les
        in
        match state' with
        | None -> []
        | Some _ -> [ Ok { state; preds; wands; pred_defs } ])
    | CorePred (cp_name, ins, outs) ->
        let pname = Option.get (Asrt.as_user_pred_name cp_name) in
        L.verbose (fun fmt -> fmt "Predicate assertion.");
        let les = ins @ outs in
        let vs = List.map (subst_in_expr subst) les in
        let pred_def = Hashtbl.find pred_defs pname in
        let++ { state; preds; wands; pred_defs } =
          match pred_def.pred.pred_facts with
          | [] -> Res_list.return astate
          | facts ->
              let params =
                List.map
                  (fun p ->
                    let x, _ = p in
                    Expr.PVar x)
                  pred_def.pred.pred_params
              in
              (* The arguments belong to the caller's scope. An argument may
                 share a name with a different formal in the predicate. *)
              let parameters = SVal.SESubst.init (List.combine params les) in
              let facts =
                List.map (SVal.SESubst.subst_in_expr parameters ~partial:true) facts
              in
              let facts = Asrt.Pure (Expr.conjunct facts) in
              produce_assertion { state; preds; wands; pred_defs } subst facts
        in
        let pure = pred_def.pred.pred_pure in
        let preds = Preds.copy preds in
        let wands = Wands.copy wands in
        let state = State.copy state in
        Preds.extend ~pure preds (pname, vs);
        let produced = { state; preds; wands; pred_defs } in
        if Owned_prefix_lifecycle.focused pname then
          lifecycle "predicate-produced" produced (fun () ->
            `List [`String pname;`List (List.map Expr.to_yojson vs)]);
        produced
    | Wand { lhs = lname, largs; rhs = rname, rargs } ->
        if !Config.under_approximation then
          L.fail "Wand assertions are not supported in under-approximation mode";
        L.verbose (fun m -> m "Wand assertion.");
        let largs = List.map (subst_in_expr subst) largs in
        let rargs = List.map (subst_in_expr subst) rargs in
        Wands.extend wands Wands.{ lhs = (lname, largs); rhs = (rname, rargs) };
        Res_list.return astate
    | Pure (BinOp (PVar x, ((Equal | ValueEqual) as op), le))
    | Pure (BinOp (le, ((Equal | ValueEqual) as op), PVar x)) -> (
        L.verbose (fun fmt -> fmt "Pure assertion.");
        match SVal.SESubst.get subst (PVar x) with
        | Some v_x ->
            let v_le = subst_in_expr subst le in
            let opt_res =
              Option.map
                (fun state -> [ Ok { state; preds; wands; pred_defs } ])
                (State.assume_a ~matching:true
                   ~production:!Config.delay_entailment state
                   [ BinOp (v_x, op, v_le) ])
            in
            Option.value
              ~default:
                (other_state_err
                   "Produce Simple Assertion: Subst does not cover the pure \
                    formula")
              opt_res
        | None ->
            if x = Names.return_variable then
              let v = subst_in_expr subst le in
              let exact_binding =
                op = ValueEqual
                ||
                match State.get_type state v with
                | Some NumberType | None -> false
                | _ -> true
              in
              if exact_binding then (
                (* Later post assertions use the substitution, and produce_posts
                   copies it back into the store. Keep the same checked witness
                   in both places instead of allocating a second return value. *)
                if !Config.Verification.total then
                  SVal.SESubst.put subst (PVar x) v;
                Res_list.return (update_store astate x v))
              else
                let value = Expr.LVar (LVar.alloc ()) in
                let updated = update_store astate x value in
                match
                  State.assume_a ~matching:true
                    ~production:!Config.delay_entailment updated.state
                    [ BinOp (value, Equal, v) ]
                with
                | Some state ->
                    if !Config.Verification.total then
                      SVal.SESubst.put subst (PVar x) value;
                    Res_list.return { updated with state }
                | None -> []
            else
              other_state_err
                ("Produce Simple Assertion: Trying to produce un-substituted \
                  PVar " ^ x))
    | Pure f -> (
        L.verbose (fun fmt -> fmt "Pure assertion.");
        let f' = SVal.SESubst.subst_in_expr subst ~partial:false f in
        (* let pp_state =
             match !Config.pbn with
             | false -> State.pp
             | true  ->
                 let pvars, lvars, locs = Formula.get_print_info f' in
                 State.pp_by_need pvars lvars locs
           in
           L.
             verbose (fun m ->
                  m "About to assume %a in state:\n%a" Formula.pp f' pp_state state); *)
        (* FIXME: Understand why this causes a bug in Gillian-C *)
        match
          State.assume_a ~matching:true ~production:!Config.delay_entailment
            state [ f' ]
        with
        | None ->
            let msg =
              Fmt.str "Produce Simple Assertion: Cannot assume pure formula %a."
                Expr.pp f'
            in
            other_state_err msg
        | Some state' ->
            Res_list.return { state = state'; preds; wands; pred_defs })

  and produce_asrt_list
      ?diagnostic_origin
      ?unfold_site
      ?(track_infeasible = false)
      ?(fail_on_loss = false)
      (astate : t)
      (subst : SVal.SESubst.t)
      (sas : Asrt.t) : (produced_branch, err_t) Res_list.t =
    let open Res_list.Syntax in
    let other_state_err msg = Res_list.error_with (StateErr.EOther msg) in
    let track_infeasible =
      track_infeasible && !Config.Verification.total
      && not !Config.under_approximation
    in
    let guard_loss = track_infeasible || fail_on_loss in
    let diagnostic_enabled =
      Sys.getenv_opt "GILLIAN_DIAGNOSTIC_INADMISSIBLE_PRODUCTION" = Some "1"
    in
    let diagnostic_initial =
      if diagnostic_enabled then
        try Some (State.copy astate.state, SVal.SESubst.copy subst)
        with _ -> None
      else None
    in
    let () =
      SVal.SESubst.iter subst (fun v value ->
          SVal.SESubst.put subst v (State.simplify_val astate.state value))
    in
    let assertion_ordinal = ref 0 in
    let** { state; preds; wands; pred_defs } =
      List.fold_left
        (fun intermediate_states asrt ->
          let ordinal = !assertion_ordinal in
          incr assertion_ordinal;
          let** intermediate_state = intermediate_states in
          (* Only a known type conflict on an atomic value classifies an empty
             Types production as infeasible. Reverse typing can also fail for
             unsupported expressions; those must retain the state-loss guard. *)
          let type_conflict =
            match asrt with
            | Asrt.Types bindings when track_infeasible ->
                List.find_map
                  (fun (expression, required) ->
                    let value = subst_in_expr subst expression in
                    match value with
                    | Expr.LVar _ | Expr.ALoc _ | Expr.Lit _ -> (
                        match State.get_type intermediate_state.state value with
                        | Some known when not (Type.equal known required) ->
                            Some
                              (Fmt.str "explicit unfold type conflict: %a is %a, requested %a"
                                 Expr.pp value Type.pp known Type.pp required)
                        | _ -> None)
                    | _ -> None)
                  bindings
            | _ -> None
          in
          let outcomes =
            (* Delayed pure production may retain false until the final
               admissibility check. Reject a proved-false explicit-unfold arm
               before a later core producer can lose its impossible state.
               Optional substitution must not invent missing witnesses; an
               exact held negation also proves this arm infeasible. *)
            let proved_false =
              match asrt with
              | Asrt.Pure formula when track_infeasible -> (
                  match subst_in_expr_opt intermediate_state subst formula with
                  | Some reduced ->
                      Expr.equal reduced Expr.false_
                      || PFS.mem (State.get_pfs intermediate_state.state)
                           (Expr.negate reduced)
                  | None -> false)
              | _ -> false
            in
            if proved_false then
              Res_list.error_with
                (StateErr.EInfeasibleUnfold
                   "explicit unfold pure formula is proved false")
            else try produce_assertion intermediate_state subst asrt with
            | err when guard_loss -> raise err
            | e ->
                let admissible =
                  State.assume_a ~time:"Produce: final check" ~matching:true
                    intermediate_state.state [ Expr.true_ ]
                in
                if !Config.delay_entailment && Option.is_none admissible then (
                  L.verbose (fun fmt ->
                      fmt
                        "Production exception due to delayed entailment, \
                         survived.");
                  other_state_err "Production Exception")
                else raise e
          in
          match (outcomes, type_conflict) with
          | [], Some reason ->
              Res_list.error_with (StateErr.EInfeasibleUnfold reason)
          | _ ->
              (if guard_loss && outcomes = [] then
                 Unclassified_unfold_diagnostic.emit ?site:unfold_site
                   ~assertion:ordinal asrt);
              guard_unclassified_loss guard_loss
                "explicit unfold assertion production" outcomes)
        (Res_list.return astate) sas
    in
    let state, preds, wands =
      (State.copy state, Preds.copy preds, Wands.copy wands)
    in
    let diagnostic_before =
      if diagnostic_enabled then
        try Some (State.copy state) with _ -> None
      else None
    in
    let admissible =
      L.verbose (fun fmt -> fmt "Produce: final check");
      try
        State.assume_a ~time:"Produce: final check" ~matching:true state
          [ Expr.true_ ]
      with
      | err when !Config.Verification.total -> raise err
      | _ -> None
    in
    L.verbose (fun fmt -> fmt "Concluded final check");
    match admissible with
    | None ->
        L.normal (fun fmt -> fmt "final state non admissible");
        if Origin.enabled then
          ignore (Origin.emit "rejected-production" (fun () ->
            ["origin", (match diagnostic_origin with None -> `Null | Some f -> f ());
             "ordered_sas", Asrt.to_yojson sas;
             "total", `Bool !Config.Verification.total;
             "under_approximation", `Bool !Config.under_approximation;
             "track_infeasible", `Bool track_infeasible]));
        if diagnostic_enabled then (
          try
            match (diagnostic_initial, diagnostic_before) with
            | Some (initial, initial_subst), Some before ->
                let rejected = State.copy state in
                let render pp value =
                  let limit = 262144 in
                  let buffer = Buffer.create 4096 in
                  let truncated = ref false in
                  let formatter =
                    Format.make_formatter
                      (fun text offset length ->
                        let count = min length (limit - Buffer.length buffer) in
                        if count > 0 then
                          Buffer.add_substring buffer text offset count;
                        if count < length then truncated := true)
                      (fun () -> ())
                  in
                  pp formatter value;
                  Format.pp_print_flush formatter ();
                  (Buffer.contents buffer, !truncated)
                in
                let sas_text, sas_cut = render Asrt.pp sas in
                let initial_subst_text, initial_subst_cut =
                  render SVal.SESubst.pp initial_subst
                in
                let subst_text, subst_cut = render SVal.SESubst.pp subst in
                let initial_text, initial_cut = render State.pp initial in
                let before_text, before_cut = render State.pp before in
                let rejected_text, rejected_cut = render State.pp rejected in
                L.normal (fun fmt ->
                    fmt
                      "INADMISSIBLE_PRODUCTION_DIAGNOSTIC_BEGIN@\n\
                       total=%b under_approximation=%b track_infeasible=%b field_limit_bytes=262144@\n\
                       SAS truncated=%b:@\n%s@\n\
                       INITIAL_SUBSTITUTION truncated=%b:@\n%s@\n\
                       SUBSTITUTION truncated=%b:@\n%s@\n\
                       INITIAL_STATE truncated=%b:@\n%s@\n\
                       PRE_FINAL_STATE truncated=%b:@\n%s@\n\
                       REJECTED_STATE truncated=%b:@\n%s@\n\
                       INADMISSIBLE_PRODUCTION_DIAGNOSTIC_END"
                      !Config.Verification.total !Config.under_approximation
                      track_infeasible sas_cut sas_text initial_subst_cut
                      initial_subst_text subst_cut subst_text initial_cut
                      initial_text before_cut before_text rejected_cut
                      rejected_text)
            | _ ->
                L.normal (fun fmt ->
                    fmt
                      "INADMISSIBLE_PRODUCTION_DIAGNOSTIC_BEGIN@\n\
                       snapshot_unavailable=true total=%b under_approximation=%b track_infeasible=%b@\n\
                       INADMISSIBLE_PRODUCTION_DIAGNOSTIC_END"
                      !Config.Verification.total !Config.under_approximation
                      track_infeasible)
          with _ -> ());
        if track_infeasible then
          Res_list.error_with
            (StateErr.EInfeasibleUnfold
               "final explicit-unfold production admissibility check")
        else if fail_on_loss then
          (* In total over-approximation, this exact completed satisfiability
             check returns None only for UNSAT; errors/UNKNOWN escaped above.
             Keep the certificate per produced branch, beside any live sibling
             or Error, until the definition-level caller classifies them. *)
          Res_list.return Final_unsat
        else Res_list.vanish
    | Some state -> Res_list.return (Produced { state; preds; pred_defs; wands })

  let produce_with_diagnostic
      ?diagnostic_origin
      ?unfold_site
      ?(track_infeasible = false)
      ?(prune_known_false = false)
      (astate : t)
      (subst : SVal.SESubst.t)
      (a : Asrt.t) : (t, err_t) Res_list.t option =
    L.verbose (fun m ->
        m
          "@[-----------------@\n\
           -----------------@\n\
           Produce assertion: @[%a@]@]"
          Asrt.pp a);
    if !Config.Verification.total then (
      let domains = domain_subst subst in
      let original = SVal.SESubst.substitute_asrt domains ~partial:false a in
      (* Share fresh logical witnesses, but keep production's own handling of
          return values and missing program-variable bindings. *)
      SVal.SESubst.iter domains (fun e v ->
          match e with
          | Expr.PVar _ when not (SVal.SESubst.mem subst e) -> ()
          | _ -> SVal.SESubst.put subst e v);
      Totality.check_assertion_production ~evaluate:State.eval_expr
        ~assertion:(fun st e -> State.assert_a st [ e ])
        ~assume:(fun st es -> State.assume_a st es)
        (State.copy astate.state) original);
    (* Certify atomic conflicts from the original assertions and incoming
       Gamma, before simplification or metadata resolution can infer types. *)
    let known_type_conflict = prune_known_false && List.exists (function
      | Asrt.Types bindings -> List.exists (fun (expression, required) ->
          let known = match SVal.SESubst.subst_in_expr_opt subst expression with
            | Some (Expr.Lit literal) -> Some (Literal.type_of literal)
            | Some (Expr.ALoc _) -> Some Type.ObjectType
            | Some (Expr.LVar name) ->
                Type_env.get (State.get_typ_env astate.state) name
            | _ -> None in
          match known with
          | Some known -> not (Type.equal known required)
          | None -> false) bindings
      | _ -> false) a in
    let sas = MP.simplify_asrts a in
    (* Metadata is persistent in the JS memory model. Re-producing fields at
       an existential metadata location first would allocate a distinct ALoc
       before the known object's metadata can identify that witness. Establish
       those existing identity links before field production; the assertion
       set, substitutions and final admissibility check are unchanged. Resolve
       already-assumed logical aliases using the same location lookup as the
       memory model; a reducible expression alone can miss those aliases. *)
    let known_metadata = function
      | Asrt.CorePred ("Metadata", [ loc ], [ _ ]) -> (
          Option.is_some
            (FOSolver.resolve_loc_name ~pfs:(State.get_pfs astate.state)
               ~gamma:(State.get_typ_env astate.state)
               (subst_in_expr subst loc)))
      | _ -> false
    in
    let rec preserve_types = function
      | (Asrt.Types _ as a) :: rest ->
          let prefix, remaining = preserve_types rest in
          (a :: prefix, remaining)
      | remaining -> ([], remaining)
    in
    let types, remaining = preserve_types sas in
    (* Pure post equalities also identify closure/environment witnesses before
       their cells can be materialised at fresh locations. Definedness has
       already been checked independently above; retain its original position. *)
    let facts, remaining =
      List.partition
        (function
          | Asrt.Pure _ as a -> Option.is_none (Asrt.as_definedness a)
          | _ -> false)
        remaining
    in
    let metadata, remaining = List.partition known_metadata remaining in
    let ordered_sas = types @ facts @ metadata @ remaining in
    let diagnostic_origin =
      if not Origin.enabled then None else
      let selection = diagnostic_origin in
      Some (fun () -> `Assoc [
        "selection", (match selection with None -> `Null | Some f -> f ());
        "raw_before_simplify", Asrt.to_yojson a;
        "mp_simplified_sas", Asrt.to_yojson sas])
    in
    (* Pre-production pruning uses only incoming types and original pure guards.
       Full domain checking above precedes this cut; optional substitution must
       not allocate an absent witness. No arm production has happened here. *)
    let known_false = known_type_conflict || (prune_known_false && List.exists (function
      | Asrt.Pure formula as atom when Option.is_none (Asrt.as_definedness atom) ->
          (match subst_in_expr_opt astate subst formula with
           | Some reduced -> Expr.equal reduced Expr.false_
               || PFS.mem (State.get_pfs astate.state) (Expr.negate reduced)
               (* Sufficient entailment over the incoming frame only. A false
                  answer keeps production; required errors/UNKNOWN escape. No
                  arm facts, types or heap enter this disposable proof state. *)
               || State.assert_a (State.copy astate.state) [Expr.negate reduced]
           | None -> false)
      | _ -> false) ordered_sas) in
    if known_false then None
    else
      let branches = produce_asrt_list ?diagnostic_origin ?unfold_site
          ~track_infeasible ~fail_on_loss:prune_known_false astate subst ordered_sas in
      let outcomes = List.filter_map (function
        | Ok Final_unsat -> None
        | Ok (Produced state) -> Some (Ok state)
        | Error error -> Some (Error error)) branches in
      (* Only a nonempty collection entirely certified by the exact final
         check may skip a whole definition. Some [] without a certificate still
         reaches the existing alternative guard; global all-empty also rejects. *)
      if prune_known_false && branches <> [] && List.for_all (function
        | Ok Final_unsat -> true | _ -> false) branches
      then None else Some outcomes

  let produce ?track_infeasible astate subst a =
    Option.get (produce_with_diagnostic ?track_infeasible astate subst a)

  let produce_posts (state : t) (subst : SVal.SESubst.t) (asrts : Asrt.t list) :
      t list =
    let open Syntaxes.List in
    L.verbose (fun m ->
        m
          "@[<v 2>Produce posts: There are %d postconditions to produce. And \
           here they are:@\n\
           %a@]"
          (List.length asrts)
          Fmt.(list ~sep:(any "@\n") Asrt.pp)
          asrts);
    let* asrt = asrts in
    let subst = SVal.SESubst.copy subst in
    let state = copy_astate state in
    produce state subst asrt
    |> List.filter_map (function
         | Error err ->
             if !Config.Verification.total then
               raise
                 (Gillian_result.Exc.analysis_failure
                    (Fmt.str "Postcondition production failed: %a" pp_err_t err));
             L.verbose (fun m -> m "Warning: %a" pp_err_t err);
             None (* Ignoring errors *)
         | Ok state ->
             SVal.SESubst.iter subst (fun e v ->
                 match e with
                 | PVar x -> ignore (update_store state x v)
                 | _ -> ());
             Some state)

  let complete_subst (subst : SVal.SESubst.t) (lab : string * SS.t) : unit =
    let _, existentials = lab in
    SS.iter
      (fun x ->
        let lvar = Expr.LVar x in
        if not (SVal.SESubst.mem subst lvar) then
          SVal.SESubst.put subst lvar lvar)
      existentials

  (** [extend_subts_with_bindings unfold_info pred state subst] takes:
      - A state
      - A substitution
      - A list of pairs of lvar names And extends the substitution with the
        pairs [(#y, eval_expr #x)] for each pair [(x, y)] *)
  let extend_subst_with_bindings
      (state : State.t)
      (subst : SVal.SESubst.t)
      (bindings : (string * string) list) : unit =
    let bindings =
      List.map
        (fun (x, y) -> (Expr.LVar y, State.eval_expr state (Expr.LVar x)))
        bindings
    in
    SVal.SESubst.extend subst bindings;
    L.verbose (fun m ->
        m "@[<v 2>Using unfold info, obtained subst:@\n%a@]@\n" SVal.SESubst.pp
          subst)

  (* TODO: why is this not EPure (Expr.false_) ? *)
  let resource_fail = Res_list.error_with (StateErr.EAsrt ([], Expr.false_))

  (* WARNING: At the moment, unfold behaves over-approximately, it will return only success of only error.
     We only use unfold and fold in OX mode right now, and we don't quite know the meaning of UX fold/unfold. *)
  let rec unfold
      ?(track_infeasible = false)
      ?(prune_known_false = false)
      ?(additional_bindings = [])
      (astate : t)
      (pname : string)
      (args : Expr.t list) : (SVal.SESubst.t * t, err_t) Res_list.t =
    let track_infeasible =
      track_infeasible && !Config.Verification.total
      && not !Config.under_approximation
    in
    let prune_known_false = prune_known_false && !Config.Verification.total
      && not !Config.under_approximation in
    assert (not (track_infeasible && prune_known_false));
    let guard_loss = track_infeasible || prune_known_false in
    let pred = MP.get_pred_def astate.pred_defs pname in
    if
      !Config.Verification.total
      && (pred.pred.pred_abstract || Option.is_some pred.pred.pred_guard)
    then
      Totality.unsupported
        (pname ^ " uses abstract or guarded predicate unfolding.");
    let params = List.map (fun (x, _) -> Expr.PVar x) pred.pred.pred_params in

    let open Res_list.Syntax in
    let** { state; preds; wands; pred_defs } =
      match pred.pred.pred_guard with
      | None -> Res_list.return astate
      | Some _ ->
          let in_params = Pred.in_params pred.pred in
          let in_params = List.map (fun x -> Expr.PVar x) in_params in
          let in_args = Pred.in_args pred.pred args in
          let subst = SVal.SESubst.init (List.combine in_params in_args) in
          let++ s, _, _ =
            match_ ~in_matching:true astate subst (Option.get pred.guard_mp)
              PredicateGuard
          in
          s
    in
    L.verbose (fun m ->
        m
          "Combine going to explode. PredName: @[<h>%s@]. Params: @[<h>%a@]. \
           Args: @[<h>%a@]"
          pname
          Fmt.(list ~sep:comma Expr.pp)
          params
          Fmt.(list ~sep:comma Expr.pp)
          args);
    let subst_i = SVal.SESubst.init (List_utils.right_combine params args) in

    L.verbose (fun m ->
        m "unfold with unfold_info with additional bindings@\n%a@\n"
          Fmt.(Dump.list (pair string string))
          additional_bindings);

    let new_spec_vars =
      List.to_seq additional_bindings |> Seq.map fst |> SS.of_seq
    in
    let () = extend_subst_with_bindings state subst_i additional_bindings in
    let produce_definition ordinal (lab, definition) astate subst =
      let unfold_site =
        if Unclassified_unfold_diagnostic.enabled then
          Some (pname, ordinal, Option.map fst lab)
        else None
      in
      Owned_prefix_lifecycle.scope_if (Owned_prefix_lifecycle.focused pname)
        "unfold-alternative" ~state:astate (fun () ->
        `Assoc ["predicate",`String pname;"ordinal",`Int ordinal;
          "label",(match lab with None -> `Null | Some (name,_) -> `String name);
          "substitution",SVal.SESubst.to_yojson subst]) @@ fun () ->
      let diagnostic_origin =
        if not Origin.enabled then None else
        try
          let initial_subst = SVal.SESubst.copy subst in
          let selection_parent = L.Parent.get () in
          let selection_command_parent =
            Option.map (fun (id, _, _) -> id) (L.Parent.get_snapshot ()) in
          let source_event = Origin.final_event pname in
          Some (fun () ->
            if Option.is_none selection_parent ||
               Option.is_none selection_command_parent then (
              Origin.unavailable "runtime-command-parent";
              failwith "diagnostic runtime command parent unavailable");
            `Assoc [
            "predicate", `String pname; "ordinal", `Int ordinal;
            "label", Origin.label lab;
            "arguments", `List (List.map Expr.to_yojson args);
            "starting_substitution", SVal.SESubst.to_yojson initial_subst;
            "raw_selected", Asrt.to_yojson definition;
            "selection_parent", (match selection_parent with
              | None -> `Null | Some id -> L.Report_id.to_yojson id);
            "selection_command_parent", (match selection_command_parent with
              | None -> `Null | Some id -> L.Report_id.to_yojson id);
            "source_final_event", (match source_event with
              | None -> `Null | Some id -> `Int id);
            "lineage_available", `Bool (Option.is_some source_event)])
        with _ -> Origin.unavailable "runtime-selection-snapshot"; None
      in
      match produce_with_diagnostic ?diagnostic_origin ?unfold_site ~track_infeasible
          ~prune_known_false astate subst definition with
      | None -> []
      | Some outcomes -> guard_unclassified_loss guard_loss
          "explicit unfold predicate alternative" outcomes
    in
    let definitions = pred.pred.pred_definitions in
    let open Syntaxes.List in
    let rets =
      match definitions with
      | [] ->
          Fmt.failwith "Cannot Unfold Predicate %s with No Definitions"
            pred.pred.pred_name
      | first_def :: rest_defs -> (
          (* We separate the first case from the rest because we
             only copy the state for the remaining branches if there are more
             than 1 definition *)
          L.verbose (fun m ->
              m "Going to produce %d definitions with subst@\n%a"
                (List.length (first_def :: rest_defs))
                SVal.SESubst.pp subst_i);
          L.tmi (fun m ->
              m "%a"
                Fmt.(list ~sep:(any "\n;\n") (fun fmt (_, a) -> Asrt.pp fmt a))
                definitions);
          let state' = State.add_spec_vars state new_spec_vars in
          let astate = { state = state'; preds; wands; pred_defs } in
          let diagnostic_ordinal =
            if Origin.enabled || Unclassified_unfold_diagnostic.enabled then
              Some (ref 1)
            else None
          in
          let rest_results =
            let* def = rest_defs in
            let ordinal = match diagnostic_ordinal with
              | None -> 0 | Some n -> let i = !n in incr n; i in
            produce_definition ordinal def (copy_astate astate)
              (SVal.SESubst.copy subst_i)
          in
          let first_results =
            produce_definition 0 first_def astate subst_i
          in
          let* result = first_results @ rest_results in
          match result with
          | Error err when !Config.Verification.total -> [ Error err ]
          | Error err ->
              (* Legacy partial verification treats production errors as
                 infeasible. Total mode above retains the failed obligation. *)
              L.verbose (fun m -> m "Warning: %a" pp_err_t err);
              Res_list.vanish
          | Ok state ->
              let subst, states = simplify_astate ~matching:true state in
              let states =
                guard_unclassified_loss guard_loss
                  "explicit unfold simplification" states
              in
              let+ state = states in
              Ok (subst, state))
    in
    let rets = guard_unclassified_loss prune_known_false
      "explicit unfold with no live alternatives" rets in

    L.verbose (fun m ->
        m "Results of unfolding %s(@[<h>%a@]):@\n@[%a@]" pname
          Fmt.(list ~sep:comma Expr.pp)
          params
          Fmt.(
            iter_bindings ~sep:(any "@\n ") List.iteri (fun f' (i, res) ->
                match res with
                | Error err -> Fmt.pf f' "Result %d: %a" i pp_err_t err
                | Ok (subst, astate) ->
                    Fmt.pf f'
                      "Result %d@\nSTATE:@\n  @[%a@]@\nSUBST:@[<h>%a@]@\n" i
                      pp_astate astate SVal.SESubst.pp subst))
          rets);
    rets

  and fold_guarded_with_vals (astate : t) (vs : Expr.t list) :
      string option * (t, string) Res_list.t =
    L.verbose (fun m ->
        m "@[<v 2>Starting fold_guarded_with_vals: @[<h>%a@]@\n%a.@\n"
          Fmt.(list ~sep:comma Expr.pp)
          vs pp_astate astate);
    if !Config.manual_proof then (None, Res_list.error_with "Manual proof")
    else
      match select_guarded_predicate_to_fold astate vs with
      | Some (pname, v_args) ->
          L.verbose (fun m -> m "FOUND STH TO FOLD: %s!!!!\n" pname);
          let pred = MP.get_pred_def astate.pred_defs pname in
          let rets =
            fold ~in_matching:true ~match_kind:(Fold pname)
              ~state:(copy_astate astate) pred v_args
          in
          let rets =
            Res_list.map_error
              (fun _ -> "fold_guarded_with_vals: Failed to fold")
              rets
          in
          (Some pname, rets)
      | None ->
          L.verbose (fun m -> m "No predicate found to fold!");
          (None, Res_list.error_with "No predicate found to fold!")

  and unfold_with_vals'
      ~(auto_level : [ `High | `Low ])
      (astate : t)
      (vs : Expr.t list) : (string * (SVal.SESubst.t * t) list) option =
    L.verbose (fun m ->
        m "@[<v 2>Starting unfold_with_vals: @[<h>%a@]@\n%a.@\n"
          Fmt.(list ~sep:comma Expr.pp)
          vs pp_astate astate);

    if !Config.manual_proof then None
    else
      match consume_pred_with_vs ~auto_level astate vs with
      | Some ((pname, v_args), strategy) -> (
          L.verbose (fun m -> m "FOUND STH TO UNFOLD: %s!!!!\n" pname);
          let rets = try unfold (copy_astate astate) pname v_args with exn ->
            let backtrace = Printexc.get_raw_backtrace () in
            (* Failure-only scalar observation; never evaluate expressions,
               replay a strategy, print values or change exception identity. *)
            (try if Sys.getenv_opt "GILLIAN_RECOVERY_SELECTION_PROFILE" = Some "1"
                    && !recovery_unfold_diagnostics < 8 then (
               incr recovery_unfold_diagnostics;
               let pred = Predicate_selection_strategies.get_pred_def
                 ~pred_defs:astate.pred_defs pname in
               let shares args = List.exists (fun value ->
                 match value with Expr.Lit _ -> false
                   | _ -> List.exists (Expr.equal value) args) vs in
               let safe_name = if String.length pname > 128 then "<oversize>"
                 else String.map (function '\n' | '\r' -> '_' | c -> c) pname in
               let trace_mask = if pname = "S05CopyTrace" && List.length v_args = 5
                 then List.mapi (fun i arg -> if shares [arg] then 1 lsl i else 0) v_args
                      |> List.fold_left (lor) 0
                 else 0 in
               L.normal (fun m -> m
                 "RECOVERY_UNFOLD_FAILURE level=%s predicate=%s strategy=%d values=%d directIn=%b directOut=%b traceInputMask=%d"
                 (match auto_level with `Low -> "Low" | `High -> "High")
                 safe_name strategy (List.length vs)
                 (shares (Pred.in_args pred v_args))
                 (shares (Pred.out_args pred v_args)) trace_mask))
             with _ -> ());
            Printexc.raise_with_backtrace exn backtrace in
          let only_successes, only_errors = Res_list.split rets in
          match only_errors with
          | [] ->
              L.verbose (fun m ->
                  m "Unfold complete: %s(@[<h>%a@]): %d" pname
                    Fmt.(list ~sep:comma Expr.pp)
                    v_args (List.length rets));
              Some (pname, only_successes)
          | _ :: _ ->
              L.verbose (fun m ->
                  m "Unfolding failed in unfold_with_vals: %a"
                    Fmt.(list ~sep:(any "\n") pp_err_t)
                    only_errors);
              None)
      | None ->
          L.verbose (fun m -> m "NOTHING TO UNFOLD!!!!\n");
          None

  and consume_wand
      ~fold_outs_info
      (astate : t)
      (subst : SVal.SESubst.t)
      (wand : Wands.wand) =
    let open Res_list.Syntax in
    L.verbose (fun m -> m "Matching wand assertion");
    (* We start by building the query *)
    let** query =
      let query_opt =
        Wands.make_query ~pred_defs:astate.pred_defs
          ~subst:(subst_in_expr_opt astate subst)
          wand
      in
      match query_opt with
      | None ->
          L.verbose (fun m ->
              m "Cannot match: not all in-parameters known for wand");
          resource_fail
      | Some query -> Res_list.return query
    in
    let semantic_eq = State.equals astate.state in
    L.tmi (fun m -> m "Matcher.consume_wand @[<h>%a@]" Wands.pp_query query);
    match
      Wands.consume_wand ~pred_defs:astate.pred_defs ~semantic_eq astate.wands
        query
    with
    | Some wand -> (
        (* The wand was found *)
        L.verbose (fun m ->
            m "Returning the following wand (before checking outs equality): %a"
              Wands.pp_wand wand);
        let _, wand_outs =
          Wands.wand_ins_outs ~pred_defs:astate.pred_defs wand
        in
        let subst, step, les_outs = fold_outs_info in
        L.verbose (fun m ->
            m
              "learnd the outs of the magic wand. going to match (@[<h>%a@]) \
               against (@[<h>%a@])!!!"
              Fmt.(list ~sep:comma Expr.pp)
              wand_outs
              Fmt.(list ~sep:comma Expr.pp)
              les_outs);
        match
          match_ins_outs_lists astate.state subst step wand_outs les_outs
        with
        | Success new_state -> Res_list.return { astate with state = new_state }
        | Abort fail_pf ->
            (* TODO: why is this not EPure (fail_pf) ? *)
            let error = StateErr.EAsrt ([], fail_pf) in
            Res_list.error_with error
        | Vanish -> Res_list.vanish)
    | None ->
        L.verbose (fun m ->
            m "Could not find any match for the required wand!!!");
        Res_list.error_with (StateErr.EPure Expr.false_)

  (** Consumes a predicate from the state. If the predicate is not "verbatim" in
      our set of preds, and it is not abstract and we are not in manual mode, we
      attempt to fold it. *)
  and consume_pred
      ?(in_matching = false)
      ?(fold_outs_info : (SVal.SESubst.t * MP.step * Expr.t list) option)
      ?(no_auto_fold = false)
      (astate : t)
      (pname : string)
      (vs : Expr.t option list) : (t * Expr.t list, err_t) Res_list.t =
    L.tmi (fun m ->
        m "Matcher.consume_pred %s. args: @[<h>%a@]" pname
          Fmt.(list ~sep:comma (Dump.option Expr.pp))
          vs);

    let { state; preds; wands; pred_defs } = astate in
    let pred = MP.get_pred_def pred_defs pname in
    let pred_def = pred.pred in
    let pred_pure = pred_def.pred_pure in
    let resource_fail () =
      let values = List.filter_map Fun.id vs in
      (* True permits the existing fixing mechanism; no ownership is invented. *)
      Res_list.error_with (StateErr.EAsrt (values, Expr.true_))
    in
    let arity = List.length pred_def.pred_params in
    let call_ins =
      if List.length vs <> arity then None
      else
        match fold_outs_info with
        | None -> Some pred_def.ins_number
        | Some (_, (Asrt.CorePred (cp_name, ins, outs), _), les_outs)
          when Asrt.as_user_pred_name cp_name = Some pname
               && List.length ins + List.length outs = arity
               && List.equal Expr.equal outs les_outs ->
            Some (List.length ins)
        | Some _ -> None
    in
    match call_ins with
    | None -> resource_fail ()
    | Some ins_number -> (
        (* CorePred parameters remain in their original full tuple order. Use
           the same explicit call split for selection and returned values;
           other consumers retain the predicate declaration's split. *)
        let ins_indexes =
          Containers.SI.of_list (List.init ins_number Fun.id)
        in
        let out_args = List.filteri (fun i _ -> i >= ins_number) in
        if Owned_prefix_lifecycle.focused pname then
          lifecycle "direct-consume-before" astate (fun () -> `Assoc [
            "name",`String pname;"input_count",`Int ins_number;
            "target",`List (List.map (function None -> `Null | Some x -> Expr.to_yojson x) vs)]);
        if matching_profile_enabled then
          matching_profile
            (match Preds.find_pabs_by_name preds pname with
             | [] -> "select-zero"
             | [_] -> "select-one"
             | _ -> "select-many") pname;
        let selected = Preds.consume_pred ~maintain:pred_pure preds pname vs ins_indexes
            (State.equals state) in
        if Owned_prefix_lifecycle.focused pname then
          lifecycle "direct-consume-after" astate (fun () -> `Assoc [
            "name",`String pname;"input_count",`Int ins_number;
            "selected",(match selected with None -> `Null | Some (name,args) ->
              `List [`String name;`List (List.map Expr.to_yojson args)])]);
        match selected with
        | Some (_, vs) -> (
            L.verbose (fun m ->
                m "Returning the following vs: @[<h>%a@]"
                  Fmt.(list ~sep:comma Expr.pp) vs);
            let vs = out_args vs in
            match fold_outs_info with
            | None -> Res_list.return (astate, vs)
            | Some (subst, step, les_outs) -> (
                L.verbose (fun m ->
                    m
                      "learned the outs of a predicate. going to match (@[<h>%a@]) against (@[<h>%a@])!!!@\n"
                      Fmt.(list ~sep:comma Expr.pp) vs
                      Fmt.(list ~sep:comma Expr.pp) les_outs);
                match match_ins_outs_lists state subst step vs les_outs with
                | Success new_state ->
                    Res_list.return
                      ({ state = new_state; wands; preds; pred_defs }, vs)
                | Abort fail_pf ->
                    let error = StateErr.EAsrt ([], fail_pf) in
                    Res_list.error_with error
                | Vanish -> Res_list.vanish))
        | None
          when (not !Config.manual_proof)
               && (not pred_def.pred_abstract)
               && not no_auto_fold ->
            (* An output-mode call may retrieve an owned instance, but it may
               not manufacture missing declaration inputs for auto-fold. *)
            L.verbose (fun fmt ->
                fmt "Auto-folding predicate: %s\n" pred.pred.pred_name);
            L.verbose (fun m -> m "Recursive case - attempting to fold.");
            let declared_ins = Pred.in_args pred_def vs in
            if List.exists Option.is_none declared_ins then resource_fail ()
            else
              let open Res_list.Syntax in
              let vs_ins = List.map Option.get declared_ins in
              let** folded =
                fold ~in_matching:true ~state:astate ~match_kind:(Fold pname)
                  pred vs_ins
              in
              consume_pred ~no_auto_fold ?fold_outs_info ~in_matching folded
                pname vs
        | _ -> resource_fail ())

  and match_ins_outs_lists
      (state : State.t)
      (subst : SVal.SESubst.t)
      (step : MP.step)
      (vos : Expr.t list)
      (eos : Expr.t list) : cons_pure_result =
    let ( let+ ) x f = List.map f x in
    let outs = snd step in
    L.verbose (fun fmt ->
        fmt "Outs: %a"
          Fmt.(
            brackets
              (list ~sep:semi (parens (pair ~sep:comma Expr.pp Expr.full_pp))))
          outs);
    L.verbose (fun fmt ->
        fmt "Obtained values: %a" Fmt.(brackets (list ~sep:semi Expr.pp)) vos);
    L.verbose (fun fmt ->
        fmt "Obtained exprs: %a" Fmt.(brackets (list ~sep:semi Expr.pp)) eos);
    (* Substitution of the program variables *)
    let pvar_subst_bindings =
      List.mapi (fun i v -> (Expr.PVar (string_of_int i), v)) vos
    in
    let pvar_subst = SVal.SESubst.init pvar_subst_bindings in
    L.verbose (fun fmt -> fmt "Parameter subst\n%a" SVal.SESubst.pp pvar_subst);
    let outs : MP.outs option =
      try
        Some
          (List.map
             (fun (u, e) ->
               let se = SVal.SESubst.subst_in_expr pvar_subst ~partial:true e in
               (* let se = SVal.SESubst.subst_in_expr subst ~partial:true se in *)
               (u, try Reduction.reduce_lexpr ~matching:true se with _ -> se))
             outs)
      with _ -> None
    in
    match outs with
    | None -> Abort Expr.true_
    | Some outs -> (
        L.verbose (fun fmt ->
            fmt "Substed outs: %a"
              Fmt.(
                brackets
                  (list ~sep:semi
                     (parens (pair ~sep:comma Expr.pp Expr.full_pp))))
              outs);
        List.iter (fun (u, v) -> SVal.SESubst.put subst u v) outs;
        let original_eos = eos in
        let eos =
          let+ e = eos in
          match SVal.SESubst.subst_in_expr_opt subst e with
          | None ->
              let msg =
                Fmt.str
                  "INTERNAL ERROR: Not all ins known, I don't know this one: %a"
                  Expr.full_pp e
              in
              L.fail msg
          | Some e -> e
        in

        try
          let result =
            List.fold_left2
              (fun ac vd od ->
                match ac with
                | Abort _ | Vanish -> ac
                | Success state ->
                    let pf = Expr.BinOp (vd, ValueEqual, od) in
                    if matching_profile_enabled then (
                      let name = match fst step with
                        | Asrt.CorePred (name, _, _) ->
                            Option.value ~default:name (Asrt.as_user_pred_name name)
                        | _ -> "-" in
                      matching_profile
                        (if Expr.equal vd od then "output-same" else "output-different") name);
                    cons_pure state pf)
              (Success state) vos eos
          in
          (match result with
          | Success _ when !Config.Verification.total ->
              (* Resource outputs are available values. Once equality with the
                 proposed witnesses has been proved, retain those values for
                 direct logical binders instead of synthesized projections.
                 This does not introduce a fact or bypass a failed match. *)
              List.iter2
                (fun target value ->
                  match target with
                  | Expr.LVar _ -> SVal.SESubst.put subst target value
                  | _ -> ())
                original_eos vos
          | _ -> ());
          result
        with Invalid_argument _ ->
          Fmt.failwith "Invalid amount of args for the following MP step : %a"
            MP.pp_step step)

  and match_assertion'
      ?on_rejection
      ?(no_auto_fold = false)
      (astate : t)
      (subst : SVal.SESubst.t)
      (step : MP.step) : (t, err_t) Res_list.t * L.Report_id.t option =
    if matching_profile_enabled then (
      match fst step with
      | a when Option.is_some (Asrt.as_definedness a) -> matching_profile "definedness" "-"
      | Asrt.CorePred (name, _, _) -> (match Asrt.as_user_pred_name name with
          | Some name -> matching_profile "user" name
          | None -> matching_profile "core" name)
      | Asrt.Pure _ -> matching_profile "pure" "-"
      | Asrt.Types _ -> matching_profile "types" "-"
      | Asrt.Wand _ -> matching_profile "wand" "-"
      | Asrt.Emp -> matching_profile "emp" "-");
    let capture_step = match fst step with
      | Asrt.CorePred (name,_,_) -> Option.fold ~none:false
          ~some:Owned_prefix_lifecycle.focused (Asrt.as_user_pred_name name)
      | _ -> false in
    Owned_prefix_lifecycle.scope_if capture_step "assertion" ~state:astate (fun () ->
      `Assoc ["step",MP.step_to_yojson step;"substitution",SVal.SESubst.to_yojson subst]) @@ fun () ->
    let open Syntaxes.Option in
    (* Auxiliary function for actions and predicates, with indexed outs *)
    let { state; wands; preds; pred_defs } = astate in

    let assertion_loggable =
      let+ () = if L.Mode.enabled () then Some () else None in
      let a = fst step in
      (* Get pvars, lvars, locs from the assertion *)
      let a_pvars, a_lvars, a_locs =
        (Asrt.pvars [ a ], Asrt.lvars [ a ], Asrt.locs [ a ])
      in
      let filter_vars = SS.union a_pvars (SS.union a_lvars a_locs) in

      (* From the subst, we take any pair that has any of those and collect
         the pvars, lvars, and alocs, from their values *)
      let s_pvars, s_lvars, s_locs =
        SVal.SESubst.fold subst
          (fun e v (s_pvars, s_lvars, s_locs) ->
            let pvars, lvars, locs =
              (Expr.pvars e, Expr.lvars e, Expr.locs e)
            in
            if
              Containers.SS.inter
                (List.fold_left SS.union SS.empty [ pvars; lvars; locs ])
                filter_vars
              <> SS.empty
            then
              ( SS.union s_pvars (Expr.pvars v),
                SS.union s_lvars (Expr.lvars v),
                SS.union s_locs (Expr.locs v) )
            else (s_pvars, s_lvars, s_locs))
          (SS.empty, SS.empty, SS.empty)
      in

      let subst_pp =
        match !Config.pbn with
        | false -> SVal.SESubst.pp
        | true ->
            SVal.SESubst.pp_by_need (SS.union a_pvars (SS.union a_lvars a_locs))
      in

      let pp_str_list = Fmt.(brackets (list ~sep:comma string)) in

      L.verbose (fun fmt ->
          fmt "Substs:\n%a\n%a\n%a" pp_str_list (SS.elements s_pvars)
            pp_str_list (SS.elements s_lvars) pp_str_list (SS.elements s_locs));

      let pp_astate =
        match !Config.pbn with
        | false -> pp_astate
        | true -> pp_astate_by_need s_pvars s_lvars s_locs
      in

      AssertionReport.to_loggable pp_astate subst_pp
        { step; subst; astate = AstateRec.from astate }
    in

    L.Parent.with_specific assertion_loggable
      L.Logging_constants.Content_type.assertion (fun assertion_id ->
        ignore assertion_id;
        let p, outs = step in
        let open Res_list.Syntax in
        let res_list =
          match (p : Asrt.atom) with
          | a when Option.is_some (Asrt.as_definedness a) ->
              let fact, e = Option.get (Asrt.as_definedness a) in
              let e =
                SVal.SESubst.subst_in_expr (domain_subst subst) ~partial:true e
              in
              Totality.check_proof_expression ~context:"Matched assertion"
                ~evaluate:(State.eval_expr state)
                ~assertion:(fun e -> State.assert_a state [ e ])
                (if fact then Expr.UnOp (Not, e) else e);
              Res_list.return astate
          | CorePred (a_id, e_ins, e_outs)
            when Option.is_none (Asrt.as_user_pred_name a_id) -> (
              let vs_ins = List.map (subst_in_expr_opt astate subst) e_ins in
              let failure = List.exists (fun x -> x = None) vs_ins in
              if failure then (
                Fmt.pr "I don't know all ins for %a????" Asrt.pp_atom p;
                if !Config.under_approximation then [] else resource_fail)
              else
                let vs_ins = List.map Option.get vs_ins in
                L.verbose (fun m ->
                    m "Executing consume: %s with ins: @[<h>%a@]" a_id
                      Fmt.(list ~sep:comma Expr.pp)
                      vs_ins);
                let** state'', vs_outs =
                  State.consume_core_pred a_id state vs_ins
                in
                (* Separate outs into direct matchables and others*)
                match
                  match_ins_outs_lists state'' subst step vs_outs e_outs
                with
                | Success state''' ->
                    Res_list.return
                      { state = state'''; preds; wands; pred_defs }
                | Abort fail_pf ->
                    (* TODO: why is this not EPure (fail_pf) ? *)
                    let error = StateErr.EAsrt ([], fail_pf) in
                    Res_list.error_with error
                | Vanish -> Res_list.vanish)
          | CorePred (cp_name, ins, outs) ->
              let pname = Option.get (Asrt.as_user_pred_name cp_name) in
              let les = ins @ outs in
              L.verbose (fun m -> m "Matching predicate assertion");
              (* Perform substitution in all predicate parameters *)
              L.verbose (fun fmt ->
                  fmt "ARGS: %a" Fmt.(list ~sep:comma Expr.pp) les);
              L.verbose (fun fmt -> fmt "SUBST:\n%a" SVal.SESubst.pp subst);
              let vs = List.map (subst_in_expr_opt astate subst) les in
              (* The in/out split is carried by the assertion's syntax. *)
              let vs_ins = List.map (subst_in_expr_opt astate subst) ins in
              let les_outs = outs in
              (* All of which must have survived substitution *)
              let failure = List.exists (fun x -> x = None) vs_ins in
              if failure then (
                L.verbose (fun m ->
                    m "Cannot match: not all in-parameters known");
                resource_fail)
              else
                let vs_ins = List.map Option.get vs_ins in
                L.verbose (fun m ->
                    m "Looking for ins: %a"
                      Fmt.(brackets (list ~sep:comma Expr.pp))
                      vs_ins);
                let consume_pred_res =
                  consume_pred ~no_auto_fold astate pname vs
                    ~fold_outs_info:(subst, step, les_outs)
                in
                if List.is_empty consume_pred_res then
                  L.verbose ~severity:Warning (fun m ->
                      m "Consume_pred vanished!");
                let++ astate', _ = consume_pred_res in
                astate'
          | Wand { lhs; rhs } ->
              if !Config.under_approximation then L.fail "Wand in under-approx";
              let les_outs =
                let pred = (MP.get_pred_def pred_defs (fst rhs)).pred in
                Pred.out_args pred (snd rhs)
              in
              let fold_outs_info = (subst, step, les_outs) in
              consume_wand ~fold_outs_info astate subst { lhs; rhs }
          (* Conjunction should not be here *)
          | Pure (BinOp (_, And, _)) ->
              raise (Failure "Match assertion: And: should have been reduced")
          (* Other pure assertions *)
          | Pure f -> (
              (* A proof command may have bound a logical variable since we
                 built the plan. Keep that binding and check f below. Relearning
                 it would add an exact equality even for numeric ==, which
                 accepts opposite signed zeros. *)
              let outs =
                if !Config.Verification.total then
                  List.filter
                    (function
                      | (Expr.LVar _ as u), _ -> not (SVal.SESubst.mem subst u)
                      | _ -> true)
                    outs
                else outs
              in
              let discharges =
                List.fold_left
                  (fun discharges (u, out) ->
                    let open Syntaxes.Result in
                    let* discharges in
                    (* Perform the substitution in the out *)
                    let* out =
                      SVal.SESubst.subst_in_expr_opt subst out
                      |> Result_utils.of_option ~none:()
                    in
                    let out =
                      (* This is a proposed witness, not authored syntax. Reduce
                         it to an available value before instantiating the
                         original assertion. The assertion must still match and
                         its retained expressions must still be defined; no
                         assumption is obtained from the proposal itself. *)
                      if !Config.Verification.total then
                        try Ok (State.eval_expr state out)
                        with State.Internal_State_Error _ -> Error ()
                      else Ok out
                    in
                    (* A speculative witness can be partial on an inapplicable
                       predicate alternative (e.g. an Array-only list field on
                       an Object). Reject that matching alternative without
                       asserting the witness or losing the caller state. *)
                    let* out = out in
                    (* Special case: learning len x when we know x *)
                    let discharges =
                      match u with
                      | Expr.UnOp (LstLen, u') -> (
                          match SVal.SESubst.get subst u' with
                          | None -> discharges
                          | Some out' ->
                              let new_discharges =
                                Expr.BinOp (out, Equal, UnOp (LstLen, out'))
                              in
                              new_discharges :: discharges)
                      | _ -> discharges
                    in
                    (* And add to e-subst *)
                    match SVal.SESubst.get subst u with
                    | None ->
                        SVal.SESubst.put subst u out;
                        Ok discharges
                    | Some out' when Expr.equal out out' -> Ok discharges
                    | Some out' ->
                        let new_discharge =
                          Expr.BinOp (out, ValueEqual, out')
                        in
                        Ok (new_discharge :: discharges))
                  (Ok []) outs
              in
              match discharges with
              | Error () -> resource_fail
              | Ok discharges ->
              (* To match a pure formula we must know all ins *)
              let opf = SVal.SESubst.subst_in_expr_opt subst f in
              match opf with
              | None ->
                  Fmt.failwith "Matching failure: do not know all ins for %a"
                    Expr.pp f
              | Some pf -> (
                  let discharges_pf =
                    List.fold_left Expr.Infix.( && ) Expr.true_ discharges
                  in
                  let discharges_pf =
                    Reduction.reduce_lexpr ~matching:true discharges_pf
                  in
                  let to_asrt = Expr.Infix.( && ) pf discharges_pf in
                  let result, model =
                    match on_rejection with
                    | Some _ when not !Config.under_approximation ->
                        let ok, model = State.assert_with_model state [ to_asrt ] in
                        ((if ok then Success state else Abort to_asrt), model)
                    | _ -> (cons_pure state to_asrt, None)
                  in
                  match result with
                  | Success new_state ->
                      Res_list.return
                        { state = new_state; preds; wands; pred_defs }
                  | Vanish -> Res_list.vanish
                  | Abort _ ->
                      let vs = State.unfolding_vals state [ pf ] in
                      let error = StateErr.EAsrt (vs, pf) in
                      Option.iter (fun save -> Option.iter (save error) model) on_rejection;
                      Res_list.error_with error))
          | Types les -> (
              let corrections =
                List.fold_left
                  (fun (ac : Expr.t list) (le, t) ->
                    let v_le = (subst_in_expr_opt astate subst) le in
                    let v_le : Expr.t =
                      match v_le with
                      | Some v_le -> v_le
                      | None -> raise (Failure "DEATH. match assertion Types")
                    in
                    match State.get_type state v_le with
                    | Some t' ->
                        if not (Type.equal t t') then Expr.false_ :: ac else ac
                    | None ->
                        BinOp (UnOp (TypeOf, v_le), Equal, Lit (Type t)) :: ac)
                  [] les
              in

              match corrections with
              | [] -> Res_list.return astate
              | _
                when !Config.Verification.total
                     && State.assert_a state corrections ->
                  Res_list.return astate
              | _ ->
                  if !Config.under_approximation then
                    (* In under-approx we try to assume the types hold*)
                    match State.assume_a ~matching:true state corrections with
                    | None -> Res_list.vanish
                    | Some state' ->
                        Res_list.return
                          { state = state'; wands; preds; pred_defs }
                  else
                    let les, _ = List.split les in
                    let les =
                      List.filter_map (subst_in_expr_opt astate subst) les
                    in
                    let conjunct = Expr.conjunct corrections in
                    let error = StateErr.EAsrt (les, conjunct) in
                    Res_list.error_with error)
          (* LTrue, LFalse, LEmp, LStar *)
          | _ -> raise (Failure "Illegal Assertion in Matching Plan")
        in
        (res_list, assertion_id))

  and match_assertion
      ?(no_auto_fold = false)
      (astate : t)
      (subst : SVal.SESubst.t)
      (step : MP.step) =
    match_assertion' ~no_auto_fold astate subst step |> fst

  and match_assertion_safely ?on_rejection ?(no_auto_fold = false) state subst step =
    try match_assertion' ?on_rejection ~no_auto_fold state subst step with
    | ( Gillian_result.Exc.Gillian_error _
      | Gillian_result.Exc.Gillian_internal_error _ ) as err
      when !Config.Verification.total -> raise err
    | err ->
        Definedness_match_exception.emit (fst step) err;
        let () =
          L.verbose (fun m ->
              m
                "WARNING: UNCAUGHT EXCEPTION IN MATCH ASSERTION: %s@\n\
                 Here's the backtrace: %s"
                (Printexc.to_string err)
                (Printexc.get_backtrace ()))
        in
        let res_list =
          if !Config.under_approximation then
            let () =
              L.verbose (fun m -> m "UX mode: vanishing despite exception!")
            in
            Res_list.vanish
          else
            match fst step with
            | Pure pf ->
                let { state = bstate; _ } = state in
                let vs = State.unfolding_vals bstate [ pf ] in
                Res_list.error_with (StateErr.EAsrt (vs, pf))
            | asrt ->
                let other_error =
                  StateErr.EOther
                    (Fmt.str "Uncaught exception while matching assertions %a"
                       Asrt.pp_atom asrt)
                in
                Res_list.error_with other_error
        in
        (res_list, None)

  and match_mp' ((on_atom, on_rejection, total_post) as on_failure)
      (s_states : search_state') : internal_mp_u_res =
    let s_states, errs_so_far = s_states in
    L.verbose (fun m ->
        m "Match MP: There are %d states left to consider."
          (List.length s_states));
    let ux = !Config.under_approximation in
    match s_states with
    | [] ->
        (* There are no more states to explore: in OX, it means we failed to match, in UX, it means there are not valid path we know about, we vanish. *)
        if ux then List_res.vanish else Error errs_so_far
    | ((astate, subst, mp), prev_id) :: rest_search_states -> (
        let () = L.set_previous ~force_none:true prev_id in
        match mp with
        | LabelStep (label, rest_mp) ->
            L.verbose (fun m ->
                m
                  "Reached LabelStep, about to complete substitution with \
                   vars: %a"
                  Fmt.(Dump.iter SS.iter nop string)
                  (snd label));
            complete_subst subst label;
            let current_state = ((astate, subst, rest_mp), prev_id) in
            match_mp' on_failure (current_state :: rest_search_states, errs_so_far)
        | Choice (left_mp, right_mp) ->
            L.verbose (fun m ->
                m "Reached a choice with 2 MPs: about to branch");
            let astate_copy = copy_astate astate in
            let subst_copy = SVal.SESubst.copy subst in
            let left_state = ((astate, subst, left_mp), prev_id) in
            let right_state = ((astate_copy, subst_copy, right_mp), prev_id) in
            match_mp' on_failure
              (left_state :: right_state :: rest_search_states, errs_so_far)
        | Finished posts ->
            (* We're done with matching of this case.
               In OX, we may stop, as we proved implication.
               In UX, we explore more as to extend coverage. *)
            let remaining_states =
              List.map
                (fun ((astate, subst, mp), _) ->
                  MatchResultReport.
                    { astate = AstateRec.from astate; subst; mp })
                rest_search_states
            in
            let _ =
              MatchResultReport.log
                (Success
                   {
                     remaining_states;
                     astate = AstateRec.from astate;
                     subst;
                     posts;
                   })
            in
            if ux then
              let other_paths =
                match match_mp' on_failure (rest_search_states, errs_so_far) with
                | Error _ -> failwith "match_mp' failed in UX!"
                | Ok other_paths -> other_paths
              in
              Ok ((astate, subst, posts) :: other_paths)
            else List_res.return (astate, subst, posts)
        | ConsumeStep (step, rest_mp) -> (
            match match_assertion_safely ?on_rejection astate subst step with
            | exception (Gillian_result.Exc.Gillian_error (AnalysisFailures _) as exn)
              when total_post && rest_search_states <> []
                   && Option.is_some (Asrt.as_definedness (fst step)) ->
                (* A different witness can short-circuit this expression.
                   Keep the original diagnostic unless another plan proves it. *)
                let bt = Printexc.get_raw_backtrace () in
                (match match_mp' on_failure (rest_search_states, errs_so_far) with
                | Ok (_ :: _) as success -> success
                | Ok [] | Error _
                | exception Gillian_result.Exc.Gillian_error (AnalysisFailures _) ->
                    Printexc.raise_with_backtrace exn bt)
            | res_list, assertion_id ->
            let successes, errors = Res_list.split res_list in
            match (!Config.under_approximation, successes, errors) with
            (* We start by handling the crash cases that should never happen *)
            | true, [], _ ->
                (* Vanished in UX *)
                match_mp' on_failure (rest_search_states, errs_so_far)
            | false, _, _ :: _ ->
                (* Matching failed in OX. We try the next case *)
                on_atom (fst step);
                let report =
                  MatchResultReport.Failure
                    {
                      astate = AstateRec.from astate;
                      cur_step = Some step;
                      subst;
                      errors;
                    }
                in
                let _ = MatchResultReport.log report in
                match_mp' on_failure (rest_search_states, errors @ errs_so_far)
            | _, [ state ], [] ->
                match_mp' on_failure
                  ( ((state, subst, rest_mp), assertion_id) :: rest_search_states,
                    errs_so_far )
            | false, [], [] ->
                L.verbose (fun m ->
                    m "Consumer yielded 0 branches in OX mode!!!");
                match_mp' on_failure (rest_search_states, errs_so_far)
            | false, states, [] -> (
                L.verbose (fun m ->
                    m "Consumer yielded >1 branches in OX mode: %d branches!!!"
                      (List.length states));
                (* We have obtained several branches. So there is a disjunction in the PFS.
                   All branches need to successfuly unify against this *)
                let all_next : internal_mp_u_res =
                  List.concat_map
                    (fun state ->
                      let state = copy_astate state in
                      let subst = SVal.SESubst.copy subst in
                      Res_list.of_list_res
                      @@ match_mp' on_failure
                           ( [ ((state, subst, rest_mp), assertion_id) ],
                             errs_so_far ))
                    states
                  |> Res_list.to_list_res
                in
                match all_next with
                | Ok res -> Ok res
                | Error errs ->
                    match_mp' on_failure (rest_search_states, errs @ errs_so_far))
            | true, first :: rem, _ ->
                let rem =
                  List.map
                    (fun state ->
                      ((state, SVal.SESubst.copy subst, rest_mp), assertion_id))
                    rem
                in
                match_mp' on_failure
                  (((first, subst, rest_mp), assertion_id) :: rem, errs_so_far))
        )

  and match_mp ?prev_id on_failure (s_states : search_state) : internal_mp_u_res =
    let s_states =
      let states, errs = s_states in
      let states = states |> List.map (fun state -> (state, prev_id)) in
      (states, errs)
    in
    match_mp' on_failure s_states

  and match_
      ?on_model
      ?(in_matching = false)
      (astate : t)
      (subst : SVal.SESubst.t)
      (mp : MP.t)
      (match_kind : match_kind) :
      (t * SVal.SESubst.t * post_res, err_t) Res_list.t =
    Owned_prefix_lifecycle.scope "match" ~state:astate (fun () ->
      `Assoc ["kind",match_kind_to_yojson match_kind;
        "substitution",SVal.SESubst.to_yojson subst]) @@ fun () ->
    (* Collect only syntax from the selected postcondition's own matching
       plan. Do not retain states, environments or recovered branches. *)
    let diagnostic =
      match match_kind with
      | Postcondition name
        when Sys.getenv_opt "GILLIAN_POSTCONDITION_DIAGNOSTIC" = Some name
             && !(Postcondition_diagnostic.reports) < 3 -> Some (name, ref [])
      | _ -> None
    in
    let on_failure atom =
      match diagnostic with
      | Some (_, atoms) when List.length !atoms < 6 && not (List.mem atom !atoms) ->
          atoms := atom :: !atoms
      | _ -> ()
    in
    (* A speculative rejection may be recovered or replaced. Only the exact
       surviving error can supply a model, never a structurally equal sibling. *)
    let models = ref [] in
    let on_rejection = Option.map (fun _ error model ->
      models := (error, model) :: !models) on_model in
    let total_post =
      match match_kind with
      | Postcondition _ -> !Config.Verification.total
      | _ -> false
    in
    let on_failure = (on_failure, on_rejection, total_post) in
    let astate_i = copy_astate astate in
    let subst_i = SVal.SESubst.copy subst in
    let can_fix recovery_state errs =
      List.exists
        (fun err ->
          State.can_fix err
          && (match err with
             | StateErr.EAsrt (_, pf) ->
                 (* Unfolding cannot make a state-proved false claim true. *)
                 not (State.assert_a recovery_state.state [ Expr.UnOp (Not, pf) ])
             | _ -> true))
        errs
    in

    let rec handle_ret ?prev_id ~fuel ~recovery_state ret =
      L.set_previous ~force_none:true prev_id;
      match ret with
      | Ok successes ->
          L.verbose (fun fmt -> fmt "Matcher.match_: Success (possibly empty)");
          Res_list.just_oks successes
      | Error errs
        when fuel > 0 && !Config.unfolding
             && Exec_mode.is_verification_exec !Config.current_exec_mode
             && (not in_matching) && can_fix recovery_state errs -> (
          L.verbose (fun fmt -> fmt "Matcher.match_: Failure");
          if !Config.under_approximation then
            L.fail "MATCHING ABORTED IN UX MODE???";
          let { state; _ } = recovery_state in
          let tactics = State.get_recovery_tactic state errs in
          L.verbose (fun m ->
              m
                "Match. Unable to match. About to attempt the following \
                 recovery tactic:\n\
                 %a"
                (Recovery_tactic.pp Expr.pp)
                tactics);
          match try_recovering (copy_astate recovery_state) tactics with
          | Error msg ->
              L.normal (fun m -> m "Match. Recovery tactic failed: %s" msg);
              Res_list.just_errors errs
          | Ok (sp, tactic) -> (
              let open Syntaxes.List in
              let recovery_report_id =
                let id = ref None in
                fun () ->
                  match !id with
                  | Some id -> id
                  | None ->
                      let num_results = List.length sp in
                      let astate = AstateRec.from astate in
                      let id' =
                        MatchRecoveryReport.(
                          log { astate; num_results; tactic })
                      in
                      let () = id := Some id' in
                      id'
              in
              let* astate = sp in
              match unfold_concrete_preds astate with
              | None ->
                  let error =
                    StateErr.EOther "Unfolding concrete value failed???"
                  in
                  Res_list.error_with error
              | Some (_, astate) ->
                  (* Matching consumes resources. Keep the fully recovered frame
                     for the next retry, rather than the original snapshot. *)
                  let recovery_state = copy_astate astate in
                  let subst'' = SVal.SESubst.copy subst_i in
                  let prev_id = recovery_report_id () in
                  let new_ret =
                    match_mp ?prev_id on_failure ([ (astate, subst'', mp) ], [])
                  in
                  handle_ret ?prev_id ~fuel:(fuel - 1) ~recovery_state new_ret))
      | Error errors ->
          L.verbose (fun fmt -> fmt "Matcher.match: Failure");
          Res_list.just_errors errors
    in
    MatchReport.as_parent
      { astate = AstateRec.from astate; subst; mp; match_kind }
      (fun _ ->
        let ret = match_mp on_failure ([ (astate, subst, mp) ], []) in
        let results = handle_ret ~fuel:10 ~recovery_state:astate_i ret in
        (match on_model, results with
        | Some save, [ Error error ] ->
            List.assq_opt error !models |> Option.iter save
        | _ -> ());
        (match diagnostic with
        | Some (name, atoms) when List.exists Result.is_error results ->
            Postcondition_diagnostic.emit name (List.rev !atoms)
        | _ -> ());
        results)

  and fold
      ?(in_matching = false)
      ?(additional_bindings = [])
      ~match_kind
      ~(state : t)
      (pred : MP.pred)
      (args : Expr.t list) : (t, err_t) Res_list.t =
    Owned_prefix_lifecycle.scope_if (Owned_prefix_lifecycle.focused pred.pred.pred_name)
      "fold" ~state (fun () -> `Assoc [
      "predicate",`String pred.pred.pred_name;"kind",match_kind_to_yojson match_kind;
      "arguments",`List (List.map Expr.to_yojson args)]) @@ fun () ->
    let pred_name = pred.pred.pred_name in
    matching_profile "fold" pred_name;
    if
      !Config.Verification.total
      && (pred.pred.pred_abstract || Option.is_some pred.pred.pred_guard)
    then
      Totality.unsupported
        (pred_name ^ " uses abstract or guarded predicate folding.");
    L.verbose (fun fmt -> fmt "Folding predicate: %s\n" pred_name);
    if pred.pred.pred_abstract then
      Fmt.failwith "Impossible: Folding abstract predicate %s" pred_name;
    L.verbose (fun m -> m "Predicate matching plan: %a" MP.pp pred.def_mp);
    let params = List.map (fun (x, _) -> x) pred.pred.pred_params in
    let param_bindings =
      if List.compare_lengths params args = 0 then List.combine params args
      else
        try List.combine (Pred.in_params pred.pred) args
        with Invalid_argument _ ->
          Fmt.failwith "invalid number of parameter while folding: %s%a"
            pred.pred.pred_name
            Fmt.(parens @@ hbox @@ list ~sep:comma Expr.pp)
            args
    in
    let param_bindings =
      List.map (fun (x, v) -> (Expr.PVar x, v)) param_bindings
    in
    let subst = SVal.SESubst.init (additional_bindings @ param_bindings) in
    let match_result = match_ ~in_matching state subst pred.def_mp match_kind in
    let open Res_list.Syntax in
    let** astate', subst', _ = match_result in
    let { preds = preds'; _ } = astate' in
    let arg_vs =
      if List.compare_lengths params args = 0 then args
      else
        let out_params = Pred.out_params pred.pred in
        let vs_outs =
          List.map
            (fun x ->
              match SVal.SESubst.get subst' (PVar x) with
              | Some v_x -> v_x
              | None ->
                  failwith "DEATH. Didnt learn all the outs while folding.")
            out_params
        in
        L.verbose (fun m ->
            m "Out parameters : @[<h>%a@]" Fmt.(list ~sep:comma Expr.pp) vs_outs);
        Pred.combine_ins_outs pred.pred args vs_outs
    in
    (* We extend the list of predicates with our newly folded predicate. *)
    Preds.extend ~pure:pred.pred.pred_pure preds' (pred_name, arg_vs);
    if Owned_prefix_lifecycle.focused pred_name then
      lifecycle "fold-produced" astate' (fun () -> `List (List.map Expr.to_yojson arg_vs));
    (* If the predicate has a guard, we also produce it in our state,
       otherwise we return the just current state *)
    match pred.pred.pred_guard with
    | None -> Res_list.return astate'
    | Some guard -> produce astate' subst' guard

  and unfold_concrete_preds (astate : t) : (SVal.SESubst.t option * t) option =
    let { preds; pred_defs; _ } = astate in

    let is_unfoldable_lit lit =
      match lit with
      | Loc _ | LList _ -> false
      | _ -> true
    in

    let should_unfold (pname, vs) =
      (* Find a predicate with only concrete args
         and without a guard. *)
      let pred = MP.get_pred_def pred_defs pname in
      (* Opaque resources remain owned across summary application. Explicit
         unfolds and High recovery still expose their complete alternatives. *)
      (not pred.pred.pred_nounfold)
      && Option.is_none pred.pred.pred_guard
      && Pred.in_args pred.pred vs
         |> List.for_all (fun in_arg ->
                match Expr.to_literal in_arg with
                | None -> false
                | Some lit -> is_unfoldable_lit lit)
    in

    let pred_to_unfold = Preds.pop preds should_unfold in
    match pred_to_unfold with
    | Some (name, vs) -> (
        let next_states = unfold astate name vs in
        match next_states with
        | [] -> None
        | [ Ok (subst, astate'') ] ->
            L.verbose (fun m ->
                m "unfold_concrete_preds WORKED. Unfolded: %s(@[<h>%a])" name
                  Fmt.(list ~sep:comma Expr.pp)
                  vs);
            Some (Some subst, astate'')
        | next_states -> (
            let oks =
              List.filter_map
                (function
                  | Ok x -> Some x
                  | _ -> None)
                next_states
            in
            match oks with
            | _ :: _ ->
                failwith
                  "Impossible: pred with concrete ins unfolded to multiple \
                   states."
            | [] ->
                let errs = List.map Result.get_error next_states in
                Fmt.failwith
                  "Impossible: pred with concrete ins and no guard failed to \
                   unfold with errors: %a"
                  Fmt.(Dump.list pp_err_t)
                  errs))
    | None -> Some (None, astate)

  and try_recovering (astate : t) (tactic : Expr.t Recovery_tactic.t) :
      (t list * recovery_tactic, string) result =
    Owned_prefix_lifecycle.scope "recovery" ~state:astate
      (fun () -> `Null) @@ fun () ->
    let open Syntaxes.Result in
    if !Config.under_approximation then
      L.fail "Recovery tactics not handled in UX mode";
    L.verbose (fun m -> m "Attempting to recover");
    let- fold_error =
      match tactic.try_fold with
      | Some fold_values -> (
          let pname, res = fold_guarded_with_vals astate fold_values in
          let pname = Option.value ~default:"!UNKNOWN!" pname in
          let successes, errors = Res_list.split res in
          match errors with
          | [] -> Ok (successes, Try_fold (pname, fold_values))
          | _ ->
              let error_string = Fmt.str "%a" Fmt.(Dump.list string) errors in
              Error error_string)
      | None ->
          L.verbose (fun m -> m "No fold recovery tactic");
          Error "None"
    in
    (* This matches the legacy behaviour *)
    let unfold_values = Option.value ~default:[] tactic.try_unfold in
    match unfold_with_vals' ~auto_level:`High astate unfold_values with
    | None ->
        Fmt.error "try_fold: %s\ntry_unfold: Automatic unfold failed" fold_error
    | Some (pname, next_states) ->
        let sp = List.map snd next_states in
        Ok (sp, Try_unfold (pname, unfold_values))

  let unfold_with_vals
      ~(auto_level : [ `High | `Low ])
      (astate : t)
      (vs : Expr.t list) : (SVal.SESubst.t * t) list option =
    unfold_with_vals' ~auto_level astate vs |> Option.map snd

  let rec rec_unfold
      ?(fuel = 10)
      (astate : t)
      (pname : string)
      (args : Expr.t list) : (t, err_t) Res_list.t =
    if fuel = 0 then
      if !Config.Verification.total then
        Totality.unsupported
          "recursive predicate unfolding exhausted its proof budget."
      else failwith "RECURSIVE UNFOLD: OUT OF FUEL"
    else
      let open Res_list.Syntax in
      let** _, astate = unfold astate pname args in
      let { preds; _ } = astate in
      match Preds.remove_by_name preds pname with
      | Some (pname, vs) -> rec_unfold ~fuel:(fuel - 1) astate pname vs
      | None -> Res_list.return astate

  let unfold_all (astate : t) (pname : string) : (t, err_t) Res_list.t =
    match Preds.remove_by_name astate.preds pname with
    | None -> Res_list.return astate
    | Some (pname, vs) -> rec_unfold astate pname vs

  module Wand_packaging = struct
    let non_empty_message =
      "The magic wand didn't swallow the whole footprint of its lhs. This \
       means it is very probably uninteresting. However, it doesn't mean that \
       the package does not hold! This is an error because it is probably a \
       mistake but it would not be unsound to continue."

    type package_state = {
      lhs_state : t;
      current_state : t;
      subst : SVal.SESubst.t;
    }

    let copy_package_state pstate =
      {
        lhs_state = copy_astate pstate.lhs_state;
        current_state = copy_astate pstate.current_state;
        subst = SVal.SESubst.copy pstate.subst;
      }

    let get_defs (pred : Pred.t) largs =
      if pred.pred_abstract || Option.is_some pred.pred_guard then
        [
          [
            Asrt.pred pred.pred_name (Pred.in_args pred largs)
              (Pred.out_args pred largs);
          ];
        ]
      else
        let unfolded_pred =
          Hashtbl.find_opt LogicPreprocessing.unfolded_preds pred.pred_name
        in
        let pred = Option.value ~default:pred unfolded_pred in
        List.map snd pred.pred_definitions

    let make_lhs_states ~pred_defs ~empty_state (lname, largs) =
      let open Syntaxes.List in
      let lhs_pred = (MP.get_pred_def pred_defs lname).pred in
      let subst =
        let params =
          List.map (fun (x, _) -> Expr.PVar x) lhs_pred.pred_params
        in
        let bindings = List.combine params largs in
        SVal.SESubst.init bindings
      in
      let* lhs_def = get_defs lhs_pred largs in
      let subst = SVal.SESubst.copy subst in
      let astate = copy_astate empty_state in
      let* produced = produce astate subst lhs_def in
      match produced with
      | Error _ -> []
      | Ok state ->
          let _, simplified = simplify_astate ~matching:true state in
          simplified

    let match_assertion astate subst step =
      (* We are in OX mode, matching must not branch. If it does, something is very wrong.
         Mainly because the substitution is performed in place.
         This function simplifies the return type of match-assertion: it returns a single outcome if it's a success. *)
      let res, _ =
        match_assertion_safely ~no_auto_fold:true astate subst step
      in
      let successes, errors = Res_list.split res in
      let r =
        match (successes, errors) with
        | [ x ], [] -> Ok x
        | [], errs -> Error errs
        | _ ->
            Fmt.failwith
              "Impossible: match-assertion branched in OX mode: %d successes \
               and %d errors"
              (List.length successes) (List.length errors)
      in
      r

    let make_pred_ins_table pred_tbl =
      let tbl = Hashtbl.create (Hashtbl.length pred_tbl) in
      Hashtbl.iter
        (fun pname pred ->
          Hashtbl.add tbl pname (Pred.ins_indexes pred.MP.pred))
        pred_tbl;
      tbl

    type split_answer = {
      init_subst : State.st;
      mp : MP.t;
      fold_outs_info : State.st * MP.step * string list * Expr.t list;
    }

    let matchables expr =
      let lvars =
        Expr.lvars expr |> SS.to_seq |> Seq.map (fun x -> Expr.LVar x)
      in
      let alocs =
        Expr.alocs expr |> SS.to_seq |> Seq.map Expr.loc_from_loc_name
      in
      Seq.append lvars alocs

    (* If we can't fully consume something from the lhs, maybe we can still consume a {b fragment} of it.
        This function tries to split the step into smaller steps, some of which can be consumed from the
        lhs and some from the current state.
        The way it behaves is complicated.
        For example let's say the core predicate [(x, []) ↦ [a, b]] (with 2 ins and 1 out) can be split into
       - [(x, [0]) ↦ [a]]
       - [(x, [1]) ↦ [b]]
       [State.split_core_pred_further] will return something of the form
       [ ([ [x, [0]], [x, [1]] ], [  {{ l-nth(PVar("0:0"), 0), l-nth(PVar("1:0"), 0) }}  ] ]
       Indicating that the new ins and how to learn the old outs.
       In particular, we learn the old out ([[a, b]]) by applying [λx. x[0]]
       to both the 0th out of the 0th new core pred (0:0)  and the 0th out of the 1st new core pred (1:0).
    *)
    let try_split_step ~subst ~astate ~errs (step : MP.step) :
        split_answer option =
      let open Syntaxes.Option in
      match (step, errs) with
      | (CorePred (cp_name, ins, outs), _), _
        when Option.is_some (Asrt.as_user_pred_name cp_name) ->
          let name = Option.get (Asrt.as_user_pred_name cp_name) in
          let MP.{ pred; def_mp; _ } = MP.get_pred_def astate.pred_defs name in
          let* () =
            if pred.pred_abstract || Option.is_some pred.pred_guard then None
            else Some ()
          in
          let in_params =
            Pred.in_params pred |> List.map (fun x -> Expr.PVar x)
          in
          (* The in/out split is carried by the assertion's syntax. *)
          let in_args =
            ins
            |> List.map (SVal.SESubst.subst_in_expr_opt subst)
            |> List.map Option.get
          in
          let init_subst =
            List.combine in_params in_args |> SVal.SESubst.init
          in
          let out_params = Pred.out_params pred in
          let out_args = outs in
          Some
            {
              mp = def_mp;
              init_subst;
              fold_outs_info = (subst, step, out_params, out_args);
            }
      | (CorePred (core_pred, ins, outs), _), [ err ] ->
          (* What we do here is simulate the idea that the core predicate is actually a folded core-predicate *)
          let kb =
            List.to_seq ins
            |> Seq.map (fun x -> subst_in_expr_opt astate subst x |> Option.get)
            |> Seq.fold_left
                 (fun acc x -> MP.KB.add_seq (matchables x) acc)
                 MP.KB.empty
          in
          let init_subst =
            MP.KB.to_seq kb |> Seq.map (fun x -> (x, x)) |> SVal.SESubst.of_seq
          in
          let out_params =
            List.mapi (fun i _ -> "out___" ^ string_of_int i) outs
          in
          (* Now we build our assertion *)
          let+ new_ins_l, new_outs_learn =
            let vs_ins =
              List.map
                (fun x -> subst_in_expr_opt astate subst x |> Option.get)
                ins
            in
            State.split_core_pred_further astate.state core_pred vs_ins err
          in
          let out_amount = List.length outs in
          let cp_amount = List.length new_ins_l in
          let all_new_outs =
            Array.init (cp_amount * out_amount) (fun _ ->
                Expr.LVar (LVar.alloc ()))
          in
          let pvar_subst =
            let seq =
              Seq.concat
              @@ Seq.init cp_amount (fun i ->
                     Seq.init out_amount (fun j ->
                         let id = Fmt.str "%d:%d" i j in
                         (Expr.PVar id, all_new_outs.((i * out_amount) + j))))
            in
            SVal.SESubst.of_seq seq
          in
          let new_cps =
            List.mapi
              (fun cp_i ins ->
                let outs =
                  List.init out_amount (fun o_i ->
                      all_new_outs.((cp_i * out_amount) + o_i))
                in
                Asrt.CorePred (core_pred, ins, outs))
              new_ins_l
          in
          let learning_equalities =
            List.map2
              (fun old_out new_out ->
                Asrt.Pure
                  (Expr.Infix.( == ) (Expr.PVar old_out)
                     (subst_in_expr pvar_subst new_out)))
              out_params new_outs_learn
          in
          let atoms = List.rev_append new_cps learning_equalities in
          let mp =
            let steps =
              MP.s_init_atoms
                ~preds:(make_pred_ins_table astate.pred_defs)
                kb atoms
              |> Result.get_ok
            in
            MP.of_step_list steps
          in
          { init_subst; mp; fold_outs_info = (subst, step, out_params, outs) }
      | _ -> None

    let match_ins_outs_lists
        (state : package_state)
        (subst : SVal.SESubst.t)
        (step : MP.step)
        (obtained : Expr.t list)
        (expected : Expr.t list) : (package_state, err_t list) Result.t =
      L.verbose (fun m ->
          m
            "About to match ins-outs after splitting!@\n\
             SUBST: %a@\n\
             OBTAINED: %a@\n\
             EXPECTED: %a@\n"
            SVal.SESubst.pp subst (Fmt.Dump.list Expr.pp) obtained
            (Fmt.Dump.list Expr.pp) expected);
      let open Syntaxes.List in
      let outs = snd step in
      let pvar_subst =
        List.mapi (fun i v -> (Expr.PVar (string_of_int i), v)) obtained
        |> SVal.SESubst.init
      in
      let outs =
        let+ u, e = outs in
        let se = SVal.SESubst.subst_in_expr pvar_subst ~partial:true e in
        let se = try Reduction.reduce_lexpr ~matching:true se with _ -> se in
        (u, se)
      in
      List.iter (fun (u, v) -> SVal.SESubst.put subst u v) outs;
      let expected =
        let+ e = expected in
        match SVal.SESubst.subst_in_expr_opt subst e with
        | None -> Fmt.failwith "Did not learn %a!" Expr.pp e
        | Some e -> e
      in
      List.fold_left2
        (fun acc vd od ->
          let open Syntaxes.Result in
          let* acc = acc in
          let equality = Expr.BinOp (vd, ValueEqual, od) in
          if
            State.assert_a state.lhs_state.state [ equality ]
            || State.assert_a state.current_state.state [ equality ]
          then Ok acc
          else
            (* TODO: why is this not EPure (equality) ? *)
            Error [ StateErr.EAsrt ([], equality) ])
        (Ok state) obtained expected

    let rec package_case_step
        { lhs_state; current_state; subst }
        (step : MP.step) : (package_state list, err_t list) Result.t =
      let open Syntaxes.Result in
      L.verbose (fun m ->
          m "Wand about to consume RHS step: %a" Asrt.pp_atom (fst step));
      (* States are modified in place unfortunately.. so we have to copy them just in case *)
      (* First we try to consume from the lhs_state *)
      let- lhs_errs =
        let subst = SVal.SESubst.copy subst in
        let+ new_lhs_state =
          match_assertion (copy_astate lhs_state) subst step
        in
        [ { lhs_state = new_lhs_state; current_state; subst } ]
      in
      (* If it fails, we try splitting the step and we try again *)
      let- split_errs =
        let split_option =
          try_split_step ~astate:lhs_state ~subst ~errs:lhs_errs step
        in
        match split_option with
        | Some { mp; init_subst; fold_outs_info } ->
            L.verbose (fun m ->
                m "We found a way to split, here is the MP:@\n%a" MP.pp mp);
            let temporary_state =
              {
                lhs_state = copy_astate lhs_state;
                current_state = copy_astate current_state;
                subst = init_subst;
              }
            in
            let* states = package_mp mp temporary_state in
            let old_subst, step, out_params, expected = fold_outs_info in
            Result_utils.map_bind
              (fun state ->
                let obtained =
                  List.map
                    (fun x ->
                      match SVal.SESubst.get state.subst (PVar x) with
                      | Some x -> x
                      | None -> Fmt.failwith "Did not learn %s ??" x)
                    out_params
                in
                let+ state =
                  match_ins_outs_lists state old_subst step obtained expected
                in
                { state with subst = old_subst })
              states
        | None -> Error []
      in
      L.verbose (fun m ->
          m
            "Wand: failed to consume from LHS! Going to try and consume from \
             current state!");
      let- current_errs =
        let matching_outcome = match_assertion current_state subst step in
        match matching_outcome with
        | Ok new_current_state ->
            Ok [ { lhs_state; current_state = new_current_state; subst } ]
        | Error errs when !Config.unfolding && List.exists State.can_fix errs
          -> (
            (* We go with the usual tactic of trying to unfold.
               Careful, after that we need *all* cases to be successful!
               That is the insight from the Viper paper correcting their old error
               "Sound automation of magic wands" *)
            let tactics = State.get_recovery_tactic current_state.state errs in
            L.verbose (fun m ->
                m
                  "Trying to recover failing on the current state, obtained \
                   recovery tactics: %a"
                  (Recovery_tactic.pp Expr.pp)
                  tactics);
            let unfold_values = Option.value ~default:[] tactics.try_unfold in
            match
              unfold_with_vals ~auto_level:`High current_state unfold_values
            with
            | None -> Error []
            | Some current_states ->
                L.verbose (fun m -> m "Successfully unfolded! Let's continue!");
                let should_copy =
                  match current_states with
                  | _ :: _ :: _ -> true
                  | _ -> false
                in
                Result_utils.map_bind
                  (fun (_, current_state) ->
                    let lhs_state, subst =
                      if should_copy then
                        (copy_astate lhs_state, SVal.SESubst.copy subst)
                      else (lhs_state, subst)
                    in
                    let+ new_current_state =
                      match_assertion current_state subst step
                    in
                    { lhs_state; current_state = new_current_state; subst })
                  current_states)
        | Error errs ->
            L.verbose (fun m -> m "Cannot recover!");
            Error errs
      in
      L.verbose (fun m -> m "Couldn't consume from anywhere!!");
      Error (lhs_errs @ split_errs @ current_errs)

    and package_mp mp (state : package_state) :
        (package_state list, err_t list) Result.t =
      let open List_res.Syntax in
      match mp with
      | MP.LabelStep _ -> L.fail "Labeled in wand RHS, can't handle that yet!"
      | Finished (Some _) -> L.fail "Finished with posts in wand RHS!"
      | Finished None -> List_res.return state
      | Choice (left_mp, right_mp) ->
          let ( let- ) = Result_utils.bind_error in
          let state_copy = copy_package_state state in
          L.verbose (fun m -> m "Trying the left-hand-side first");
          let- left_errs = package_mp left_mp state in
          L.verbose (fun m ->
              m "Left-hand-side failed, trying right-hand-side!");
          let- right_errs = package_mp right_mp state_copy in
          Error (left_errs @ right_errs)
      | ConsumeStep (step, rest_mp) ->
          let* state = package_case_step state step in
          package_mp rest_mp state

    let astate_sure_is_nonempty (astate : t) =
      State.sure_is_nonempty astate.state

    let package_wand (astate : t) (wand : Wands.wand) : (t, err_t) List_res.t =
      let open Syntaxes.Result in
      if !Config.under_approximation then
        Fmt.failwith "Wand packaging not handled in UX mode";
      (* First, we create a state that matches the lhs,
         trying to unfold the content if possible. *)
      let lhs_states =
        make_lhs_states
          ~empty_state:(clear_resource (copy_astate astate))
          ~pred_defs:astate.pred_defs wand.lhs
      in
      let rpred = MP.get_pred_def astate.pred_defs (fst wand.rhs) in
      (* let lpred = MP.get_pred_def astate.pred_defs (fst wand.lhs) in *)
      let rhs_mp =
        if Option.is_some rpred.pred.pred_guard then
          L.fail "Magic Wand rhs is guarded!";
        rpred.def_mp
      in
      let subst =
        let rparams =
          List.map (fun (x, _) -> Expr.PVar x) rpred.pred.pred_params
        in
        L.verbose (fun m ->
            m "RPARAMS: %a; RARGS: %a" (Fmt.Dump.list Expr.pp) rparams
              (Fmt.Dump.list Expr.pp) (snd wand.rhs));
        let all_bindings = List.combine rparams (snd wand.rhs) in
        let in_bindings = Pred.in_args rpred.pred all_bindings in
        SVal.SESubst.init in_bindings
      in
      let start_states =
        match lhs_states with
        | [] -> failwith "wand lhs is False!"
        | first :: rest ->
            let rest_pack_states =
              List.map
                (fun lhs_state ->
                  {
                    lhs_state;
                    current_state = copy_astate astate;
                    subst = SVal.SESubst.copy subst;
                  })
                rest
            in
            let first_pack_state =
              { lhs_state = first; current_state = astate; subst }
            in
            first_pack_state :: rest_pack_states
      in
      L.verbose (fun m ->
          m "About to start consuming rhs of wand. Currently %d search states"
            (List.length start_states));
      let final_states =
        List.fold_left
          (fun acc state ->
            let* acc = acc in
            let+ case = package_mp rhs_mp state in
            case @ acc)
          (Ok []) start_states
      in
      let* states = final_states in
      let all_res =
        List.map
          (fun state ->
            if astate_sure_is_nonempty state.lhs_state then (
              (* Note that failing here is optional. Packaging the wand anyway is correct,
                 though it would almost certainly lead to a verification error.
                 If this behaviour ever comes an issue, it could be deactivate through a feature flag. *)
              L.normal (fun m ->
                  m
                    "Error: AN LHS STATE WAS NOT ENTIRELY DEPLETED, THE MAGIC \
                     WAND IS NON INTERESTING");
              Error [ StateErr.EOther non_empty_message ])
            else Ok state.current_state)
          states
      in
      Result_utils.all all_res
  end

  let package_wand t wand =
    match Wand_packaging.package_wand t wand with
    | Ok [] -> failwith "WAND VANISHED???"
    | r -> r
end
