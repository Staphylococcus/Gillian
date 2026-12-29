open Containers
open Location
module DL = Debugger_log

module type S = sig
  type heap_t
  type m_err
  type annot

  module SPState : PState.S with type heap_t = heap_t and type m_err_t = m_err

  type state = SPState.t

  module SState :
    SState.S with type t = SPState.state_t and type heap_t = heap_t

  module SAInterpreter :
    G_interpreter.S
      with type vt = Expr.t
       and type st = SVal.SESubst.t
       and type store_t = SStore.t
       and type state_t = state
       and type heap_t = heap_t
       and type state_err_t = SPState.err_t
       and type annot = annot

  module SMatcher : Matcher.S with type state_t = SPState.state_t

  type t
  type prog_t = (annot, int) Prog.t
  type proc_tests = (string * t) list [@@deriving to_yojson]

  val start_time : float ref
  val reset : unit -> unit

  val verify_prog :
    ?cases:Total_cases.t ->
    init_data:SPState.init_data ->
    prog_t ->
    bool ->
    SourceFiles.t option ->
    unit Gillian_result.t

  val init_proc :
    init_data:SPState.init_data ->
    prog_t ->
    string ->
    SAInterpreter.result_t SAInterpreter.cont_func list

  val postprocess_files : SourceFiles.t option -> unit

  module Debug : sig
    val prepare_tests_for_prog : init_data:SPState.init_data -> prog_t -> int * int

    val get_tests_for_prog : init_data:SPState.init_data -> prog_t -> proc_tests

    val analyse_result :
      t -> Logging.Report_id.t -> SAInterpreter.result_t -> bool
  end
end

module Make
    (SState :
      SState.S
        with type vt = SVal.M.t
         and type st = SVal.SESubst.t
         and type store_t = SStore.t)
    (SPState :
      PState.S
        with type state_t = SState.t
         and type init_data = SState.init_data)
    (PC : ParserAndCompiler.S)
    (External : External.T(PC.Annot).S) =
struct
  module L = Logging
  module SSubst = SVal.SESubst
  module SState = SState
  module SPState = SPState

  module SAInterpreter =
    G_interpreter.Make (SVal.M) (SVal.SESubst) (SStore) (SPState) (PC)
      (External)

  module Normaliser = Normaliser.Make (SPState)

  type state = SPState.t
  type heap_t = SPState.heap_t
  type m_err = SPState.m_err_t
  type annot = PC.Annot.t

  module SMatcher = SPState.SMatcher

  let print_success_or_failure success =
    (if success then Fmt.(pr "%a" (styled `Green string) "Success\n")
     else Fmt.(pr "%a" (styled `Red string) "Failure\n"));
    Format.print_flush ()

  let print_vanish () =
    Fmt.(pr "%a" (styled `Yellow string) "Vanished\n");
    Format.print_flush ()

  let yojson_of_expr_set set =
    `List (List.map Expr.to_yojson (Expr.Set.elements set))

  type post_plan = {
    prepared : MP.post_plans option;
    for_bindings : SS.t -> MP.post_plans option;
  }

  (* The debugger sees the initial plan, before any branch binds witnesses. *)
  let post_plan_to_yojson plan =
    Option.fold ~none:`Null ~some:(fun p -> MP.to_yojson p.MP.initial) plan.prepared

  type t = {
    name : string;
    id : int * int;
    params : string list;
    pre_state : SPState.t;
    post_mp : post_plan;
    verifier_scope : Spec.verifier_scope_binding option;
    final_locals : Spec.verifier_scope_binding list;
    post_loc : Location.t option;
    flag : Flag.t option;
    entry_rank : Expr.t option;
    spec_vars : Expr.Set.t; [@to_yojson yojson_of_expr_set]
  }
  [@@deriving to_yojson]

  type prog_t = (annot, int) Prog.t
  type proc_tests = (string * t) list

  let proc_tests_to_yojson tests =
    `List
      (tests
      |> List.map (fun (name, test) -> `List [ `String name; to_yojson test ]))

  let global_results = VerificationResults.make ()
  let start_time = ref (Unix.gettimeofday ())

  let check_final_locals case bindings =
    try Spec.validate_final_locals case bindings
    with Invalid_argument why -> Totality.unsupported why

  let reset () =
    VerificationResults.reset global_results;
    SAInterpreter.reset_call_graph ()

  let preparing ?part cases kind name id loc f =
    let report = Total_cases.preparation_exception ?part cases kind name id in
    try f () with
    | Smt.SMT_unknown when Option.is_some cases ->
        let error = Gillian_result.Error.OperationError "Required solver query unresolved" in
        report error;
        raise (Gillian_result.Exc.Gillian_error error)
    | Gillian_result.Exc.Gillian_error error as exn ->
        let bt = Printexc.get_raw_backtrace () in
        report error;
        Printexc.raise_with_backtrace exn bt
    | Failure msg ->
        let msg =
          Fmt.str "Preprocessing %s failed during normalisation\n%s" name msg
        in
        let error =
          Gillian_result.Error.make_analysis_failures ~is_preprocessing:true
            ?loc msg
        in
        report error;
        raise (Gillian_result.Exc.Gillian_error error)

  (* A preparation query can interrupt one expansion. Its original slot
     already owns the reason. Keep preparing independent cases. *)
  let prepare_expansion cases f =
    match f () with
    | tests -> tests
    | exception Gillian_result.Exc.Gillian_error (OperationError _)
      when Option.is_some cases -> []

  let testify
      ?cases
      ?source_case
      ?preparation_origin
      ?verifier_scope
      ?(final_locals = [])
      ?entry_rank
      ~(init_data : SPState.init_data)
      (func_or_lemma_name : string)
      (preds : (string, MP.pred) Hashtbl.t)
      (pred_ins : (string, int list) Hashtbl.t)
      (name : string)
      (params : string list)
      (id : int)
      (pre : Asrt.t located)
      (posts : Asrt.t located list)
      (flag : Flag.t option)
      (label : (string * SS.t) option)
      (to_verify : bool) :
      (t option * (Asrt.t located * Asrt.t located list
        * Spec.verifier_scope_binding option) option) list =
    let kind = if Option.is_none flag then Total_cases.Lemma else Procedure in
    let pvars = SS.of_list params in
    (* Keep the same inputs fixed during normalization and matching.
       Predicate locals introduced by expansion are not caller inputs. *)
    let inputs =
      match cases, source_case with
      | Some inventory, _ -> Total_cases.inputs inventory kind name id
      | None, Some s -> LogicPreprocessing.procedure_inputs s
      | None, None when !Config.Verification.total -> Asrt.lvars (fst pre)
      | None, None -> SS.empty
    in
    let test_of_normalised_state id' (ss_pre, subst) =
      (if kind = Procedure then
         let actual = SStore.domain (SPState.get_store ss_pre) in
         let reject reason x =
           raise (Gillian_result.Exc.analysis_failure ~is_preprocessing:true
                    ~in_target:name ?loc:(snd pre)
                    (Fmt.str "%s input %s in normalized store" reason x))
         in
         Option.iter (reject "Undeclared") (SS.min_elt_opt (SS.diff actual pvars));
         Option.iter (reject "Missing") (SS.min_elt_opt (SS.diff pvars actual)));
      (* Freeze the entry measure using the same normalization as the
         precondition, before clearing the lemma's parameter store. *)
      let entry_rank =
        Option.map
          (fun rank ->
            let rank = SSubst.subst_in_expr subst ~partial:true rank in
            Totality.check_proof_expression ~context:"Entry variant"
              ~evaluate:(SPState.eval_expr ss_pre)
              ~assertion:(fun condition ->
                SPState.assert_a ss_pre [ condition ])
              rank;
            SPState.eval_expr ss_pre rank)
          entry_rank
      in
      (* Step 2 - spec_vars = lvars(pre)\dom(subst) -U- alocs(range(subst)) *)
      let lvars =
        SS.fold
          (fun x acc -> Expr.Set.add (Expr.LVar x) acc)
          (SS.union inputs (SS.filter Names.is_spec_var_name (Asrt.lvars (fst pre))))
          Expr.Set.empty
      in
      let subst_dom = SSubst.domain subst None in
      let alocs =
        SSubst.fold subst
          (fun _ v_val acc ->
            match v_val with
            | ALoc _ -> Expr.Set.add v_val acc
            | _ -> acc)
          Expr.Set.empty
      in
      let spec_vars = Expr.Set.union (Expr.Set.diff lvars subst_dom) alocs in
      (if Preparation_provenance.field_framed () then
        Preparation_provenance.snapshot_fields preparation_origin ~id:(id,id')
          ~phase:"normalized-state"
          ~prepare:(fun()->
            ignore(Linked_program_capture.Codec.inspect subst);
            let bindings=SSubst.to_list subst in
            List.iter(fun(key,value)->ignore(Preparation_provenance.expr key);
              ignore(Preparation_provenance.expr value))bindings)
          ["pre",(fun()->Preparation_provenance.located pre);
           "state",(fun()->Preparation_provenance.guarded_state
             ~projection:(ss_pre.SPState.state,ss_pre.preds,ss_pre.wands)
             ~assertions:(fun()->SPState.to_assertions ss_pre)
             ~to_json:(fun()->SPState.to_yojson ss_pre));
           "substitution",(fun()->SSubst.to_yojson subst);
           "posts",(fun()->Preparation_provenance.posts posts)]
      else Preparation_provenance.snapshot preparation_origin ~id:(id, id')
        ~phase:"normalized-state" (fun () ->
          ignore (Linked_program_capture.Codec.inspect subst);
          let bindings = SSubst.to_list subst in
          List.iter (fun (key, value) ->
            ignore (Preparation_provenance.expr key);
            ignore (Preparation_provenance.expr value)) bindings;
          `Assoc [
            "pre", Preparation_provenance.located pre;
            "state", Preparation_provenance.guarded_state
              ~projection:(ss_pre.SPState.state, ss_pre.preds, ss_pre.wands)
              ~assertions:(fun () -> SPState.to_assertions ss_pre)
              ~to_json:(fun () -> SPState.to_yojson ss_pre);
            "substitution", SSubst.to_yojson subst;
            "posts", Preparation_provenance.posts posts;
          ]));
      (* Step 3 - postconditions to symbolic states *)
      L.verbose (fun m ->
          m
            "Processing one postcondition of %s with label %a and spec_vars: \
             @[<h>%a@].@\n\
             Original Pre:@\n\
             %a\n\
             Symb State Pre:@\n\
             %a@\n\
             Subst:@\n\
             %a@\n\
             Posts (%d):@\n\
             %a"
            name
            Fmt.(
              option ~none:(any "None") (fun ft (s, e) ->
                  Fmt.pf ft "[ %s; %a ]" s (iter ~sep:comma SS.iter string) e))
            label
            Fmt.(iter ~sep:comma Expr.Set.iter Expr.pp)
            spec_vars Asrt.pp (fst pre) SPState.pp ss_pre SSubst.pp subst
            (List.length posts)
            Fmt.(list ~sep:(any "@\n") Asrt.pp)
            (List.map fst posts));
      let subst =
        SSubst.filter subst (fun e _ ->
            match e with
            | PVar _ -> false
            | _ -> true)
      in
      let posts =
        List.filter_map
          (fun (p, loc) ->
            let substituted = SSubst.substitute_asrt subst ~partial:true p in
            let reduced = Reduction.reduce_assertion ~inputs substituted in
            if Simplifications.admissible_assertion reduced then
              Some (reduced, loc)
            else None)
          posts
      in
      (* Normalisation can also eliminate the last alternative without
         unfolding. Only surviving posts need the verifier's scope equality. *)
      let verifier_scope =
        match posts with
        | [] -> None
        | _ ->
            Option.map
              (Spec.map_verifier_scope (SSubst.subst_in_expr subst ~partial:true))
              verifier_scope
      in
      let final_locals = List.map
          (Spec.map_verifier_scope (SSubst.subst_in_expr subst ~partial:true))
          final_locals in
      if final_locals <> [] then
        check_final_locals
          (Spec.s_init ?ss_verifier_scope:verifier_scope
            (SPState.to_assertions ss_pre, snd pre) posts None
            (Option.get flag) to_verify) final_locals;
      let verification_posts =
        match verifier_scope with
        | None -> posts
        | Some _ ->
            Spec.verifier_posts
              (Spec.s_init ?ss_verifier_scope:verifier_scope pre posts None
                 (Option.get flag) to_verify)
      in
      let verification_posts = Spec.final_local_posts final_locals verification_posts in
      if not to_verify then
        let pre' =
          MP.retain_precondition_guards ~original:(fst pre)
            ~bindings:(SSubst.to_list subst)
            (SPState.to_assertions ss_pre)
        in
        (None, Some ((pre', snd pre), posts, verifier_scope))
      else
        (* Step 4 - create a matching plan for the postconditions and s_test *)
        let () =
          L.verbose (fun fmt -> fmt "Creating MPs for posts of %s" name)
        in
        let pvar_params =
          List.fold_left
            (fun acc x -> Expr.Set.add (Expr.PVar x) acc)
            Expr.Set.empty params
        in
        let known_matchables =
          Expr.Set.add (PVar Names.return_variable)
            (Expr.Set.union pvar_params spec_vars)
        in
        let known_matchables =
          match Spec.verifier_scope_source verifier_scope with
          | None -> known_matchables
          | Some source -> Expr.Set.add (PVar source) known_matchables
        in
        let known_matchables = List.fold_left
          (fun known binding -> Expr.Set.add binding.Spec.vsb_source known)
          known_matchables final_locals in
        let existentials =
          Option.fold ~none:Expr.Set.empty
            ~some:(fun (_, exs) ->
              SS.fold
                (fun x acc -> Expr.Set.add (LVar x) acc)
                exs Expr.Set.empty)
            label
        in
        let known_matchables = Expr.Set.union known_matchables existentials in
        let simple_posts =
          List.map (fun (post, _) -> (post, (label, None))) verification_posts
        in
        let plan known = MP.init_post known pred_ins simple_posts in
        let prepared = Result.to_option (plan known_matchables) in
        L.verbose (fun m -> m "END of STEP 4@\n");
        match prepared with
        | None when not !Config.Verification.total ->
            let exc =
              let msg =
                Fmt.str
                  "Failed to create matching plan for post-condition of %s" name
              in
              let loc =
                List.fold_left
                  (fun acc (_, loc) ->
                    match (acc, loc) with
                    | Some l, Some l' -> Some (Location.merge l l')
                    | Some l, None | None, Some l -> Some l
                    | None, None -> None)
                  None posts
              in
              Gillian_result.Exc.analysis_failure ?loc ~is_preprocessing:true
                msg
            in
            raise exc
        | _ ->
            (* Proof commands can supply the only inputs for a plan. Replan
               from each final state's bindings, even when an initial plan
               exists, so exact aliases take precedence over numeric ==. *)
            let for_bindings =
              if not !Config.Verification.total then fun _ -> prepared
              else
                let candidates =
                  List.fold_left
                    (fun names (post, _) -> SS.union names (Asrt.lvars post))
                    SS.empty verification_posts
                  |> SS.filter (fun x ->
                         not (Expr.Set.mem (LVar x) known_matchables))
                in
                fun bindings ->
                  let added = SS.inter candidates bindings in
                  if SS.is_empty added then prepared
                  else
                    let known =
                      SS.fold
                        (fun x acc -> Expr.Set.add (LVar x) acc)
                        added known_matchables
                    in
                    match plan known with
                    | Ok mp -> Some mp
                    | Error _ -> prepared
            in
            let pre' =
              MP.retain_precondition_guards ~original:(fst pre)
                ~bindings:(SSubst.to_list subst)
                (SPState.to_assertions ss_pre)
            in
            let ss_pre =
              match flag with
              (* Lemmas should not have stores when being proven *)
              | None ->
                  let empty_store = SStore.init [] in
                  SPState.set_store ss_pre empty_store
              | Some _ -> ss_pre
            in
            let post_loc =
              List.fold_left
                (fun acc (_, loc) ->
                  match (acc, loc) with
                  | None, None -> None
                  | Some l, None | None, Some l -> Some l
                  | Some l1, Some l2 -> Some (Location.merge l1 l2))
                None posts
            in
            let test =
              {
                name;
                id = (id, id');
                params;
                pre_state = ss_pre;
                post_mp = { prepared; for_bindings };
                verifier_scope;
                final_locals;
                flag;
                entry_rank;
                spec_vars;
                post_loc;
              }
            in
            (if Reduction.preparation_profile_enabled
                && Sys.getenv_opt "GILLIAN_VERIFY_BODY_STACK_TARGET" = Some name then
              L.normal (fun m -> m "PREPARED_POST_PLAN name=%s case=(%d,%d)@\n%a@\nEND_PREPARED_POST_PLAN"
                name id id' (Fmt.option ~none:(Fmt.any "<deferred>") MP.pp)
                (Option.map (fun p -> p.MP.initial) prepared)));
            (if Preparation_provenance.field_framed () then
              Preparation_provenance.snapshot_fields preparation_origin ~id:test.id
                ~phase:"test-created" ~prepare:(fun()->())
                ["state",(fun()->Preparation_provenance.guarded_state
                   ~projection:(ss_pre.SPState.state,ss_pre.preds,ss_pre.wands)
                   ~assertions:(fun()->SPState.to_assertions ss_pre)
                   ~to_json:(fun()->SPState.to_yojson ss_pre));
                 "posts",(fun()->Preparation_provenance.posts posts);
                 "verification_posts",(fun()->Preparation_provenance.posts verification_posts);
                 "entry_rank",(fun()->Preparation_provenance.optional_expr entry_rank)]
            else Preparation_provenance.snapshot preparation_origin ~id:test.id
              ~phase:"test-created" (fun () ->
                `Assoc [
                  "state", Preparation_provenance.guarded_state
                    ~projection:(ss_pre.SPState.state, ss_pre.preds, ss_pre.wands)
                    ~assertions:(fun () -> SPState.to_assertions ss_pre)
                    ~to_json:(fun () -> SPState.to_yojson ss_pre);
                  "posts", Preparation_provenance.posts posts;
                  "verification_posts", Preparation_provenance.posts verification_posts;
                  "entry_rank", Preparation_provenance.optional_expr entry_rank;
                ]));
            (Some test, Some ((pre', snd pre), posts, verifier_scope))
    in
    Gillian_result.with_target func_or_lemma_name @@ fun () ->
    prepare_expansion cases @@ fun () ->
    (* Keep returned errors outside the handler: they already carry a reason. *)
    let infeasible = ref None in
    let normalized =
      preparing cases kind name id (snd pre) (fun () ->
          Normaliser.normalise_assertion ~kind ~inputs ~init_data ~pred_defs:preds
            ~on_infeasible:(fun reason -> infeasible := Some reason)
            ~on_loss:(Total_cases.preparation_error cases kind name id)
            ~pvars (fst pre))
    in
    match cases, normalized with
    | Some inventory, (Error _ | Ok []) ->
        (match !infeasible, normalized with
        | Some why, _ -> Total_cases.infeasible inventory kind name id why
        | None, Error why -> Total_cases.preparation_error cases kind name id why
        | None, Ok _ -> Total_cases.preparation_error cases kind name id "No normalized states");
        Preparation_provenance.normalised preparation_origin ~to_verify (fun () -> 0)
          (if Result.is_error normalized then "error" else "empty");
        []
    | None, Error _ when !Config.Verification.total ->
        Preparation_provenance.normalised preparation_origin ~to_verify (fun () -> 0) "error";
        Totality.unsupported
          (name
         ^ " precondition could not be normalized; proof coverage is \
            incomplete.")
    | None, Error _ ->
        Preparation_provenance.normalised preparation_origin ~to_verify (fun () -> 0) "error";
        [ (None, None) ]
    | None, Ok [] when !Config.Verification.total ->
        Preparation_provenance.normalised preparation_origin ~to_verify (fun () -> 0) "empty";
        Totality.unsupported (name ^ " has no normalized precondition cases.")
    | _, Ok normalised_assertions ->
        Preparation_provenance.normalised preparation_origin ~to_verify
          (fun () -> List.length normalised_assertions) "ok";
        if to_verify then
          Total_cases.prepare cases kind name id (List.length normalised_assertions);
        List.mapi
          (fun part state ->
            try
              preparing ~part cases kind name id (snd pre) (fun () ->
                  test_of_normalised_state part state)
            with Gillian_result.Exc.Gillian_error (OperationError _)
              when Option.is_some cases -> (None, None))
          normalised_assertions

  let testify_sspec
      ?cases
      ~init_data
      (spec_name : string)
      (preds : MP.preds_tbl_t)
      (pred_ins : (string, int list) Hashtbl.t)
      (name : string)
      (params : string list)
      (id : int)
      (sspec : Spec.st) : (t option * Spec.st option) list =
    let ( let+ ) x f = List.map f x in
    let final_locals = List.filter_map (fun (proc,source,target) ->
      if proc = name then Some Spec.{vsb_source=Expr.PVar source;
                                    vsb_target=Expr.LVar target}
      else None) !Config.Verification.proof_final_locals in
    preparing cases Procedure name id (snd sspec.ss_pre) (fun () ->
        check_final_locals sspec final_locals);
    let+ stest, sspec' =
      testify ?cases ~source_case:sspec
        ?preparation_origin:(Preparation_provenance.origin "procedure" name sspec)
        ?verifier_scope:sspec.ss_verifier_scope
        ~final_locals
        ?entry_rank:
          (if !Config.Verification.total then sspec.ss_variant else None)
        ~init_data spec_name preds pred_ins name params id sspec.ss_pre
        sspec.ss_posts (Some sspec.ss_flag)
        (MP.summary_label sspec)
        sspec.ss_to_verify
    in
    let sspec' =
      Option.map
        (fun (pre, posts, ss_verifier_scope) ->
          { sspec with ss_pre = pre; ss_posts = posts; ss_verifier_scope })
        sspec'
    in
    (stest, sspec')

  let testify_spec
      ?cases
      ~init_data
      (spec_name : string)
      (preds : MP.preds_tbl_t)
      (pred_ins : (string, int list) Hashtbl.t)
      (spec : Spec.t) : t list * Spec.t =
    Spec.validate_raw_args spec;
    if Option.is_some spec.spec_raw_args &&
       (not !Config.Verification.total || spec.spec_name = !Config.entry_point) then
      Totality.unsupported "raw argument interfaces require total verification of a non-entry helper.";
    List.iter
      (fun (s : Spec.st) ->
        Spec.validate_verifier_scope s;
        if Option.is_some s.ss_verifier_scope &&
           (not spec.spec_to_verify || spec.spec_name = !Config.entry_point) then
          invalid_arg "Verifier scope metadata requires a verified non-main body")
      spec.spec_sspecs;
    if not spec.spec_to_verify then ([], spec)
    else
      (* Direct verifier callers can bypass logic preprocessing. *)
      let () = LogicPreprocessing.validate_source_posts spec in
      L.verbose (fun m ->
          m
            ("-------------------------------------------------------------------------@\n"
           ^^ "Creating symbolic tests for procedure %s: %d cases\n"
           ^^ "-------------------------------------------------------------------------"
            )
            spec.spec_name
            (List.length spec.spec_sspecs));
      let _, tests, spec_sspecs =
        List.fold_left
          (fun (id, tests, sspecs) sspec ->
            let tests_and_specs =
              testify_sspec ?cases ~init_data spec_name preds pred_ins spec.spec_name
                (Spec.input_params spec) id sspec
            in
            let new_tests, new_specs =
              List.fold_left
                (fun (nt, ns) (t, s) ->
                  let nt =
                    match t with
                    | Some test -> test :: nt
                    | None -> nt
                  in
                  let ns =
                    match s with
                    | Some spec -> spec :: ns
                    | None -> ns
                  in
                  (nt, ns))
                ([], []) tests_and_specs
            in
            (id + 1, new_tests @ tests, new_specs @ sspecs))
          (0, [], []) spec.spec_sspecs
      in
      (* A wholly infeasible group has no executable tests and never supplies a
       summary. Retain its declaration for call resolution. *)
      let new_spec =
        if Option.is_some cases && spec_sspecs = [] then spec
        else { spec with spec_sspecs }
      in
      L.verbose (fun m -> m "Simplified SPECS:@\n@[%a@]@\n" Spec.pp new_spec);
      (tests, new_spec)

  let testify_lemma
      ?cases
      ?entry_rank
      ~init_data
      (preds : MP.preds_tbl_t)
      (pred_ins : (string, int list) Hashtbl.t)
      (lemma : Lemma.t) : t list * Lemma.t =
    if
      !Config.Verification.total
      && (Option.is_none lemma.lemma_proof || lemma.lemma_specs = [])
    then
      Totality.unsupported
        (lemma.lemma_name ^ " requires a nonempty checked lemma proof.");
    let tests_and_specs =
      List.mapi
        (fun index (Lemma.{ lemma_hyp; lemma_concs; lemma_spec_variant = _ } as spec) ->
          let to_verify = Option.is_some lemma.lemma_proof in
          testify ?cases
            ?preparation_origin:(Preparation_provenance.origin "lemma" lemma.lemma_name spec)
            ?entry_rank ~init_data lemma.lemma_name preds pred_ins
            lemma.lemma_name lemma.lemma_params
            (if !Config.Verification.total then index else 0) lemma_hyp lemma_concs None
            None to_verify)
        lemma.lemma_specs
      |> List.concat
    in
    let tests, specs =
      List.fold_left
        (fun (test_acc, spec_acc) (test_opt, spec_opt) ->
          let test_acc =
            match test_opt with
            | Some t -> t :: test_acc
            | None -> test_acc
          in
          let spec_acc =
            match spec_opt with
            | Some (lemma_hyp, lemma_concs, _) ->
                Lemma.
                  {
                    lemma_hyp;
                    lemma_concs;
                    lemma_spec_variant = lemma.lemma_variant;
                  }
                :: spec_acc
            | None -> spec_acc
          in
          (test_acc, spec_acc))
        ([], []) tests_and_specs
    in
    let () =
      match specs with
      | [] when Option.is_none cases ->
          raise
            (Failure
               (Printf.sprintf "Could not testify lemma %s" lemma.lemma_name))
      | _ -> ()
    in
    (tests, if specs = [] then lemma else { lemma with lemma_specs = specs })

  let mixed_order_limit = 32

  (* Give each attempt its own state and substitution. Only the original
     match can supply a diagnostic model. Successful retries discard it. *)
  let match_post ?on_model state subst name (plans : MP.post_plans) =
    let kind = Matcher.Postcondition name in
    match plans.alternatives () with
    | Seq.Nil -> SPState.matches ?on_model state subst plans.initial kind
    | Seq.Cons _ as first ->
        let attempt ?on_model mp =
          SPState.matches ?on_model (SPState.copy state) (SSubst.copy subst) mp kind
        in
        let rec retry rejected fuel = function
          | Seq.Nil -> rejected ()
          | Seq.Cons _ when fuel = 0 ->
              Totality.unsupported "Mixed witness search limit reached."
          | Seq.Cons (next, rest) -> (
              match attempt (next ()) with
              | Some false
              | exception Gillian_result.Exc.Gillian_error (AnalysisFailures _) ->
                  retry rejected (fuel - 1) (rest ())
              | result -> result)
        in
        (match attempt ?on_model plans.initial with
        | Some false -> retry (fun () -> Some false) mixed_order_limit first
        | exception (Gillian_result.Exc.Gillian_error (AnalysisFailures _) as exn) ->
            let bt = Printexc.get_raw_backtrace () in
            retry (fun () -> Printexc.raise_with_backtrace exn bt)
              mixed_order_limit first
        | result -> result)

  let analyse_result ?on_model (subst : SSubst.t) (test : t) (state : SPState.t) :
      bool option =
    (* TODO: ASSUMING SIMPLIFICATION DOES NOT BRANCH HERE *)
    let _, states = SPState.simplify state in
    match states with
    | [] ->
        L.normal (fun m -> m "Analysis result: vanished during simplification");
        None
    | _ :: _ :: _ -> failwith "Simplification branched???"
    | [ state ] -> (
        let subst = SSubst.copy subst in

        let bindings = SPState.get_spec_vars state in
        let post_mp =
          match test.post_mp.for_bindings bindings with
          | Some mp -> mp
          | None ->
              Totality.unsupported
                (Fmt.str "No postcondition matching plan for %s with the final state's bindings."
                   test.name)
        in
        SS.iter
          (fun x ->
            if not (SSubst.mem subst (LVar x)) then
              SSubst.add subst (LVar x) (LVar x))
          bindings;

        L.verbose (fun m ->
            m "Analyse result: About to match one postcondition of %s. post: %a"
              test.name MP.pp post_mp.initial);

        match match_post ?on_model state subst test.name post_mp with
        | None ->
            let () =
              L.normal (fun m ->
                  m "Analysis result: vanished during post match")
            in
            None
        | Some matching_result ->
            L.normal (fun m ->
                m "Analysis result: Postcondition %a"
                  (fun ft b ->
                    Fmt.string ft
                    @@ if b then "matched successfully" else "not matchable")
                  matching_result);
            VerificationResults.set_result global_results test.name test.id
              matching_result;
            Some matching_result)

  let make_post_subst (test : t) (post_state : SPState.t) : SSubst.t =
    let subst_lst =
      List.map (fun e -> (e, e)) (Expr.Set.elements test.spec_vars)
    in
    let params_subst_lst = SStore.bindings (SPState.get_store post_state) in
    let params_subst_lst =
      List.map (fun (x, v) -> (Expr.PVar x, v)) params_subst_lst
    in
    let subst = SSubst.init (subst_lst @ params_subst_lst) in
    subst

  let analyse_final_state check test final_state :
      (unit, Gillian_result.Error.analysis_failure) result =
    (* Never seed an absent final-store PVar or let this check vanish in the
       ordinary simplification/matching None path. Defined undefined is present. *)
    let bindings = SStore.bindings (SPState.get_store final_state) in
    let mem source = List.mem_assoc source bindings in
    let sources = match Spec.require_verifier_scope_source test.verifier_scope ~mem with
      | Error _ as error -> error
      | Ok () -> Spec.require_final_local_sources test.final_locals ~mem in
    match sources with
    | Error msg ->
        VerificationResults.set_result global_results test.name test.id false;
        L.normal (fun m -> m "VERIFICATION FAILURE: %s" msg);
        Fmt.pr "f @?";
        let diagnostic = Gillian_result.Error.make_analysis_failure ?loc:test.post_loc msg in
        Total_cases.record check (Failed { diagnostic; model = None });
        Error diagnostic
    | Ok () ->
    let subst = make_post_subst test final_state in
    let model = ref None in
    let on_model = Option.map (fun _ m -> model := Some m) check in
    match analyse_result ?on_model subst test final_state with
    | None when !Config.Verification.total ->
        Total_cases.record check Vanished;
        Totality.unsupported "Final state lost during simplification or postcondition matching."
    | None ->
        Total_cases.record check Vanished;
        let () =
          L.normal (fun m ->
              m "(VACUOUS) VERIFICATION SUCCESS: Spec %s %a vanished\n"
                test.name
                (Fmt.Dump.pair Fmt.int Fmt.int)
                test.id)
        in
        let () = Fmt.pr "v @?" in
        Ok ()
    | Some true ->
        Total_cases.record check Passed;
        let () =
          L.normal (fun m ->
              m "VERIFICATION SUCCESS: Spec %s %a terminated successfully\n"
                test.name
                (Fmt.Dump.pair Fmt.int Fmt.int)
                test.id)
        in
        let () = Fmt.pr "s @?" in
        Ok ()
    | Some false ->
        let msg = "Couldn't satisfy postcondition" in
        let () =
          L.normal (fun m ->
              m "VERIFICATION FAILURE in spec %s %a: %s\n" test.name
                (Fmt.Dump.pair Fmt.int Fmt.int)
                test.id msg)
        in
        let () = Fmt.pr "f @?" in
        let e =
          Gillian_result.Error.make_analysis_failure ?loc:test.post_loc msg
        in
        Total_cases.record check (Failed { diagnostic = e; model = !model });
        Error e

  (* Passive early diagnostics: bounded formatting, no error-state dump and
     no changes to interpreter results. Eight reports per native process. *)
  let execution_failure_diagnostic_count = ref 0

  let log_execution_failure name (case_index, case_part) proc proc_idx loc errors
      error_state =
    if !execution_failure_diagnostic_count < 8 then (
      incr execution_failure_diagnostic_count;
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
          Fmt.(list ~sep:(any "; ") SAInterpreter.Logging.pp_err)
            formatter errors;
          Format.pp_print_flush formatter ();
          false
        with
        | Diagnostic_full -> true
        | _ -> Buffer.clear buffer;
            Buffer.add_string buffer "diagnostic formatting unavailable";
            true
      in
      let callable =
        if proc <> "i__isCallable"
           || Sys.getenv_opt "GILLIAN_RECOVERY_SELECTION_PROFILE" <> Some "1"
        then ""
        else
          let category =
            try
              match SStore.get (SPState.get_store error_state) "l" with
              | Some (Expr.Lit (Loc name)) ->
                  List.assoc_opt name
                    [ ("$lap_push", "push"); ("$lsp_concat", "concat");
                      ("$lfp_call", "function-call");
                      ("$lop_hasOwnProperty", "has-own");
                      ("$larr_isArray", "is-array") ]
                  |> Option.value ~default:"other-literal-location"
              | Some (Expr.ALoc _ | Expr.LVar _) -> "dynamic"
              | Some _ -> "non-location"
              | None -> "unavailable"
            with _ -> "unavailable"
          in
          " callableArg=" ^ category
      in
      L.normal (fun m ->
          m "NATIVE_EXECUTION_FAILURE spec=%s id=(%d,%d) proc=%s command=%d%a%s report=%d/8 errors=%d truncated=%b further_reports_suppressed_after_limit=true: %s"
            name case_index case_part proc proc_idx Location.pp_full loc
            callable
            !execution_failure_diagnostic_count
            (List.length errors) truncated (Buffer.contents buffer)))

  let analyse_proc_result ?check test flag ?parent_id result : unit Gillian_result.t =
    match (result : SAInterpreter.result_t) with
    | Exec_res.RFail { proc; proc_idx; error_state; errors; loc } ->
        log_execution_failure test.name test.id proc proc_idx loc errors error_state;
        L.verbose (fun m ->
            m
              "VERIFICATION FAILURE: Procedure %s, Command %d\n\
               Spec %s %a\n\
               @[<v 2>State:@\n\
               %a@]@\n\
               @[<v 2>Errors:@\n\
               %a@]@\n"
              proc proc_idx test.name
              (Fmt.Dump.pair Fmt.int Fmt.int)
              test.id SPState.pp error_state
              Fmt.(list ~sep:(any "@\n") SAInterpreter.Logging.pp_err)
              errors);
        Fmt.pr "f @?";
        let errors =
          errors
          |> List.map @@ fun e ->
             let msg = Fmt.str "%a" SAInterpreter.Logging.pp_err e in
             Gillian_result.Error.make_analysis_failure ?loc msg
        in
        List.iter (fun diagnostic ->
          Total_cases.record check (Failed { diagnostic; model = None })) errors;
        Error (Gillian_result.Error.AnalysisFailures errors)
    | Exec_res.RSucc { flag = fl; final_state; last_report; loc; _ } -> (
        if Some fl <> test.flag then (
          let msg =
            Fmt.str "Terminated with flag %s instead of %s" (Flag.str fl)
              (Flag.str flag)
          in
          L.normal (fun m ->
              m "VERIFICATION FAILURE in spec %s %a: %s\n" test.name
                (Fmt.Dump.pair Fmt.int Fmt.int)
                test.id msg);
          Fmt.pr "f @?";
          let diagnostic = Gillian_result.Error.make_analysis_failure ?loc msg in
          Total_cases.record check (Failed { diagnostic; model = None });
          Error (Gillian_result.Error.AnalysisFailures [ diagnostic ]))
        else
          let parent_id =
            match parent_id with
            | None -> last_report
            | id -> id
          in
          DL.log (fun m ->
              m "Match: setting parent to %a"
                (Fmt.option L.Report_id.pp)
                parent_id);
          L.Parent.with_id parent_id @@ fun () ->
          let store = SPState.get_store final_state in
          let scope_source = Spec.verifier_scope_source test.verifier_scope in
          let () =
            SStore.filter_map_inplace store (fun x v ->
                if x = Names.return_variable || Some x = scope_source
                   || List.exists (fun b -> b.Spec.vsb_source = Expr.PVar x) test.final_locals
                   || List.mem x test.params then Some v
                else None)
          in
          match analyse_final_state check test final_state with
          | Ok () -> Ok ()
          | Error e -> Error (Gillian_result.Error.AnalysisFailures [ e ]))

  let analyse_proc_results check
      (test : t)
      (flag : Flag.t)
      (rets : SAInterpreter.result_t list) : unit Gillian_result.t =
    let execution = Total_cases.execution_result check in
    if rets = [] && Result.is_error execution then execution
    else if rets = [] && !Config.Verification.total then
      Gillian_result.operation_error
        "Incomplete totality proof: no completed procedure outcomes"
    else if rets = [] then (
      print_vanish ();
      Ok ())
    else
      let result =
        List.fold_left
          (fun acc ret ->
            let res = Total_cases.analyse check (fun () ->
                analyse_proc_result ?check test flag ret) in
            Gillian_result.merge acc res)
          execution rets
      in
      print_success_or_failure (Result.is_ok result);
      result

  let analyse_lemma_results check (test : t) (rets : SPState.t list) :
      unit Gillian_result.t =
    let execution = Total_cases.execution_result check in
    if rets = [] && Result.is_error execution then execution
    else if rets = [] && !Config.Verification.total then
      Gillian_result.operation_error
        "Incomplete total proof: lemma produced no outcomes"
    else if rets = [] then (
      print_vanish ();
      Ok ())
    else
      let result =
        List.fold_left
          (fun acc final_state ->
            let result = Total_cases.analyse check (fun () ->
                let final_state = SPState.set_store final_state (SStore.init []) in
                match analyse_final_state check test final_state with
                | Ok () -> Ok ()
                | Error e -> Error (Gillian_result.Error.AnalysisFailures [e])) in
            Gillian_result.merge acc result)
          execution rets
      in
      print_success_or_failure (Result.is_ok result);
      result

  (* FIXME: This function name is very bad! *)
  let verify_up_to_procs (prog : annot MP.prog) (test : t) : annot MP.prog =
    (* Printf.printf "Inside verify with a test for %s\n" test.name; *)
    match test.flag with
    | Some _ ->
        let msg = "Verifying one spec of procedure " ^ test.name ^ "... " in
        L.normal (fun fmt -> fmt "%s" msg);
        Fmt.pr "%s@?" msg;
        (* Reset coverage for every procedure in verification *)
        { prog with coverage = Hashtbl.create 1 }
    | None -> raise (Failure "Debugging lemmas unsupported!")

  let verify check (prog : annot MP.prog) (test : t) : unit Gillian_result.t =
    (* Keep memo entries through evaluation and all procedure/lemma POST work.
       Completed cases, rejected POSTs and exceptions share this boundary;
       result/dependency tables and every persistent identity remain untouched. *)
    Fun.protect
      ~finally:(fun () ->
        Smt.clear_query_caches ();
        Simplifications.clear_cache ())
    @@ fun () ->
    Gillian_result.with_target test.name @@ fun () ->
    Owned_prefix_lifecycle.with_root ~target:test.name ~case_id:test.id
      ~state:test.pre_state @@ fun () ->
    let state = test.pre_state in

    (* Printf.printf "Inside verify with a test for %s\n" test.name; *)
    match test.flag with
    | Some flag ->
        let prog = verify_up_to_procs prog test in
        let open Syntaxes.Result in
        let* prog, state =
          if not !Config.Verification.total then Ok (prog, state)
          else
            let spec = Totality.spec (Prog.get_proc_exn prog.prog test.name) in
            let variant = Totality.variant spec in
            let rank = test.entry_rank in
            if
              Option.fold ~none:true
                ~some:(fun rank ->
                  SPState.get_type state rank = Some Type.IntType
                  && SPState.assert_a state
                       [ ProofDependencies.nonnegative rank ])
                rank
            then
              let state =
                Option.fold ~none:state
                  ~some:(fun rank ->
                    SPState.add_spec_vars state (Expr.lvars rank))
                  rank
              in
              let totality =
                Some { Totality.name = test.name; variant; entry_rank = rank }
              in
              Ok ({ prog with totality }, state)
            else
              Error
                (Gillian_result.Error.make_analysis_failures
                   ("Procedure " ^ test.name
                  ^ " entry variant is not a natural integer"))
        in
        let rets =
          Verify_body_stack.with_body ~target:test.name ~case_id:test.id (fun () ->
          SAInterpreter.evaluate_proc
            (fun x -> x)
            prog test.name test.params state)
        in
        L.verbose (fun m ->
            m "Verification: Concluded evaluation: %d obtained results.%a@\n"
              (List.length rets) SAInterpreter.Logging.pp_result rets);
        analyse_proc_results check test flag rets
    | None -> (
        let lemma = Prog.get_lemma_exn prog.prog test.name in
        match lemma.lemma_proof with
        | None ->
            if !Config.lemma_proof then
              Gillian_result.operation_error
                (Fmt.str "Lemma %s WITHOUT proof" test.name)
            else Ok () (* It's already correct *)
        | Some proof -> (
            let recursive =
              ProofDependencies.recursive_lemmas prog.prog test.name
            in
            let open Syntaxes.Result in
            let* prog, state =
              if not (SS.mem test.name recursive) then Ok (prog, state)
              else
                match test.entry_rank with
                | Some rank
                  when SPState.get_type state rank = Some Type.IntType
                       && SPState.assert_a state
                            [ ProofDependencies.nonnegative rank ] ->
                    (* Logical variables in the captured measure must survive
                       simplification throughout the proof. *)
                    let state = SPState.add_spec_vars state (Expr.lvars rank) in
                    let lemma_induction =
                      Some
                        ProofDependencies.
                          { name = test.name; entry_rank = rank }
                    in
                    Ok ({ prog with lemma_induction }, state)
                | _ ->
                    let msg =
                      "Lemma " ^ test.name
                      ^ " entry variant is not a natural integer"
                    in
                    Error (Gillian_result.Error.make_analysis_failures msg)
            in
            ProofDependencies.check_lemma ~proved:prog.proved_lemmas
              ~induction:prog.lemma_induction prog.prog test.name;
            let msg = "Verifying lemma " ^ test.name ^ "... " in
            L.normal (fun fmt -> fmt "%s" msg);
            Fmt.pr "%s@?" msg;
            let lemma_evaluation_results =
              SAInterpreter.evaluate_lcmds prog proof state
            in
            let successes, errors = Res_list.split lemma_evaluation_results in
            (* Remove only the checked infeasibility marker (EInfeasibleUnfold)
               in total mode: it is an expected outcome of explicit unfolds,
               not a proof failure. Ordinary errors and a wholly vanished
               lemma (empty successes) still reject via analyse_lemma_results. *)
            let errors =
              if !Config.Verification.total then
                List.filter
                  (function
                    | StateErr.EInfeasibleUnfold _ -> false
                    | _ -> true)
                  errors
              else errors
            in
            match errors with
            | [] -> analyse_lemma_results check test successes
            | _ ->
                let errors =
                  errors
                  |> List.map @@ fun e ->
                     let msg = Fmt.str "%a" SPState.pp_err e in
                     Gillian_result.Error.make_analysis_failure msg
                in
                let execution = Total_cases.execution_result check in
                List.iter (fun diagnostic ->
                    Total_cases.record check (Failed { diagnostic; model = None }))
                  errors;
                print_success_or_failure false;
                Gillian_result.merge execution
                  (Error (Gillian_result.Error.AnalysisFailures errors))))

  let pred_extracting_visitor =
    object
      inherit [_] Visitors.reduce
      inherit Visitors.Utils.ss_monoid

      method! visit_CorePred _ name _ _ =
        match Asrt.as_user_pred_name name with
        | Some pred_name -> SS.singleton pred_name
        | None -> SS.empty

      method! visit_Fold _ pred_name _ _ = SS.singleton pred_name
      method! visit_Unfold _ pred_name _ _ _ = SS.singleton pred_name
      method! visit_GUnfold _ pred_name = SS.singleton pred_name
    end

  let filter_internal_preds (prog : annot MP.prog) (pred_names : SS.t) =
    SS.filter
      (fun pred_name ->
        let pred = Prog.get_pred_exn prog.prog pred_name in
        not pred.pred_internal)
      pred_names

  let lemma_extracting_visitor =
    object
      inherit [_] Visitors.reduce
      inherit Visitors.Utils.ss_monoid
      method! visit_ApplyLem _ lemma_name _ _ = SS.singleton lemma_name
    end

  let filter_internal_lemmas (prog : annot MP.prog) (lemma_names : SS.t) =
    SS.filter
      (fun lemma_name ->
        let lemma = Prog.get_lemma_exn prog.prog lemma_name in
        not lemma.lemma_internal)
      lemma_names

  let record_proc_dependencies proc_name (prog : annot MP.prog) =
    let proc = Prog.get_proc_exn prog.prog proc_name in
    let preds_used =
      filter_internal_preds prog (pred_extracting_visitor#visit_proc () proc)
    in
    let lemmas_used =
      filter_internal_lemmas prog (lemma_extracting_visitor#visit_proc () proc)
    in
    SS.iter
      (Call_graph.add_proc_pred_use SAInterpreter.call_graph proc_name)
      preds_used;
    SS.iter
      (Call_graph.add_proc_lemma_use SAInterpreter.call_graph proc_name)
      lemmas_used

  let record_lemma_dependencies lemma_name (prog : annot MP.prog) =
    let lemma = Prog.get_lemma_exn prog.prog lemma_name in
    let preds_used =
      filter_internal_preds prog (pred_extracting_visitor#visit_lemma () lemma)
    in
    let lemmas_used =
      filter_internal_lemmas prog
        (lemma_extracting_visitor#visit_lemma () lemma)
    in
    SS.iter
      (Call_graph.add_lemma_pred_use SAInterpreter.call_graph lemma_name)
      preds_used;
    SS.iter
      (Call_graph.add_lemma_call SAInterpreter.call_graph lemma_name)
      lemmas_used

  let record_preds_used_by_pred pred_name (prog : annot MP.prog) =
    let pred = Prog.get_pred_exn prog.prog pred_name in
    let preds_used =
      filter_internal_preds prog (pred_extracting_visitor#visit_pred () pred)
    in
    SS.iter
      (Call_graph.add_pred_call SAInterpreter.call_graph pred_name)
      preds_used

  let check_previously_verified prev_results cur_verified =
    Option.fold ~none:true
      ~some:(fun res ->
        VerificationResults.check_previously_verified
          ~printer:print_success_or_failure res cur_verified)
      prev_results

  let get_tests_to_verify
      ?cases
      ~init_data
      (prog : prog_t)
      (pnames_to_verify : SS.t)
      (lnames_to_verify : SS.t) : annot MP.prog * t list * t list =
    Preparation_provenance.preparing ~procedures:pnames_to_verify
      ~lemmas:lnames_to_verify @@ fun () ->
    (* Prepare raw siblings once so test generation and execution can share
       the same predicate plans through init_prog below. *)
    let preds = LogicPreprocessing.predicates_for_planning prog.preds in
    let prog = { prog with preds } in
    let ipreds = MP.init_preds prog.preds in
    match ipreds with
    | Error (e, loc) ->
        let msg =
          Fmt.str "Creation of matching plans for predicates failed:@\n %a@\n@?"
            MP.pp_err_ e
        in
        raise
          (Gillian_result.Exc.analysis_failure ~is_preprocessing:true ?loc msg)
    | Ok preds ->
        let pred_ins =
          Hashtbl.fold
            (fun name (pred : MP.pred) pred_ins ->
              Hashtbl.add pred_ins name (Pred.ins_indexes pred.pred);
              pred_ins)
            preds
            (Hashtbl.create Config.medium_tbl_size)
        in

        (* STEP 1: Get the specs to verify *)
        Fmt.pr "Obtaining specs to verify...\n@?";
        let specs_to_verify =
          List.filter
            (fun (spec : Spec.t) ->
              SS.mem spec.spec_name pnames_to_verify
              && not (Total_cases.rejected_inputs cases spec.spec_name))
            (Prog.get_specs ~prefer_procedure_specs:!Config.Verification.total prog)
        in

        (* STEP 2: Convert specs to symbolic tests *)
        (* Printf.printf "Converting symbolic tests from specs: %f\n" (cur_time -. start_time); *)
        let tests : t list =
          List.concat_map
            (fun (spec : Spec.t) ->
              let tests, new_spec =
                testify_spec ?cases ~init_data spec.spec_name preds pred_ins spec
              in
              let proc = Prog.get_proc_exn prog spec.spec_name in
              Hashtbl.replace prog.procs proc.proc_name
                { proc with proc_spec = Some new_spec };
              tests)
            specs_to_verify
        in

        (* STEP 3: Get the lemmas to verify *)
        Fmt.pr "Obtaining lemmas to verify...\n@?";
        let lemmas_to_verify =
          List.filter
            (fun (lemma : Lemma.t) -> SS.mem lemma.lemma_name lnames_to_verify)
            (Prog.get_lemmas prog)
        in

        (* STEP 4: Convert lemmas to symbolic tests *)
        (* Printf.printf "Converting symbolic tests from lemmas: %f\n" (cur_time -. start_time); *)
        let lemmas_to_verify =
          List.sort
            (fun (l1 : Lemma.t) l2 ->
              Stdlib.compare l1.lemma_name l2.lemma_name)
            lemmas_to_verify
        in
        let tests' : t list =
          List.concat_map
            (fun (lemma : Lemma.t) ->
              let recursive =
                ProofDependencies.recursive_lemmas prog lemma.lemma_name
              in
              let entry_rank =
                if SS.mem lemma.lemma_name recursive then lemma.lemma_variant
                else None
              in
              let tests, new_lemma =
                testify_lemma ?cases ?entry_rank ~init_data preds pred_ins lemma
              in
              Hashtbl.replace prog.lemmas lemma.lemma_name new_lemma;
              tests)
            lemmas_to_verify
        in

        Fmt.pr "Obtained %d symbolic tests in total\n@?"
          (List.length tests + List.length tests');

        L.verbose (fun m ->
            m
              ("@[-------------------------------------------------------------------------@\n"
             ^^ "UNFOLDED and SIMPLIFIED SPECS and LEMMAS@\n%a@\n%a"
             ^^ "@\n\
                 -------------------------------------------------------------------------@]"
              )
              Fmt.(list ~sep:(any "@\n") Spec.pp)
              (Prog.get_specs ~prefer_procedure_specs:!Config.Verification.total prog)
              Fmt.(list ~sep:(any "@\n") Lemma.pp)
              (Prog.get_lemmas prog));

        (* STEP 4: Create matching plans for specs and predicates *)
        (* Printf.printf "Creating matching plans: %f\n" (cur_time -. start_time); *)
        let selected_total_procs =
          if !Config.Verification.total && not !Config.Verification.closed_entry
          then Some pnames_to_verify
          else None
        in
        let unavailable =
          let without_tests names tests =
            List.fold_left (fun names test -> SS.remove test.name names) names tests
          in
          Option.map (fun _ ->
              (without_tests pnames_to_verify tests,
               without_tests lnames_to_verify tests')) cases
        in
        let prog' =
          MP.init_prog ~preds_tbl:preds ?selected_total_procs ?unavailable prog
        in
        (* STEP 5: Determine static dependencies and add to call graph *)
        List.iter (fun test -> record_proc_dependencies test.name prog') tests;
        List.iter (fun test -> record_lemma_dependencies test.name prog') tests';
        Hashtbl.iter
          (fun pred_name _ -> record_preds_used_by_pred pred_name prog')
          prog'.preds;
        if Preparation_provenance.enabled () then
          Preparation_provenance.finish ~procedure_tests:(List.length tests)
            ~lemma_tests:(List.length tests');
        (prog', tests', tests)

  let check_closed_entry_shape (prog : prog_t) proc =
      let spec = Totality.spec proc in
      if Option.is_some spec.spec_raw_args then
        Totality.unsupported "closed entry/initializer cannot declare raw argument inputs.";
      (* Concrete fresh names are an implementation detail, represented by
         abstract fresh identities in this execution. Neither the program nor
         its postcondition may guess the concrete allocator's next name. *)
      let check_names names =
        if SS.exists Names.is_lloc_name names then
          Totality.unsupported
            "closed entry cannot name a generated concrete location."
      in
      List.iter
        (fun (s : Spec.st) ->
          List.iter (fun (a, _) -> check_names (Asrt.clocs a)) s.ss_posts)
        spec.spec_sspecs;
      Hashtbl.iter
        (fun _ (pred : Pred.t) ->
          List.iter
            (fun (_, a) -> check_names (Asrt.clocs a))
            pred.pred_definitions;
          List.iter (fun e -> check_names (Expr.clocs e)) pred.pred_facts;
          Option.iter (fun a -> check_names (Asrt.clocs a)) pred.pred_guard)
        prog.preds;
      match (proc.proc_params, spec.spec_sspecs) with
      | [], [ { Spec.ss_pre = [ Asrt.Emp ], _; ss_flag = Flag.Normal; _ } ] ->
          ()
      | _ ->
          Totality.unsupported
            "closed entry requires no parameters and one normal emp \
             specification."

  let verify_procs_in_scope
      ?cases
      ~(init_data : SPState.init_data)
      ?(prev_results : VerificationResults.t option)
      (prog : prog_t)
      (pnames_to_verify : SS.t)
      (lnames_to_verify : SS.t) : unit Gillian_result.t =
    if !Config.Verification.closed_entry then (
      if (not !Config.Verification.total) || SS.cardinal pnames_to_verify <> 1
         || not (SS.is_empty lnames_to_verify) then
        Totality.unsupported "closed entry requires --total and exactly one procedure, no lemmas.";
      check_closed_entry_shape prog (Prog.get_proc_exn prog (SS.choose pnames_to_verify)));
    SS.iter (fun name ->
      if not (SS.mem name pnames_to_verify) then
        Totality.unsupported (name ^ " closed initializer must be selected and proved in this run.");
      check_closed_entry_shape prog (Prog.get_proc_exn prog name))
      !Config.Verification.closed_initializers;
    List.iter (fun (name,_,_) ->
      if not !Config.Verification.total || not (SS.mem name pnames_to_verify) then
        Totality.unsupported "final-local bindings require a selected total procedure.";
      let proc = Prog.get_proc_exn prog name in
      let spec = Totality.spec proc in
      if spec.spec_incomplete || not spec.spec_to_verify then
        Totality.unsupported "final-local bindings require a complete verified body.")
      !Config.Verification.proof_final_locals;
    let total_order =
      if !Config.Verification.total then
        Some
          (Totality.order_procs ~rejected:(Total_cases.rejected_inputs cases)
             ~is_action_total:SState.is_action_total
             ~set_loop_info:PC.Annot.set_loop_info prog pnames_to_verify)
      else None
    in
    let prog', tests', tests =
      get_tests_to_verify ?cases ~init_data prog pnames_to_verify lnames_to_verify
    in
    List.iter (fun (name,_,_) ->
      if not (List.exists (fun test -> test.name = name && test.final_locals <> []) tests) then
        Totality.unsupported "unused final-local binding.")
      !Config.Verification.proof_final_locals;
    if Reduction.preparation_profile_enabled then (
      Reduction.preparation_profile_dump ~final:true ();
      Stdlib.exit 86);
    (* STEP 6: Run the symbolic tests *)
    let cur_time = Unix.gettimeofday () in
    Printf.printf "Running symbolic tests: %f\n" (cur_time -. !start_time);
    let result =
      let lemma_names = ProofDependencies.order_lemmas prog lnames_to_verify in
      let group kind tests name =
        let group = List.filter (fun test -> test.name = name) tests in
        if !Config.Verification.total && group = [] && Option.is_none cases then
          Totality.unsupported (name ^ " has no checked proof cases.");
        (kind, name, group)
      in
      let groups =
        List.map (group Total_cases.Lemma tests') lemma_names
        @ match total_order with
          | None -> List.map (fun test -> (Total_cases.Procedure, test.name, [ test ])) tests
          | Some names -> List.map (group Total_cases.Procedure tests) names
      in
      let continue = function
        | Error (Gillian_result.Error.OperationError _ | AnalysisFailures _)
          when Option.is_some cases -> true
        | result -> Gillian_result.should_continue result
      in
      let run_test prog kind test =
        let check = Total_cases.find cases kind test.name test.id in
        let prog = { prog with MP.current_check = check } in
        Total_cases.run check @@ fun () ->
        if SS.mem test.name !Config.Verification.closed_initializers then
          Config.Verification.with_closed_initializer @@ fun () ->
          Config.Verification.with_fresh_closed_entry_heap_phase @@ fun () ->
          verify check
            { prog with MP.proved_total_procs = SS.empty; proved_lemmas = SS.empty }
            test
        else verify check prog test
      in
      let rec aux prog groups acc =
        match groups with
        | [] -> acc
        | _ when not (continue acc) -> acc
        | (kind, name, group) :: groups ->
            let res =
              List.fold_left
                (fun acc test ->
                  if continue acc then
                    let result =
                      (* The check has already recorded a raised result. Only
                         local proof errors permit more independent work. *)
                      try run_test prog kind test with
                      | Gillian_result.Exc.Gillian_error
                          ((OperationError _ | AnalysisFailures _) as error)
                        when Option.is_some cases -> Error error
                    in
                    Gillian_result.merge acc result
                  else acc)
                (Ok ()) group
            in
            let res =
              match cases with
              | Some inventory -> Total_cases.finish_group inventory kind name res
              | None -> res
            in
            let prog =
              match group with
              | { name; flag = None; _ } :: _ when Result.is_ok res ->
                  {
                    prog with
                    MP.proved_lemmas = SS.add name prog.proved_lemmas;
                  }
              | { name; flag = Some _; _ } :: _
                when !Config.Verification.total
                     && (not !Config.Verification.closed_entry)
                     && Result.is_ok res ->
                  {
                    prog with
                    MP.proved_total_procs = SS.add name prog.proved_total_procs;
                  }
              | _ -> prog
            in
            aux prog groups (Gillian_result.merge acc res)
      in
      aux prog' groups (Ok ())
    in
    let end_time = Unix.gettimeofday () in
    let cur_verified = SS.union pnames_to_verify lnames_to_verify in
    let success =
      Result.is_ok result && check_previously_verified prev_results cur_verified
    in
    let msg : string =
      if success && !Config.Verification.closed_entry then
        "Closed entry postcondition succeeded:"
      else if success && !Config.Verification.total then
        "All total procedure specs succeeded:"
      else if success then "All specs succeeded:"
      else "There were failures:"
    in
    let msg : string = Printf.sprintf "%s %f%!" msg (end_time -. !start_time) in
    Printf.printf "%s\n" msg;
    L.normal (fun m -> m "%s" msg);
    result

  let verify_procs
      ?cases
      ~init_data
      ?prev_results
      prog
      pnames_to_verify
      lnames_to_verify =
    match cases with
    | Some inventory
      when SS.is_empty lnames_to_verify && not (SS.is_empty pnames_to_verify)
           && SS.for_all (Total_cases.rejected_inputs cases) pnames_to_verify ->
        (* No test can run. Predicate planning must not mask source errors. *)
        SS.fold
          (fun name result ->
            let group = Total_cases.finish_group inventory Procedure name (Ok ()) in
            Gillian_result.merge result group)
          pnames_to_verify (Ok ())
    | _ ->
        Config.Verification.with_fresh_closed_entry_heap_phase (fun () ->
            verify_procs_in_scope ?cases ~init_data ?prev_results prog pnames_to_verify
              lnames_to_verify)

  let select_procs_and_lemmas ~procs_to_verify ~lemmas_to_verify =
    Preparation_provenance.select_procs_and_lemmas ~procs_to_verify ~lemmas_to_verify

  let init_proc ~(init_data : SPState.init_data) (prog : prog_t) proc_name :
      SAInterpreter.result_t SAInterpreter.cont_func list =
    L.Phase.with_normal ~title:"Program verification" @@ fun () ->
    let prog = LogicPreprocessing.validate_inputs prog in
    (* Analyse all procedures and lemmas *)
    let procs_to_verify = SS.of_list (Prog.get_noninternal_proc_names prog) in
    let lemmas_to_verify = SS.of_list (Prog.get_noninternal_lemma_names prog) in
    let procs_to_verify, lemmas_to_verify =
      select_procs_and_lemmas ~procs_to_verify ~lemmas_to_verify
    in
    let prog, _, proc_tests =
      get_tests_to_verify ~init_data prog procs_to_verify lemmas_to_verify
    in
    (* TODO: Verify All procedures. Currently we only verify the first
               procedure (unless specified).
               Assume there is at least one procedure*)
    let tests = proc_tests |> List.filter (fun test -> test.name = proc_name) in
    if List.is_empty tests then
      Fmt.failwith "Couldn't find test for proc '%s'!" proc_name;
    tests
    |> List.map @@ fun test ->
       SAInterpreter.init_evaluate_proc
         (fun x -> x)
         prog test.name test.params test.pre_state

  let postprocess_files source_files =
    let cur_source_files =
      Option.value ~default:(SourceFiles.make ()) source_files
    in
    let call_graph = SAInterpreter.call_graph in
    ResultsDir.write_verif_results cur_source_files call_graph ~diff:""
      global_results

  let verify_prog
      ?cases
      ~(init_data : SPState.init_data)
      (prog : prog_t)
      (incremental : bool)
      (source_files : SourceFiles.t option) : unit Gillian_result.t =
    L.Phase.with_normal ~title:"Program verification" @@ fun () ->
    Total_cases.with_input_names ~prog cases @@ fun () ->
    let prog = LogicPreprocessing.validate_inputs ?cases prog in
    let open ResultsDir in
    let open ChangeTracker in
    if !Config.Verification.proof_final_locals <> [] &&
       (incremental || not !Config.Verification.total) then
      Totality.unsupported "final-local bindings require fresh total verification.";
    if incremental && !Config.Verification.total then
      Totality.unsupported
        "incremental verification cannot reuse partial-correctness results.";
    if incremental && prev_results_exist () then (
      (* Only verify changed procedures and lemmas *)
      let cur_source_files =
        match source_files with
        | Some files -> files
        | None -> failwith "Cannot use -a in incremental mode"
      in
      let prev_source_files, prev_call_graph, results = read_verif_results () in
      let proc_changes, lemma_changes =
        get_verif_changes prog ~prev_source_files ~prev_call_graph
          ~cur_source_files
      in
      let procs_to_prune =
        proc_changes.changed_procs @ proc_changes.deleted_procs
        @ proc_changes.dependent_procs
      in
      let lemmas_to_prune =
        lemma_changes.changed_lemmas @ lemma_changes.deleted_lemmas
        @ lemma_changes.dependent_lemmas
      in
      let () = Call_graph.prune_procs prev_call_graph procs_to_prune in
      let () = Call_graph.prune_lemmas prev_call_graph lemmas_to_prune in
      let () =
        VerificationResults.prune results (procs_to_prune @ lemmas_to_prune)
      in
      let procs_to_verify =
        SS.of_list
          (proc_changes.changed_procs @ proc_changes.new_procs
         @ proc_changes.dependent_procs)
      in
      let lemmas_to_verify =
        SS.of_list
          (lemma_changes.changed_lemmas @ lemma_changes.new_lemmas
         @ lemma_changes.dependent_lemmas)
      in
      if Config.Verification.(!things_to_verify <> All) then
        failwith
          "Cannot use --incremental while restricting procs and/or lemmas to \
           verify";
      let r =
        verify_procs ~init_data ~prev_results:results prog procs_to_verify
          lemmas_to_verify
      in
      let cur_call_graph = SAInterpreter.call_graph in
      let cur_results = global_results in
      let call_graph = Call_graph.merge prev_call_graph cur_call_graph in
      let results = VerificationResults.merge results cur_results in
      let diff = Fmt.str "%a" ChangeTracker.pp_proc_changes proc_changes in
      let () = write_verif_results cur_source_files call_graph ~diff results in
      r)
    else
      (* Analyse all procedures and lemmas *)
      let cur_source_files =
        Option.value ~default:(SourceFiles.make ()) source_files
      in
      let procs_to_verify, lemmas_to_verify = Total_cases.select prog in
      let r = verify_procs ?cases ~init_data prog procs_to_verify lemmas_to_verify in
      let call_graph = SAInterpreter.call_graph in
      let () =
        if not !Config.Verification.closed_entry then
          write_verif_results cur_source_files call_graph ~diff:""
            global_results
        else
          write_closed_entry_observation
            ~closed_entry:!Config.Verification.closed_entry
            ~path:(Sys.getenv_opt "GILLIAN_CLOSED_ENTRY_RESULTS_PATH")
            global_results
      in
      r

  module Debug = struct
    let prepare_tests_for_prog ~init_data (prog : prog_t) =
      let prog = LogicPreprocessing.validate_inputs prog in
      let procedures = SS.of_list (Prog.get_noninternal_proc_names prog) in
      let lemmas = SS.of_list (Prog.get_noninternal_lemma_names prog) in
      let procedures, lemmas = select_procs_and_lemmas
        ~procs_to_verify:procedures ~lemmas_to_verify:lemmas in
      let _, lemma_tests, procedure_tests =
        get_tests_to_verify ~init_data prog procedures lemmas in
      List.length procedure_tests, List.length lemma_tests

    let get_tests_for_prog ~init_data (prog : prog_t) =
      let prog = LogicPreprocessing.validate_inputs prog in
      let open Syntaxes.Option in
      let ipreds = MP.init_preds prog.preds in
      let preds = Result.get_ok ipreds in
      let pred_ins =
        Hashtbl.fold
          (fun name (pred : MP.pred) pred_ins ->
            Hashtbl.add pred_ins name (Pred.ins_indexes pred.pred);
            pred_ins)
          preds
          (Hashtbl.create Config.medium_tbl_size)
      in
      let specs = Prog.get_specs ~prefer_procedure_specs:!Config.Verification.total prog in
      let tests =
        specs
        |> List.filter_map (fun (spec : Spec.t) ->
               let tests, new_spec =
                 testify_spec ~init_data spec.spec_name preds pred_ins spec
               in
               if List.length tests > 1 then
                 DL.log (fun m ->
                     let tests_json =
                       ("tests", `List (List.map to_yojson tests))
                     in
                     let spec_json = ("spec", Spec.to_yojson spec) in
                     m ~json:[ tests_json; spec_json ]
                       "Spec for %s gave multiple tests???" spec.spec_name);
               let+ test = List_utils.hd_opt tests in
               let proc = Prog.get_proc_exn prog spec.spec_name in
               Hashtbl.replace prog.procs proc.proc_name
                 { proc with proc_spec = Some new_spec };
               (spec.spec_name, test))
      in
      DL.log (fun m ->
          m
            ~json:[ ("tests", proc_tests_to_yojson tests) ]
            "Verifier.Debug.get_tests_for_prog: Got tests");
      tests

    let analyse_result test parent_id result =
      analyse_proc_result test Normal ~parent_id result |> Result.is_ok
  end
end

module From_scratch
    (SMemory : SMemory.S)
    (PC : ParserAndCompiler.S)
    (External : External.T(PC.Annot).S) =
struct
  module INTERNAL__ = struct
    module SState = SState.Make (SMemory)
  end

  include
    Make (INTERNAL__.SState) (PState.Make (INTERNAL__.SState)) (PC) (External)
end
