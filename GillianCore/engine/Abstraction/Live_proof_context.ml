open Containers
open Proof_context
module Domain = Expression_domain

(* Keep the original error channel for everything except an inconclusive
   solver answer. In particular a missing store binding is not an unknown. *)
let resolve run =
  match run () with
  | answer -> answer
  | exception Smt.SMT_unknown -> Unresolved "Required solver query unresolved"
  | (exception
      Gillian_result.Exc.Gillian_error
        (OperationError
           ("Incomplete totality proof: SMT returned unknown" as msg)))
  | (exception
      Gillian_result.Exc.Gillian_internal_error
        { msg = "SMT returned unknown" as msg; _ }) -> Unresolved msg

let with_diagnostics run =
  match run () with
  | result -> result
  | exception Domain.Check_failed { request; outcome = Rejected reason } ->
      raise
        (Gillian_result.Exc.analysis_failure ?loc:request.loc
           (Fmt.str "%a is not proved defined. %s" Expr.pp request.operation
              reason))
  | exception Domain.Check_failed { outcome = Unresolved reason; _ } ->
      raise (Gillian_result.Exc.Gillian_error (OperationError reason))

module Make (State : SState.S) = struct
  let lookup state name =
    match SStore.get (State.get_store state) name with
    | Some value -> value
    | None -> raise (State.Internal_State_Error ([ StateErr.EVar name ], state))

  (* Rename before inserting store values. A free name from a store binding
     must remain free even when the source quantifies that same name. *)
  let substitution state source =
    let reserved =
      lazy
        (SS.union
           (Expr.lvars (source ()))
           (SS.union
              (Type_env.vars (State.get_typ_env state))
              (SS.union
                 (PFS.lvars (State.get_pfs state))
                 (SStore.lvars (State.get_store state)))))
    in
    let fresh () = LVar.with_reserved (Lazy.force reserved) LVar.alloc in
    object (self)
      inherit [_] Visitors.endo
      method! visit_PVar _ _ name = lookup state name

      method! visit_LVar env original name =
        Option.value (List.assoc_opt name env) ~default:original

      method bind env bindings =
        List.fold_left_map
          (fun env (name, ty) ->
            let x = fresh () in
            ((name, Expr.LVar x) :: env, (x, ty)))
          env bindings

      method! visit_ForAll env _ bindings body =
        let env, bindings = self#bind env bindings in
        Expr.ForAll (bindings, self#visit_expr env body)

      method! visit_Exists env _ bindings body =
        let env, bindings = self#bind env bindings in
        Expr.Exists (bindings, self#visit_expr env body)
    end

  let reduce pfs gamma expr =
    Reduction.reduce_lexpr ~reduce_lvars:true ~gamma:(Type_env.copy gamma) ~pfs
      expr

  let evaluate state expr =
    let subst = substitution state (fun () -> expr) in
    reduce (State.get_pfs state) (State.get_typ_env state)
      (subst#visit_expr [] expr)

  (* Open each frame with arbitrary fresh constants. With no existential
     witnesses this checks all valuations, including inside an Exists.
     Substitute the outer path before extending the renaming. *)
  let open_path subst gamma path =
    let rec enter env guard = function
      | [] -> (env, Expr.BinOp (guard, And, subst#visit_expr env path.guard))
      | { outer; bindings; _ } :: rest ->
          let outer = subst#visit_expr env outer in
          let env, bindings = subst#bind env bindings in
          List.iter
            (fun (x, ty) -> Option.iter (Type_env.update gamma x) ty)
            bindings;
          enter env (Expr.BinOp (guard, And, outer)) rest
    in
    enter [] Expr.true_ (List.rev path.scope)

  let rec simplify_guard pfs (expr : Expr.t) : Expr.t =
    match expr with
    | Lit (Bool _) -> expr
    | BinOp (l, And, r) ->
        Expr.Infix.(simplify_guard pfs l && simplify_guard pfs r)
    | e when PFS.mem pfs e -> Expr.true_
    | e when PFS.mem pfs (Expr.negate e) -> Expr.false_
    | e -> e

  (* Reduction of an implication adds its reduced left side before visiting
     the right. Give domain reduction the same facts, outermost first.
     Only the original state can prove that the path is impossible. *)
  let path_facts pfs gamma guard =
    if Expr.equal guard Expr.true_ then pfs
    else
      let local = PFS.copy pfs in
      let rec assume = function
        | Expr.BinOp (left, And, right) ->
            assume left;
            assume right
        | condition -> PFS.extend local (reduce local gamma condition)
      in
      assume guard;
      local

  (* A list equality can expose the length without evaluating any element.
     Reduction substitutes literal lists but leaves EList aliases symbolic.
     Use the same evidence for both forms before checking the guarded bound. *)
  let local_bound pfs = function
    | Expr.BinOp
        (i, ((ILessThan | ILessThanEqual) as op), UnOp (LstLen, (LVar _ as xs)))
      as goal ->
        Reduction.get_equal_expressions pfs xs
        |> List.find_map (function
             | (Expr.EList _ | Lit (LList _)) as list ->
                 Some (Expr.BinOp (i, op, Expr.list_length list))
             | _ -> None)
        |> Option.value ~default:goal
    | goal -> goal

  let context ?on_model state =
    let answer : type a. a request -> a outcome =
     fun request ->
      if request.mode = Executable then
        invalid_arg "expected assertion proof mode";
      let pfs = State.get_pfs state in
      let gamma = State.get_typ_env state in
      let gamma =
        if request.path.scope = [] then gamma else Type_env.copy gamma
      in
      let subst = substitution state (fun () -> obligation request) in
      let env, guard = open_path subst gamma request.path in
      let guard = simplify_guard pfs guard in
      let prove ?on_model goal =
        FOSolver.check_entailment ?on_model SS.empty pfs [ goal ] gamma
      in
      let exclude () =
        (not (Expr.equal guard Expr.true_)) && prove (Expr.negate guard)
      in
      let omission () =
        resolve (fun () ->
            if exclude () then Unreachable
            else Unresolved "no proof of exclusion")
      in
      let discharge local model goal =
        match reduce local gamma (local_bound local goal) with
        | Lit (Bool true) -> Established
        | reduced ->
            (* A false consequent makes the required proof itself an
                 exclusion. No other successful implication permits omission. *)
            let impossible = Expr.equal reduced Expr.false_ in
            let required =
              if Expr.equal guard Expr.true_ then reduced
              else if impossible then Expr.negate guard
              else Expr.BinOp (guard, Impl, reduced)
            in
            if prove ?on_model:model required then
              if impossible then Unreachable else Established
            else Rejected (Fmt.str "Required condition %a" Expr.pp goal)
        | exception ((Reduction.ReductionException _ | Division_by_zero) as exn)
          -> if exclude () then Unreachable else raise exn
      in
      if Expr.equal guard Expr.false_ then Unreachable
      else
        match request.goal with
        | Omit -> omission ()
        | Index index -> (
            let local = path_facts pfs gamma guard in
            let apply = subst#visit_expr env in
            let index =
              Index_domain.
                {
                  index with
                  source = apply index.source;
                  index = apply index.index;
                }
            in
            let exception Stop of domain outcome in
            let require goal =
              match discharge local on_model goal with
              | Established -> ()
              | outcome -> raise (Stop outcome)
            in
            let sufficient goal =
              match discharge local None goal with
              | Established -> true
              | Rejected _ -> false
              | outcome -> raise (Stop outcome)
            in
            match
              Index_domain.prove ~facts:local ~reduce:(reduce local gamma)
                ~require ~sufficient index
            with
            | Ok () -> Established
            | Error reason -> Unresolved reason
            | exception Stop outcome -> outcome)
        | Domain goal ->
            (* Check-only traversal has no read callback. Substitution would
             force a missing binding, so ask before reading it. *)
            let unsafe_read =
              (not (Expr.equal guard Expr.true_))
              && SS.exists
                   (fun x -> not (SStore.mem (State.get_store state) x))
                   (Expr.pvars goal)
            in
            if
              unsafe_read
              &&
              match omission () with
              | Unreachable -> true
              | _ -> false
            then Unreachable
            else
              let goal = subst#visit_expr env goal in
              let local = path_facts pfs gamma guard in
              discharge local on_model goal
    in
    { answer = (fun request -> resolve (fun () -> answer request)) }

  let check ?loc ?on_model ~mode ~closed_entry ~role state expr =
    Domain.check ?loc ~mode ~closed_entry ~role
      ~context:(context ?on_model state) ~evaluate:(evaluate state) expr

  let prepare ?loc ?on_model ~mode ~closed_entry ~role state expr =
    Domain.prepare ?loc ~mode ~closed_entry ~role
      ~context:(context ?on_model state)
      ~is_bound:(SStore.mem (State.get_store state))
      ~read:(fun name -> ignore (lookup state name))
      ~evaluate:(evaluate state) expr
end
