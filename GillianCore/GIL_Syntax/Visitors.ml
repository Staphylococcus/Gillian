class ['s] endo =
  object
    inherit ['s] TypeDef__.endo
    method visit_'annot _ x = x
    method visit_'label _ x = x
  end

class virtual ['s] reduce =
  object (self)
    inherit ['s] TypeDef__.reduce
    method visit_'annot _ _ = self#zero
    method visit_'label _ _ = self#zero
  end

class ['s] iter =
  object
    inherit ['s] TypeDef__.iter
    method visit_'annot _ _ = ()
    method visit_'label _ _ = ()
  end

(* Fresh logical names must avoid binders even if the body never refers
   to them, and implicit lemma parameters before elaboration. *)
class ['s] internal_lvars =
  object (self)
    inherit ['s] iter as super
    val mutable names = Containers.SS.empty
    method names = names

    method private reserve x =
      if String.starts_with ~prefix:Names.lvar_prefix x then
        names <- Containers.SS.add x names

    method! visit_LVar _ x = self#reserve x

    method! visit_Exists env binders body =
      List.iter (fun (x, _) -> self#reserve x) binders;
      super#visit_Exists env binders body

    method! visit_ForAll env binders body =
      List.iter (fun (x, _) -> self#reserve x) binders;
      super#visit_ForAll env binders body

    method! visit_single_spec env spec =
      Option.iter
        (fun (_, names) -> List.iter self#reserve names)
        spec.TypeDef__.ss_label;
      super#visit_single_spec env spec

    method! visit_function_call env call =
      Option.iter
        (fun (_, bindings) ->
          List.iter (fun (name, _) -> self#reserve name) bindings)
        call.TypeDef__.bindings;
      super#visit_function_call env call

    method! visit_slcmd env cmd =
      (match cmd with
      | ApplyLem (_, _, targets) | SepAssert (_, targets) ->
          List.iter self#reserve targets
      | Unfold (_, _, Some bindings, _) ->
          List.iter (fun (target, _) -> self#reserve target) bindings
      | _ -> ());
      super#visit_slcmd env cmd

    method! visit_lemma env lemma =
      List.iter
        (fun p -> self#reserve (Names.make_svar_name p))
        lemma.TypeDef__.lemma_params;
      super#visit_lemma env lemma
  end

module Utils = struct
  module SS = Containers.SS

  class list_monoid =
    object
      method private zero = []
      method private plus = ( @ )
    end

  (** Same as list_monoid but uses [rev_append] as [plus]. Will break any
      order-conservation *)
  class non_ordered_list_monoid =
    object
      method private zero = []
      method private plus = List.rev_append
    end

  class ss_monoid =
    object
      method private zero = SS.empty
      method private plus = SS.union
    end

  class two_list_monoid =
    object
      method private zero = ([], [])
      method private plus (a, b) (c, d) = (a @ c, b @ d)
    end
end

module Collectors = struct
  let var_collector =
    object (self)
      inherit [_] reduce
      inherit Utils.ss_monoid
      method! visit_PVar () x = Containers.SS.singleton x
      method! visit_LVar () x = Containers.SS.singleton x
      method! visit_ALoc () x = Containers.SS.singleton x
      method! visit_Loc () x = Containers.SS.singleton x
      method! visit_'label () (_ : int) = self#zero
      method! visit_'annot () () = self#zero
    end

  let pvar_collector =
    object (self)
      inherit [_] reduce
      inherit Utils.ss_monoid
      method! visit_PVar () x = Containers.SS.singleton x
      method! visit_'label () (_ : int) = self#zero
      method! visit_'annot () () = self#zero
    end

  let lvar_collector =
    object (self)
      inherit [_] reduce
      inherit Utils.ss_monoid

      method! visit_ForAll exclude binders e =
        (* Quantified variables need to be excluded *)
        let univ_quant = List.to_seq binders |> Seq.map fst in
        let exclude = Containers.SS.add_seq univ_quant exclude in
        self#visit_expr exclude e

      method! visit_Exists exclude binders e =
        let exist_quants = List.to_seq binders |> Seq.map fst in
        let exclude = Containers.SS.add_seq exist_quants exclude in
        self#visit_expr exclude e

      method! visit_LVar exclude x =
        if not (Containers.SS.mem x exclude) then Containers.SS.singleton x
        else Containers.SS.empty

      method! visit_'label _ (_ : int) = self#zero
      method! visit_'annot _ () = self#zero
    end

  let cloc_collector =
    object (self)
      inherit [_] reduce
      inherit Utils.ss_monoid
      method! visit_Loc () x = Containers.SS.singleton x
      method! visit_'label () (_ : int) = self#zero
      method! visit_'annot () () = self#zero
    end

  let aloc_collector =
    object (self)
      inherit [_] reduce
      inherit Utils.ss_monoid
      method! visit_ALoc () x = Containers.SS.singleton x
      method! visit_'label () (_ : int) = self#zero
      method! visit_'annot () () = self#zero
    end

  let loc_collector =
    object (self)
      inherit [_] reduce
      inherit Utils.ss_monoid
      method! visit_ALoc () x = Containers.SS.singleton x
      method! visit_Loc () x = Containers.SS.singleton x
      method! visit_'label _ (_ : int) = self#zero
      method! visit_'annot _ () = self#zero
    end

  let substitutable_collector =
    object (self)
      inherit [_] reduce
      inherit Utils.ss_monoid
      method! visit_ALoc () x = Containers.SS.singleton x
      method! visit_LVar () x = Containers.SS.singleton x
      method! visit_'label () (_ : int) = self#zero
      method! visit_'annot () () = self#zero
    end

  let list_collector =
    object (self)
      inherit [_] reduce
      inherit Utils.non_ordered_list_monoid
      method! visit_'label () (_ : int) = self#zero
      method! visit_'annot () () = self#zero

      method! visit_LList () ls =
        [ TypeDef__.EList (List.map (fun x -> TypeDef__.Lit x) ls) ]

      method! visit_EList () le = [ TypeDef__.EList le ]

      method! visit_NOp () nop les =
        match nop with
        | LstCat -> les
        | _ -> []
    end
end

module Substs = struct
  class subst_clocs subst =
    object
      inherit [_] endo as super

      method! visit_expr () e =
        match e with
        | Lit (Loc loc) -> subst loc
        | _ -> super#visit_expr () e

      method! visit_'annot () () = ()
      method! visit_'label () (x : int) = x
    end
end
