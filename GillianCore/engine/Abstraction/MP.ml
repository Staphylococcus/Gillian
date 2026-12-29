open Containers
module L = Logging

(** The [outs] type represents a list of learned outs, together with
    (optionally) the way of constructing them *)
type outs = (Expr.t * Expr.t) list [@@deriving yojson, eq]

let outs_pp =
  Fmt.(
    list ~sep:(Fmt.any "; ") (parens (pair ~sep:(Fmt.any ", ") Expr.pp Expr.pp)))

(** The [mp_step] type represents a matching plan step, consisting of an
    assertion together with the possible learned outs *)
type step = Asrt.atom * outs [@@deriving yojson, eq]

let pp_step = Fmt.pair ~sep:(Fmt.any ", ") Asrt.pp_atom_full outs_pp
let pp_step_list = Fmt.Dump.list pp_step

type label = string * SS.t [@@deriving eq, yojson]

let pp_label ft (lab, ss) =
  Fmt.pf ft "LABEL(%s): %a" lab (Fmt.Dump.iter SS.iter Fmt.nop Fmt.string) ss

type post = Flag.t * Asrt.t list [@@deriving eq, yojson]

let pp_post ft (flag, asrts) =
  Fmt.pf ft "%a: %a" Flag.pp flag Fmt.(list ~sep:comma Asrt.pp) asrts

(** At a high level, a matching plan is a tree of assertions. *)
type t =
  | Choice of t * t
  | ConsumeStep of step * t
  | LabelStep of label * t
      (** Labels provide additional existentials to be bound manually by the
          user *)
  | Finished of post option
      (** The optional assertion corresponds to some post-condition that may be
          produced after successfuly matching. For example, a matching plan
          corresponding to a set of specifications will contain leaves that are
          respectively anntated with the corresponding post. *)
[@@deriving yojson]

(* type t =
     | Leaf of step option * (Flag.t * Asrt.t list) option
         (** Final node and associated post-condition *)
     | Inner of step * t list
     | PhantomInner of t list
     | LabPhantomInner of (t * (string * SS.t) option) list
   [@@deriving yojson] *)

type 'a with_mp = { mp : t; data : 'a }
type spec = Spec.t with_mp
type lemma = Lemma.t with_mp
type pred = { pred : Pred.t; def_mp : t; guard_mp : t option }

type 'annot prog = {
  preds : (string, pred) Hashtbl.t;
  specs : (string, spec) Hashtbl.t;
  lemmas : (string, lemma) Hashtbl.t;
  coverage : (string * int, int) Hashtbl.t;
  current_check : Total_cases.check option;
  proved_lemmas : SS.t;
  lemma_induction : ProofDependencies.induction option;
  totality : Totality.context option;
  proved_total_procs : SS.t;
  unsupported_totality_nodes : (string * int, string) Hashtbl.t;
  prog : ('annot, int) Prog.t;
}

(** Knowledge bases *)
module KB = Expr.Set

let kb_pp = Fmt.(braces (iter ~sep:comma KB.iter Expr.full_pp))

type preds_tbl_t = (string, pred) Hashtbl.t

type err_ =
  | MPSpec of string * Asrt.t list
  | MPPred of string * Asrt.t list
  | MPLemma of string * Asrt.t list
  | MPAssert of Asrt.t * Asrt.t list
  | MPInvariant of Asrt.t * Asrt.t list
[@@deriving show]

let pp_err_ fmt = function
  | MPSpec (name, asrts) ->
      Fmt.pf fmt "MP failed for spec %s:@\n@[%a@]" name
        Fmt.(list ~sep:(any ", ") Asrt.pp)
        asrts
  | MPPred (name, asrts) ->
      Fmt.pf fmt "MP failed for predicate %s:@\n@[%a@]" name
        Fmt.(list ~sep:(any ", ") Asrt.pp)
        asrts
  | MPLemma (name, asrts) ->
      Fmt.pf fmt "MP failed for lemma %s:@\n@[%a@]" name
        Fmt.(list ~sep:(any ", ") Asrt.pp)
        asrts
  | MPAssert (asrt, asrts) ->
      Fmt.pf fmt "MP failed for assertion %a:@\n@[%a@]" Asrt.pp asrt
        Fmt.(list ~sep:(any ", ") Asrt.pp)
        asrts
  | MPInvariant (asrt, asrts) ->
      Fmt.pf fmt "MP failed for invariant %a:@\n@[%a@]" Asrt.pp asrt
        Fmt.(list ~sep:(any ", ") Asrt.pp)
        asrts

type err = err_ Location.located

let pp_err fmt (e, _) = pp_err_ fmt e
let show_err (e, _) = show_err_ e

exception MPError of err

let is_var (e : Expr.t) : bool =
  match e with
  | PVar _ | LVar _ -> true
  | _ -> false

(** List lengths are not required if their variables are *)
let minimise_matchables (kb : KB.t) : KB.t =
  KB.fold
    (fun u ac ->
      match u with
      | UnOp (LstLen, e) -> (
          match KB.mem e kb with
          | true -> ac
          | false -> KB.add u ac)
      | _ -> KB.add u ac)
    kb KB.empty

(** [missing kb e] returns a list of matchables that are missing in order for
    the expression [e] to be known under knowledge base [kb]. The expression is
    required to have previously been fully reduced. *)
let rec missing_expr (kb : KB.t) (e : Expr.t) : KB.t list =
  let f' = missing_expr in
  let f = missing_expr kb in
  let join' (mle : KB.t list list) =
    let cpmle = List_utils.list_product mle in
    let umle =
      List.map
        (fun le -> List.fold_left (fun m e -> KB.union m e) KB.empty le)
        cpmle
    in
    if umle = [] || List.mem KB.empty umle then [ KB.empty ] else umle
  in
  let join (le : Expr.t list) =
    let mle = List.map f le in
    join' mle
  in
  if KB.mem e kb then [ KB.empty ]
  else
    match e with
    (* Literals are always known *)
    | Lit _ -> [ KB.empty ]
    (* Program variables, logical variables, and abstract locations
       are known if and only if they are in the knowledge base *)
    | PVar _ | LVar _ | ALoc _ -> [ KB.singleton e ]
    | UnOp (LstLen, UnOp (StrToBytes, bytes)) -> f bytes
    (* Symbolic insertion can survive reduction. Knowing its operands permits
       evaluation; this dependency analysis proves no length or domain fact. *)
    | UnOp (LstLen, NOp (LstInsert, args)) -> join args
    | UnOp (LstLen, e1) -> (
        (* If a LstLen exists, then it must be of a program or a logical variable.
           All other cases (literal list, expression list, list concat, sub-list)
           must have been taken care of by reduction *)
        match e1 with
        | EList _ -> [ KB.empty ]
        | _ -> (
            let () =
              if not (is_var e1) then
                raise
                  (Failure
                     (Format.asprintf
                        "missing_expr: Should have been reduced: %a" Expr.pp e1))
            in
            match KB.mem e1 kb with
            | true -> [ KB.empty ]
            (* List lengths are matchables *)
            | false -> [ KB.singleton e1; KB.singleton e ]))
    (* The remaining cases proceed recursively *)
    | UnOp (_, e) -> f e
    | BinOp (e1, _, e2) -> join [ e1; e2 ]
    | NOp (_, le) | EList le | ESet le | ConstructorApp (_, le) | FuncApp (_, le)
      -> join le
    | LstSub (e1, e2, e3) ->
        let result = join [ e1; e2; e3 ] in
        L.verbose (fun fmt ->
            fmt "Missing for %a: %a" Expr.full_pp e
              Fmt.(brackets (list ~sep:semi kb_pp))
              result);
        result
    | Cases (le, cs) ->
        let kb' bs =
          KB.add_seq (List.to_seq bs |> Seq.map (fun x -> Expr.LVar x)) kb
        in
        let mle = f le :: List.map (fun (_, bs, e) -> f' (kb' bs) e) cs in
        join' mle
    | Exists (bt, e) | ForAll (bt, e) ->
        let kb' =
          KB.add_seq (List.to_seq bt |> Seq.map (fun (x, _) -> Expr.LVar x)) kb
        in
        f' kb' e

(** [is_known kb e] returns true if the expression [e] is known under knowledge
    base [kb], and false otherwise *)
let is_known_expr (kb : KB.t) (e : Expr.t) : bool =
  missing_expr kb e = [ KB.empty ]

(** [learn kb e] tries to learn matchables in the expression [e] not known in
    the knowledge base [kb]. It returns a list of pairs, each of which contains
    the learned matchable and the method of its construction. *)
let rec learn_expr
    ?(top_level = false)
    (kb : KB.t)
    (base_expr : Expr.t)
    (e : Expr.t) : outs =
  let f = learn_expr kb in
  match e with
  (* Literals, abstract locations, sublists, and sets are never invertible *)
  | Lit _ | LstSub _ | ESet _ | UnOp (LstLen, NOp (LstInsert, _)) -> []
  (* Nothing is learned if the top-level expr is a program or a logical variable *)
  (* Nothing is learned if the program or logical variable is already known *)
  | (PVar _ | LVar _ | ALoc _ | UnOp (LstLen, _)) when top_level || KB.mem e kb
    -> []
  | UnOp (LstLen, e') when KB.mem e' kb -> []
  (* Otherwise, we do learn the program or logical variable *)
  | PVar _ | LVar _ | ALoc _ | UnOp (LstLen, _) -> [ (e, base_expr) ]
  (* Unary minuses are invertible *)
  | UnOp (IUnaryMinus, e') -> f (UnOp (IUnaryMinus, e)) e'
  | UnOp (FUnaryMinus, e') -> f (UnOp (FUnaryMinus, e)) e'
  (* Converting int to num is invertible *)
  | UnOp (IntToNum, e') -> f (UnOp (NumToInt, base_expr)) e'
  (* TODO: Finish the remaining invertible unary operators *)
  | UnOp _ -> []
  (* EList is iteratively invertible *)
  | EList le ->
      let le_with_base_exprs =
        List.mapi
          (fun i e -> (e, Expr.BinOp (base_expr, LstNth, Expr.int i)))
          le
      in
      L.(
        verbose (fun m ->
            m "List of expressions: %a"
              Fmt.(
                brackets
                  (list ~sep:semi (parens (pair ~sep:comma Expr.pp Expr.pp))))
              le_with_base_exprs));
      (* Now comes the iteration *)
      learn_expr_list kb le_with_base_exprs
  (* Set n-ary operators are not invertible *)
  | NOp (SetInter, _) | NOp (SetUnion, _) | NOp (LstInsert, _)
  | NOp (Utf16Sub, _) -> []
  (* TODO: LstCat is invertible, but not for now *)
  | NOp (LstCat, []) -> f base_expr (EList [])
  | NOp (LstCat, [ x ]) -> f base_expr x
  | NOp (LstCat, e :: rest) -> (
      let overall_length = Expr.list_length base_expr in
      let e_length = Expr.list_length e in
      if is_known_expr kb e_length then
        let e_base_expr = Expr.LstSub (base_expr, Expr.zero_i, e_length) in
        let e_outs = f e_base_expr e in
        let kb' : KB.t =
          List.fold_left (fun kb (u, _) -> KB.add u kb) kb e_outs
        in
        let rest = Expr.NOp (LstCat, rest) in
        let rest_base_expr =
          (* An explicit prefix consumes one tail per element. Its syntax bounds
             the witness size, without a machine-integer bound on the remaining
             list length or expansion of an arbitrary numeric length literal.
             Ordinary matching and original assertion domains still apply. *)
          let drop_prefix elements =
            List.fold_left
              (fun tail _ -> Expr.UnOp (Cdr, tail))
              base_expr elements
          in
          match (e, e_length) with
          | Expr.EList elements, _ when !Config.Verification.total ->
              drop_prefix elements
          | Expr.Lit (LList elements), _ when !Config.Verification.total ->
              drop_prefix elements
          | _, Expr.Lit (Int n)
            when !Config.Verification.total && Z.equal n Z.zero -> base_expr
          | _, Expr.Lit (Int n)
            when !Config.Verification.total && Z.equal n Z.one ->
              Expr.UnOp (Cdr, base_expr)
          | _ ->
              Expr.LstSub
                (base_expr, e_length, Expr.Infix.(overall_length - e_length))
        in
        e_outs @ learn_expr kb' rest_base_expr rest
      else
        match rest with
        | [ e' ] ->
            let e'_length = Expr.list_length e' in
            if is_known_expr kb e'_length then
              let e'_base_expr =
                Expr.LstSub
                  (base_expr, Expr.Infix.(overall_length - e'_length), e'_length)
              in
              let e'_outs = f e'_base_expr e' in
              let kb' : KB.t =
                List.fold_left (fun kb (u, _) -> KB.add u kb) kb e'_outs
              in
              let rest_base_expr =
                Expr.LstSub
                  ( base_expr,
                    Expr.zero_i,
                    Expr.Infix.(overall_length - e'_length) )
              in
              e'_outs @ learn_expr kb' rest_base_expr e
            else []
        | _ -> [])
  (* Subtraction proposes a witness for floating-point addition. *)
  | BinOp (e1, FPlus, e2) -> (
      (* If both operands are known or both are unknown, nothing can be done *)
      let ike1, ike2 = (is_known_expr kb e1, is_known_expr kb e2) in
      match (ike1, ike2) with
      | true, true | false, false -> []
      | _ ->
          (* Get the known and the unknown operand *)
          let ke, ue =
            match ike1 with
            | true -> (e1, e2)
            | false -> (e2, e1)
          in
          f (BinOp (base_expr, FMinus, ke)) ue)
  | BinOp (e1, IPlus, e2) -> (
      let ike1, ike2 = (is_known_expr kb e1, is_known_expr kb e2) in
      match (ike1, ike2) with
      | true, true | false, false -> []
      | true, false -> f (BinOp (base_expr, IMinus, e1)) e2
      | false, true -> f (BinOp (base_expr, IMinus, e2)) e1)
  (* Either operand of floating-point subtraction can suggest a witness. *)
  | BinOp (e1, FMinus, e2) -> (
      (* If both operands are known or both are unknown, nothing can be done *)
      let ike1, ike2 = (is_known_expr kb e1, is_known_expr kb e2) in
      match (ike1, ike2) with
      | true, true | false, false -> []
      | false, true -> f (BinOp (base_expr, FPlus, e2)) e1
      | true, false -> f (BinOp (e1, FMinus, base_expr)) e2)
  | BinOp (e1, IMinus, e2) -> (
      let ike1, ike2 = (is_known_expr kb e1, is_known_expr kb e2) in
      match (ike1, ike2) with
      | true, true | false, false -> []
      | false, true -> f (BinOp (base_expr, IPlus, e2)) e1
      | true, false -> f (BinOp (e1, IMinus, base_expr)) e2)
  | BinOp (e1, ITimes, e2) -> (
      let ike1, ike2 = (is_known_expr kb e1, is_known_expr kb e2) in
      match (ike1, ike2) with
      | true, true | false, false -> []
      | true, false -> f (BinOp (base_expr, IDiv, e1)) e2
      | false, true -> f (BinOp (base_expr, IDiv, e2)) e1)
  (* TODO: Finish the remaining invertible binary operators *)
  | BinOp _ -> []
  (* Can we learn anything from Exists? *)
  | Exists _ | ForAll _ -> []
  | ConstructorApp (cname, le) ->
      let num_fields = List.length le in
      let param_str = Printf.sprintf "param-%d" in
      let base_expr_nth_field n =
        let case =
          (cname, List.init num_fields param_str, Expr.LVar (param_str n))
        in
        Expr.Cases (base_expr, [ case ])
      in
      let le_with_base_exprs =
        List.mapi (fun i e -> (e, base_expr_nth_field i)) le
      in
      L.(
        verbose (fun m ->
            m "List of expressions: %a"
              Fmt.(
                brackets
                  (list ~sep:semi (parens (pair ~sep:comma Expr.pp Expr.pp))))
              le_with_base_exprs));
      learn_expr_list kb le_with_base_exprs
  (* Function application isn't invertible *)
  | FuncApp _ -> []
  | Cases _ -> []

and learn_expr_list (kb : KB.t) (le : (Expr.t * Expr.t) list) =
  (* L.(verbose (fun m -> m "Entering learn_expr_list: \nKB: %a\nList: %a" kb_pp kb Fmt.(brackets (list ~sep:semi (parens (pair ~sep:comma Expr.pp Expr.pp)))) le)); *)
  (* Learn matchables per-element *)
  let learned_exprs =
    List.map
      (fun (e, base_expr) -> ((e, base_expr), learn_expr kb base_expr e))
      le
  in
  (* Filter learned matchables *)
  let learned, not_learned =
    List.partition (fun (_, learned) -> learned <> []) learned_exprs
  in
  match learned with
  (* We have learned nothing, therefore we stop *)
  | [] -> []
  | _ ->
      (* Get all learned matchables in order from left to right *)
      let learned = List.concat (snd (List.split learned)) in
      (* Add learned matchables to knowledge base *)
      let new_kb = List.fold_left (fun kb (e, _) -> KB.add e kb) kb learned in
      (* Recover the not-yet-learned bindings *)
      let not_learned = fst (List.split not_learned) in
      (* and try to learn more *)
      learned @ learn_expr_list new_kb not_learned

let simple_ins_expr_collector =
  object (self)
    inherit [_] Visitors.reduce as super
    method zero = (KB.empty, KB.empty)
    method plus (a, c) (b, d) = (KB.union a b, KB.union c d)

    method! visit_expr exclude e =
      match e with
      | (LVar s | PVar s | ALoc s) when not (SS.mem s exclude) ->
          (KB.empty, KB.singleton e)
      | UnOp (LstLen, ((PVar s | LVar s) as v)) when not (SS.mem s exclude) ->
          (KB.singleton v, KB.empty)
      | Exists (bt, e) | ForAll (bt, e) ->
          let exclude =
            List.fold_left (fun acc (x, _) -> SS.add x acc) exclude bt
          in
          self#visit_expr exclude e
      | _ -> super#visit_expr exclude e
  end

(** [simple_ins_expr e] returns the list of possible ins for a given expression
    [e] *)
let simple_ins_expr (e : Expr.t) : KB.t list =
  let open Expr in
  let llens, others = simple_ins_expr_collector#visit_expr SS.empty e in
  (* List lengths whose variables do not appear elsewhere *)
  let llens = Set.elements (Set.diff llens others) in
  (* Those we can learn by knowing the variable or the list length *)
  let llens = List.map (fun le -> [ le; UnOp (LstLen, le) ]) llens in
  let llen_choices = List_utils.list_product llens in
  let simple_ins =
    match llen_choices with
    | [] -> [ others ]
    | _ ->
        List.map
          (fun llen_choice -> KB.add_seq (List.to_seq llen_choice) others)
          llen_choices
  in
  simple_ins

let outs_expr (kb : KB.t) (base_expr : Expr.t) (e : Expr.t) : outs =
  match KB.mem base_expr kb with
  (* If we don't know the expression, there's nothing we can do *)
  | false -> []
  (* Otherwise, there may be scenarios in which not all ins are required *)
  | true -> learn_expr ~top_level:true kb base_expr e

(** [ins_outs_expr kb e] returns the possible ins and outs of the expression [e]
    given a knowledge base [kb]. The outs are provided together with the way
    they are constructed given the ins *)
let ins_outs_expr (kb : KB.t) (base_expr : Expr.t) (e : Expr.t) :
    (KB.t * outs) list =
  let ins = simple_ins_expr e in
  let outs = outs_expr kb base_expr e in
  let learned_outs = KB.of_list (fst (List.split outs)) in
  List.map (fun ins -> (KB.diff ins learned_outs, outs)) ins

(* Keep exactly the original alternatives, including list-length choices and
   the empty-list fallback used by ins_and_outs_from_lists. *)
let ins_from_exprs inputs =
  List.map simple_ins_expr inputs
  |> List_utils.list_product
  |> List.map (List.fold_left KB.union KB.empty)
  |> List_utils.remove_duplicates
  |> List.map minimise_matchables

let ins_and_outs_from_lists (kb : KB.t) (lei : Expr.t list) (leo : Expr.t list)
    =
  L.(
    verbose (fun m ->
        m "Ins_and_outs_from_lists:\nIns: %a\nOuts: %a"
          Fmt.(brackets (list ~sep:semi Expr.pp))
          lei
          Fmt.(brackets (list ~sep:semi Expr.pp))
          leo));
  let ins = ins_from_exprs lei in
  L.(
    verbose (fun m ->
        m "Calculated ins: %a" Fmt.(brackets (list ~sep:semi kb_pp)) ins));
  let outs : outs =
    (* Trick to keep track of parameter order *)
    let leo = List.mapi (fun i u -> (u, Expr.PVar (string_of_int i))) leo in
    (* Outs that are matchables we learn immediately and add to knowledge base *)
    let kb' = KB.union kb (KB.of_list (snd (List.split leo))) in
    learn_expr_list kb' leo
  in
  match ins with
  | [] when List.is_empty lei -> [ (KB.empty, outs) ]
  | [] -> [ (KB.empty, []) ]
  | _ -> List.map (fun ins -> (ins, outs)) ins

(** [simple_ins_formula pf] returns the list of possible ins for a given formula
    [pf] *)
let rec simple_ins_formula (kb : KB.t) (pf : Expr.t) : KB.t list =
  let f = simple_ins_formula kb in
  match pf with
  | UnOp (Not, pf) -> f pf
  (* Conjunction and disjunction are treated the same *)
  | BinOp (pf1, And, pf2) | BinOp (pf1, Or, pf2) ->
      let ins_pf1 = f pf1 in
      let ins_pf2 = f pf2 in
      let ins = List_utils.cross_product ins_pf1 ins_pf2 KB.union in
      let ins = List_utils.remove_duplicates ins in
      List.map minimise_matchables ins
  | BinOp (f1, Impl, f2) ->
      simple_ins_formula kb (BinOp (UnOp (Not, f1), Or, f2))
  (* Relational formulae are all treated the same *)
  | BinOp (e1, _, e2) ->
      let ins_e1 = simple_ins_expr e1 in
      let ins_e2 = simple_ins_expr e2 in
      let ins = List_utils.list_product [ ins_e1; ins_e2 ] in
      let ins =
        List.map
          (fun ins ->
            List.fold_left (fun kb_ac kb -> KB.union kb_ac kb) KB.empty ins)
          ins
      in
      let ins = List_utils.remove_duplicates ins in
      List.map minimise_matchables ins
  | UnOp (_, e) ->
      e |> simple_ins_expr |> List_utils.remove_duplicates
      |> List.map minimise_matchables
  (* ForAll/Exists must exclude the binders *)
  | Exists (binders, pf) | ForAll (binders, pf) ->
      let binders =
        List.fold_left
          (fun acc (b, _) -> KB.add (Expr.LVar b) acc)
          KB.empty binders
      in
      let ins_pf = f pf in
      let ins = List.map (fun ins -> KB.diff ins binders) ins_pf in
      List.map minimise_matchables ins
  | Lit _
  | PVar _
  | LVar _
  | ALoc _
  | LstSub _
  | NOp _
  | EList _
  | ESet _
  | ConstructorApp _
  | FuncApp _
  | Cases _ -> []

(** [ins_outs_formula kb pf] returns a list of possible ins-outs pairs for a
    given formula [pf] under a given knowledge base [kb] *)
let ins_outs_formula (kb : KB.t) (pf : Expr.t) : (KB.t * outs) list =
  let default_ins = simple_ins_formula kb pf in
  let default_result : (KB.t * outs) list =
    List.map (fun ins -> (ins, [])) default_ins
  in
  match pf with
  | Lit (Bool _) -> [ (KB.empty, []) ]
  | BinOp (e1, (Equal | ValueEqual), e2) -> (
      L.verbose (fun fmt -> fmt "IO Equality: %a" Expr.pp pf);
      L.verbose (fun fmt ->
          fmt "Ins: %a" Fmt.(brackets (list ~sep:semi kb_pp)) default_ins);
      L.verbose (fun fmt -> fmt "KB: %a" kb_pp kb);
      let ike1, ike2 = (is_known_expr kb e1, is_known_expr kb e2) in
      L.verbose (fun fmt -> fmt "Known left: %b\tKnown right: %b" ike1 ike2);
      match (ike1, ike2) with
      (* Cannot progress if both sides are known *)
      | false, false | true, true -> default_result
      (* But maybe can if one is not known *)
      | _ ->
          (* Understand which side is known and which is unknown *)
          let ke, ue =
            match ike1 with
            | true -> (e1, e2)
            | false -> (e2, e1)
          in
          (* Try to learn outs from the other side *)
          let learned_outs = learn_expr kb ke ue in
          let outs = KB.of_list (fst (List.split learned_outs)) in
          (* Take away the learnable outs from the ins *)
          let ins = List.map (fun ins -> KB.diff ins outs) default_ins in
          let result = List.map (fun ins -> (ins, learned_outs)) ins in
          L.verbose (fun fmt ->
              fmt "Result: %a"
                Fmt.(
                  brackets
                    (list ~sep:semi (parens (pair ~sep:comma kb_pp outs_pp))))
                result);
          result)
  | BinOp (_, And, _) ->
      raise
        (Failure
           (Format.asprintf "ins_outs_formula: Should have been reduced: %a"
              Expr.pp pf))
  | _ -> default_result

(** [ins_outs_assertion kb a] returns a list of possible ins-outs pairs for a
    given assertion [a] under a given knowledge base [kb] *)
let ins_outs_assertion
    (pred_ins : (string, int list) Hashtbl.t)
    (kb : KB.t)
    (asrt : Asrt.atom) : (KB.t * outs) list =
  let get_pred_ins name =
    match Hashtbl.find_opt pred_ins name with
    | None -> raise (Failure ("ins_outs_assertion. Unknown Predicate: " ^ name))
    | Some ins -> ins
  in
  match (asrt : Asrt.atom) with
  | Emp -> []
  | a when Option.is_some (Asrt.as_definedness a) ->
      (* Ordered after ordinary matching steps, so learned witnesses are
         available. Do not demand variables in short-circuited operands. The
         checker proves each domain, and never learns an output or a fact. *)
      [ (KB.empty, []) ]
  | Pure form -> ins_outs_formula kb form
  | CorePred (_, lie, loe) -> ins_and_outs_from_lists kb lie loe
  (* The types assertion has no outs and requires all ins *)
  | Types [ (e, _) ] ->
      let ins = simple_ins_expr e in
      List.map (fun ins -> (ins, [])) ins
  | Types _ -> failwith "Impossible: non-atomic types assertion in get_pred_ins"
  | Wand { lhs = _, largs; rhs = rname, rargs } ->
      let r_ins = get_pred_ins rname in
      let _, llie, lloe =
        List.fold_left
          (fun (i, lie, loe) arg ->
            if List.mem i r_ins then (i + 1, arg :: lie, loe)
            else (i + 1, lie, arg :: loe))
          (0, [], []) rargs
      in
      ins_and_outs_from_lists kb (largs @ List.rev llie) lloe

(* A normalized heap can use fresh abstract locations whose disequalities
   reduce to true. Summary matching may later bind those locations to caller
   locations, so retain the source guards over their original logical names.
   Keep their normalization bindings too: heap export may have renamed the
   witnesses, and exact identity must preserve signed zero and NaN. *)
let retain_precondition_guards ~original ~bindings normalised =
  let guards = List.filter Asrt.is_pure_asrt original in
  let variables = Asrt.lvars guards in
  let bindings =
    List.filter_map
      (fun (variable, value) ->
        match variable with
        | Expr.LVar name
          when SS.mem name variables && not (Expr.equal variable value) ->
            Some (Asrt.Pure (Expr.BinOp (variable, ValueEqual, value)))
        | _ -> None)
      bindings
  in
  normalised @ bindings @ guards

let simplify_asrts ?(sorted = true) a =
  let rec aux (a : Asrt.atom) : Asrt.atom list =
    match a with
    | Pure (Lit (Bool true)) | Emp -> []
    | Pure (BinOp (f1, And, f2)) -> aux (Pure f1) @ aux (Pure f2)
    | Pure _ | CorePred _ | Wand _ -> [ a ]
    | Types _ -> (
        let a = Reduction.reduce_assertion [ a ] in
        match a with
        | [ Types les ] -> List.map (fun e -> Asrt.Types [ e ]) les
        | _ -> List.concat_map aux a)
  in
  let atoms = List.concat_map aux a in
  if List.mem (Asrt.Pure (Lit (Bool false))) atoms then
    [ Asrt.Pure (Lit (Bool false)) ]
  else if not sorted then atoms
  else
    let overlapping, separating = List.partition Asrt.is_pure_asrt atoms in
    (* Literal/Expr identity distinguishes signed zeros. Generic comparison
       would merge the two guards of a nonzero Number postcondition. *)
    let overlapping = List.sort_uniq Asrt.compare_atom overlapping in
    List.sort Asrt.prioritise (separating @ overlapping)

let plan_atoms ~prefer_direct ~preds kb atoms =
  let step_of_atom ~kb atom =
    (* Explicit core inputs cannot be supplied by learning its outputs. Defer
       that work until at least one original input alternative is available;
       retain every assertion and the original eligible matching path. *)
    let ineligible_core =
      match atom with
      | Asrt.CorePred (name, inputs, _)
        when Option.is_none (Asrt.as_user_pred_name name)
             && Option.is_none (Asrt.as_definedness atom) ->
          let alternatives = ins_from_exprs inputs in
          alternatives <> []
          && not (List.exists (fun ins -> KB.subset ins kb) alternatives)
      | _ -> false
    in
    if ineligible_core then None
    else
      ins_outs_assertion preds kb atom
      |> List.find_map (fun (ins, outs) ->
             if KB.subset ins kb then Some (atom, outs) else None)
  in
  (* A direct binding preserves the supplied value. An inverse such as
     1.1 - 1.0 can round differently from the witness for x + 1.0 = 1.1.
     Prefer exact bindings, then numeric ones, over arithmetic inversion. *)
  let next_step kb rest =
    let direct op = function
      | Asrt.Pure (BinOp (lhs, cmp, rhs)) as atom when cmp = op ->
          let learn var value =
            match var with
            | Expr.LVar _ when not (KB.mem var kb) -> is_known_expr kb value
            | _ -> false
          in
          if learn lhs rhs || learn rhs lhs then step_of_atom ~kb atom
          else None
      | _ -> None
    in
    match List_utils.pop_map (step_of_atom ~kb) rest with
    | Some ((Asrt.Pure _, _ :: _), _) as first when prefer_direct -> (
        match List_utils.pop_map (direct ValueEqual) rest with
        | Some _ as exact -> exact
        | None -> (
            match List_utils.pop_map (direct Equal) rest with
            | Some _ as numeric -> numeric
            | None -> first))
    | first -> first
  in
  let rec search current kb rest =
    L.tmi (fun m ->
        m "KNOWN: @[%a@].@\n@[<v 2>CUR MP:@\n%a@]@\nTO VISIT: @[%a@]" kb_pp kb
          pp_step_list current
          (Fmt.list ~sep:(Fmt.any "@\n") Asrt.pp_atom_full)
          rest);
    match rest with
    | [] ->
        let result = List.rev current in
        L.verbose (fun m -> m "Successfully created MP.");
        Ok result
    | rest -> (
        match next_step kb rest with
        | None ->
            L.verbose (fun m -> m "No assertions left to visit.");
            Error rest
        | Some (((_, outs) as step), rest) ->
            let learned = List.to_seq outs |> Seq.map fst |> KB.of_seq in
            let kb = KB.union kb learned in
            search (step :: current) kb rest)
  in
  search [] kb atoms

let s_init_atoms ~preds kb atoms =
  plan_atoms ~prefer_direct:!Config.Verification.total ~preds kb atoms

let prepare_atoms kb a =
  L.verbose (fun m -> m "Entering s-init on: %a\n\nKB: %a\n" Asrt.pp a kb_pp kb);
  let a =
    if !Config.Verification.total then
      List.concat_map
        (fun atom ->
          if Option.is_some (Asrt.as_definedness atom) then [ atom ]
          else Asrt.map Reduction.reduce_lexpr [ atom ])
        a
    else a
  in
  simplify_asrts a

let s_init ~preds kb a = s_init_atoms ~preds kb (prepare_atoms kb a)

(* A numeric binding can choose the wrong sign of zero. Keep the previous
   exact-first plan as an alternative even if the distinguishing constraint
   is indirect or negated. Both plans check every atom. *)
let case_plans ~preds kb a =
  let atoms = prepare_atoms kb a in
  let primary = s_init_atoms ~preds kb atoms in
  let learns_witness = function
    | Asrt.Pure _, _ :: _ -> true
    | _ -> false
  in
  match primary with
  | Ok steps when !Config.Verification.total && List.exists learns_witness steps ->
      let exact, rest =
        List.partition
          (function Asrt.Pure (BinOp (_, ValueEqual, _)) -> true | _ -> false)
          atoms
      in
      (match plan_atoms ~prefer_direct:false ~preds kb (exact @ rest) with
      | Ok other when not (List.equal equal_step steps other) ->
          [ primary; Ok other ]
      | _ -> [ primary ])
  | _ -> [ primary ]

let of_step_list ?post ?label (steps : step list) : t =
  let rec consume_steps = function
    | [] -> Finished post
    | p :: steps' -> ConsumeStep (p, consume_steps steps')
  in
  let consume_steps = consume_steps steps in
  match label with
  | None -> consume_steps
  | Some label -> LabelStep (label, consume_steps)

(** Adds a linear matching plan (without choices) to a possibly non-linear one.
    Will be under-optimised if a non-linear matching plan is passed on the lhs.
    We try to preserve order in which the assertions are added, as to maintain
    priorities set by the user. In the future, we could provide an option that
    automatically prioritizes the shortest MP on the left-hand side. *)
let rec add_linear_mp (current_mp : t) (mp_to_add : t) : t =
  let rec merge_into_left left right =
    match (left, right) with
    | ConsumeStep (stepl, restl), ConsumeStep (stepr, restr)
      when equal_step stepl stepr ->
        Some (ConsumeStep (stepl, add_linear_mp restl restr))
    | LabelStep (labell, restl), LabelStep (labelr, restr)
      when equal_label labell labelr ->
        Some (LabelStep (labell, add_linear_mp restl restr))
    | Finished postl, Finished postr when (Option.equal equal_post) postl postr
      -> Some current_mp
    | Choice (cl, cr), mp_to_add -> (
        (* We try to add the merge MP to the right choice*)
        match merge_into_left cr mp_to_add with
        | Some merged -> Some (Choice (cl, merged))
        | None -> (
            (* If it fails we try to add it to the left*)
            match merge_into_left cl mp_to_add with
            | Some merged -> Some (Choice (merged, cr))
            | None ->
                (* If this also fails, we put a choice between everything *)
                Some (Choice (cl, Choice (cr, mp_to_add)))))
    | _ -> None
  in
  match merge_into_left current_mp mp_to_add with
  | Some x -> x
  | None -> Choice (current_mp, mp_to_add)

(** This function builds a general (slightly optimised by selecting common
    roots) matching plan once the step list for each case has been decided. *)
let build_mp (cases : (step list * label option * post option) list) : t =
  let linear_mps =
    List.map (fun (steps, label, post) -> of_step_list ?label ?post steps) cases
  in
  match linear_mps with
  (* No alternatives is false; one alternative with no steps is emp. In
     particular, removing every contradictory postcondition must not turn a
     failed proof obligation into a successful empty match. *)
  | [] -> of_step_list [ (Asrt.Pure Expr.false_, []) ]
  | a :: r -> List.fold_left add_linear_mp a r

let plan_cases
    ?(use_params : bool option)
    (known_matchables : KB.t)
    (params : KB.t)
    (preds : (string, int list) Hashtbl.t)
    (asrts_posts : (Asrt.t * (label option * post option)) list) =
  let known_matchables =
    match use_params with
    | None -> known_matchables
    | Some _ -> KB.union known_matchables params
  in

  List.map
    (fun (asrt, (lab, posts)) ->
      let existentials =
        Option.fold
          ~some:(fun (_, names) ->
            SS.fold (fun x kb -> KB.add (Expr.LVar x) kb) names KB.empty)
          ~none:KB.empty lab
      in
      L.verbose (fun m -> m "Known matchables: %a\n" kb_pp known_matchables);
      L.verbose (fun m -> m "Existentials: %a\n" kb_pp existentials);
      let kb = KB.union known_matchables existentials in
      (kb, lab, posts, case_plans ~preds kb asrt))
    asrts_posts

let combine_cases cases =
  let mps =
    List.concat_map
      (fun (_, lab, posts, plans) ->
        List.map (fun plan -> (plan, lab, posts)) plans)
      cases
  in
  let successes, errors =
    List.partition_map
      (fun (mp, lab, post) ->
        match mp with
        | Error x -> Right x
        | Ok mp -> Left (mp, lab, post))
      mps
  in
  match (successes, errors) with
  | _, _ :: _ -> Error errors
  | successes, [] -> Ok (build_mp successes)

let init ?use_params known params preds posts =
  combine_cases (plan_cases ?use_params known params preds posts)

let unknown_lvars kb atom =
  SS.filter (fun x -> not (KB.mem (LVar x) kb)) (Asrt.lvars [ atom ])

(* A binding and the inputs it learns from must use a consistent order,
   including chains of aliases. Already known inputs (such as ret) don't
   connect witnesses. Checks that learn nothing still run in every plan. *)
let witness_groups kb direct exact =
  let bindings steps =
    List.fold_left
      (fun map (_, outs) ->
        List.fold_left (fun map (x, v) -> Expr.Map.add x v map) map outs)
      Expr.Map.empty steps
  in
  let primary, secondary = (bindings direct, bindings exact) in
  let differs x =
    let var = Expr.LVar x in
    match (Expr.Map.find_opt var primary, Expr.Map.find_opt var secondary) with
    | Some a, Some b -> not (Expr.equal a b)
    | _ -> false
  in
  let add groups = function
    | _, [] -> groups
    | atom, _ ->
        let names = unknown_lvars kb atom in
        if SS.is_empty names then groups
        else
          let joined, rest =
            List.partition (fun g -> not (SS.disjoint names g)) groups
          in
          List.fold_left SS.union names joined :: rest
  in
  List.fold_left add (List.fold_left add [] direct) exact
  |> List.filter (SS.exists differs)

(* Enumerate only mixed orders. Both uniform orders are already in the
   original plan. Build one candidate at a time, never a product tree. *)
let mixed_orders groups =
  let rec choices selected has_direct = function
    | [] when has_direct && not (SS.is_empty selected) -> Seq.return selected
    | [] -> Seq.empty
    | group :: rest ->
        fun () ->
          Seq.append (choices selected true rest)
            (choices (SS.union group selected) has_direct rest) ()
  in
  choices SS.empty false groups

let mixed_plans preds (kb, label, post, plans) =
  match plans with
  | [ Ok direct; Ok exact ] ->
      witness_groups kb direct exact |> mixed_orders
      |> Seq.map (fun selected () ->
             (* Partition the same atoms in both orders. Keep domain checks
                and cross-group comparisons after their inputs and recompute
                the bindings for the resulting order. *)
             let use_exact = function
               | (Asrt.Pure _ as atom), _ ->
                   let vars = unknown_lvars kb atom in
                   not (SS.is_empty vars) && SS.subset vars selected
               | _ -> false
             in
             let steps =
               List.filter use_exact exact
               @ List.filter (fun step -> not (use_exact step)) direct
             in
             match plan_atoms ~prefer_direct:false ~preds kb (List.map fst steps) with
             | Ok steps -> of_step_list ?post ?label steps
             | Error _ -> Totality.unsupported "Cannot plan mixed witness bindings.")
  | _ -> Seq.empty

type post_plans = { initial : t; alternatives : (unit -> t) Seq.t }

let init_post known preds posts =
  let cases = plan_cases known KB.empty preds posts in
  Result.map
    (fun initial ->
      let alternatives =
        List.to_seq cases |> Seq.flat_map (mixed_plans preds)
      in
      { initial; alternatives })
    (combine_cases cases)

let pp ft mp =
  let open Fmt in
  let rec aux ~prefix mp =
    match mp with
    | Choice (left, right) ->
        string ft prefix;
        pf ft "CHOICE@\n";
        string ft prefix;
        string ft "├── ";
        aux ~prefix:(prefix ^ "│   ") left;
        string ft prefix;
        string ft "└──";
        aux ~prefix:(prefix ^ "   ") right
    | ConsumeStep (step, t) ->
        pf ft "@[<h>· %a@]@\n" pp_step step;
        string ft prefix;
        aux ~prefix t
    | LabelStep (label, t) ->
        pf ft "· %a@\n" pp_label label;
        string ft prefix;
        aux ~prefix t
    | Finished post ->
        pf ft "===FINISHED=== POST: %a@\n%s@\n" (Fmt.Dump.option pp_post) post
          prefix
  in
  aux ~prefix:"" mp

(* Label completion runs during proof and at calls, even without use_subst.
   Only inputs may fix a postcondition variable. Keep unused declarations
   so calls can still supply them and check argument definedness. *)
let summary_label (case : Spec.st) =
  match Spec.label_vars_to_set case.ss_label with
  | Some (name, declared) when !Config.Verification.total ->
      let inputs = Asrt.lvars (fst case.ss_pre) in
      let outputs =
        List.fold_left
          (fun acc (post, _) -> SS.union acc (Asrt.lvars post))
          SS.empty case.ss_posts
      in
      Some (name, SS.diff declared (SS.diff outputs inputs))
  | label -> label

let init_specs (preds : (string, int list) Hashtbl.t) (specs : Spec.t list) :
    ((string, spec) Hashtbl.t, err) result =
  let u_specs = Hashtbl.create Config.medium_tbl_size in
  try
    List.iter
      (fun (spec : Spec.t) ->
        L.(
          verbose (fun m ->
              m "Attempting to create MP for a spec of %s : %d specs"
                spec.spec_name
                (List.length spec.spec_sspecs)));
        let params =
          KB.of_list (List.map (fun x -> Expr.PVar x) (Spec.input_params spec))
        in
        let sspecs :
            (Asrt.t * ((string * SS.t) option * (Flag.t * Asrt.t list) option))
            list =
          List.mapi
            (fun i (sspec : Spec.st) ->
              L.verbose (fun m ->
                  m "lab of sspec %d: @[<h>%a@]" i
                    Fmt.(
                      option
                        (brackets
                           (pair ~sep:(any ": ") string (list ~sep:comma string))))
                    sspec.ss_label);
              ( fst sspec.ss_pre,
                ( summary_label sspec,
                  Some (sspec.ss_flag, List.map fst sspec.ss_posts) ) ))
            spec.spec_sspecs
        in

        let mp = init ~use_params:true KB.empty params preds sspecs in
        match mp with
        | Error err ->
            raise (MPError (MPSpec (spec.spec_name, err), spec.spec_location))
            (* let msg = Printf.sprintf "Specification of %s cannot be turned into MP. %s"
                 spec.name (Spec.str spec) in
               L.fail msg *)
        | Ok mp ->
            L.(
              verbose (fun m ->
                  m "Successfully created MP of specification of %s"
                    spec.spec_name));
            L.tmi (fun m -> m "%a" pp mp);
            Hashtbl.replace u_specs spec.spec_name { data = spec; mp })
      specs;
    Ok u_specs
  with MPError e -> Error e

let init_lemmas (preds : (string, int list) Hashtbl.t) (lemmas : Lemma.t list) :
    ((string, lemma) Hashtbl.t, err) result =
  let u_lemmas = Hashtbl.create Config.medium_tbl_size in
  try
    List.iter
      (fun (lemma : Lemma.t) ->
        let params =
          KB.of_list (List.map (fun x -> Expr.PVar x) lemma.lemma_params)
        in
        let sspecs :
            (Asrt.t * ((string * SS.t) option * (Flag.t * Asrt.t list) option))
            list =
          List.map
            (fun spec ->
              ( fst spec.Lemma.lemma_hyp,
                (None, Some (Flag.Normal, List.map fst spec.lemma_concs)) ))
            lemma.lemma_specs
        in
        let mp = init ~use_params:true KB.empty params preds sspecs in
        match mp with
        | Error err ->
            raise
              (MPError (MPLemma (lemma.lemma_name, err), lemma.lemma_location))
            (* let msg = Printf.sprintf "Lemma %s cannot be turned into MP" lemma.name in
               L.fail msg *)
        | Ok mp ->
            L.(
              verbose (fun m ->
                  m "Successfully created MP of Lemma %s" lemma.lemma_name));
            Hashtbl.replace u_lemmas lemma.lemma_name { data = lemma; mp })
      lemmas;
    Ok u_lemmas
  with MPError e -> Error e

let plan_preds (preds : (string, Pred.t) Hashtbl.t) :
    ((string, pred) Hashtbl.t, err) result =
  let u_preds = Hashtbl.create Config.medium_tbl_size in
  let pred_ins =
    Hashtbl.fold
      (fun name (pred : Pred.t) pred_ins ->
        Hashtbl.add pred_ins name (Pred.ins_indexes pred);
        pred_ins)
      preds
      (Hashtbl.create Config.medium_tbl_size)
  in
  try
    Hashtbl.iter
      (fun name (pred : Pred.t) ->
        L.(verbose (fun m -> m "Attempting to create MP of predicate %s" name));
        let known_params =
          KB.of_list
            (List.map
               (fun i ->
                 let param, _ = List.nth pred.pred_params i in
                 Expr.PVar param)
               (Pred.ins_indexes pred))
        in

        let defs =
          List.map
            (fun (lab, def) ->
              let lab' =
                Option.map (fun (s, vars) -> (s, SS.of_list vars)) lab
              in
              (def, (lab', None)))
            pred.pred_definitions
        in
        let create_or_raise defs =
          match init known_params KB.empty pred_ins defs with
          | Error err ->
              raise (MPError (MPPred (pred.pred_name, err), pred.pred_loc))
          (* let msg = Printf.sprintf "Predicate definition of %s cannot be turned into MP" pred.name in
             L.fail msg *)
          | Ok mp -> mp
        in
        let def_mp = create_or_raise defs in
        L.verbose (fun m ->
            m "Successfully created MP of predicate %s:@\n%a" name pp def_mp);
        let guard_mp =
          Option.map
            (fun guard -> create_or_raise [ (guard, (None, None)) ])
            pred.pred_guard
        in
        Option.iter
          (fun mp ->
            L.verbose (fun m ->
                m "Successfully created MP of predicate's guard %s:@\n%a" name
                  pp mp))
          guard_mp;
        Hashtbl.replace u_preds name { pred; def_mp; guard_mp })
      preds;
    Ok u_preds
  with MPError e -> Error e

let init_preds preds =
  plan_preds (LogicPreprocessing.predicates_for_planning preds)

let init_prog ?preds_tbl ?selected_total_procs
    ?(unavailable = (SS.empty, SS.empty)) (prog : ('a, int) Prog.t) : 'a prog =
  (* Runtime predicate lookups and matching plans must see the same join.
     Plans supplied for a raw table may cover only one of its declarations. *)
  let preds = LogicPreprocessing.predicates_for_planning prog.preds in
  let prog, preds_tbl =
    if preds == prog.preds then (prog, preds_tbl)
    else ({ prog with preds }, None)
  in
  let res =
    let open Syntaxes.Result in
    let all_specs : Spec.t list =
      Prog.get_specs ~prefer_procedure_specs:!Config.Verification.total prog in
    let planned_specs =
      match selected_total_procs with
      | None -> all_specs
      | Some selected ->
          (* An unselected checked body cannot supply a total summary. Keep
             its attached spec in the program for the unchecked-call guards,
             but do not require a matching plan for its raw assertions. *)
          List.filter
            (fun (spec : Spec.t) ->
              match Prog.get_proc prog spec.spec_name with
              | Some { proc_spec = Some attached; _ } when attached.spec_to_verify ->
                  SS.mem spec.spec_name selected
              | _ -> true)
            all_specs
    in
    (* Keep declarations for resolution and the proved-summary guards, but
       never try to plan a group that produced no executable tests. *)
    let procs, lemmas = unavailable in
    let planned_specs = List.filter
      (fun (s : Spec.t) -> not (SS.mem s.spec_name procs)) planned_specs in
    let lemmas = List.filter
      (fun (l : Lemma.t) -> not (SS.mem l.lemma_name lemmas))
      (Prog.get_lemmas prog) in
    let* preds =
      match preds_tbl with
      | Some preds_tbl -> Ok preds_tbl
      | None -> plan_preds prog.preds
    in
    let pred_ins =
      Hashtbl.fold
        (fun name (pred : pred) pred_ins ->
          Hashtbl.add pred_ins name (Pred.ins_indexes pred.pred);
          pred_ins)
        preds
        (Hashtbl.create Config.medium_tbl_size)
    in
    let* lemmas =
      L.verbose (fun fmt -> fmt "Calculating MPs for lemmas");
      init_lemmas pred_ins lemmas
    in
    let+ specs = init_specs pred_ins planned_specs in
    let coverage : (string * int, int) Hashtbl.t =
      Hashtbl.create Config.big_tbl_size
    in
    {
      prog;
      specs;
      preds;
      lemmas;
      coverage;
      current_check = None;
      proved_lemmas = SS.empty;
      lemma_induction = None;
      totality = None;
      proved_total_procs = SS.empty;
      unsupported_totality_nodes = Hashtbl.create 0;
    }
  in
  match res with
  | Ok res -> res
  | Error (e, loc) ->
      let msg =
        Fmt.str "Creation of matching plans failed:@\n %a@\n@?" pp_err_ e
      in
      raise
        (Gillian_result.Exc.analysis_failure ~is_preprocessing:true ?loc msg)

let get_pred_def (pred_defs : preds_tbl_t) (name : string) : pred =
  match Hashtbl.find_opt pred_defs name with
  | Some mp_pred -> mp_pred
  | None -> Fmt.failwith "DEATH. PRED %s NOT DEFINED" name

let init_pred_defs () : preds_tbl_t = Hashtbl.create Config.medium_tbl_size

let get_procs (prog : 'a prog) : ('a, int) Proc.t list =
  Prog.get_procs prog.prog

let get_bispecs (prog : 'a prog) : BiSpec.t list = Prog.get_bispecs prog.prog

let get_lemma (prog : 'a prog) (name : string) : (lemma, unit) result =
  match Hashtbl.find_opt prog.lemmas name with
  | Some lemma -> Ok lemma
  | None -> Error ()

let pp_asrt
    ?(preds_printer : (Format.formatter -> string * Expr.t list -> unit) option)
    ~(preds : preds_tbl_t)
    (fmt : Format.formatter)
    (a : Asrt.t) =
  let pp_atom_asrt fmt = function
    | Asrt.CorePred (cp_name, ins, outs)
      when Option.is_some (Asrt.as_user_pred_name cp_name) -> (
        let name = Option.get (Asrt.as_user_pred_name cp_name) in
        let args = ins @ outs in
        match preds_printer with
        | Some pp_pred -> (Fmt.hbox pp_pred) fmt (name, args)
        | None -> (
            try
              let pred = get_pred_def preds name in
              (* The in/out split is carried by the assertion itself. *)
              let out_params = Pred.out_params pred.pred in
              let out_args = outs in
              let in_args = ins in
              let out_params_args = List.combine out_params out_args in
              let pp_out_params_args fmt (x, e) =
                Fmt.pf fmt "@[<h>%s: %a@]" x Expr.pp e
              in
              Fmt.pf fmt "%s(@[<h>%a@])" name
                (Pred.pp_ins_outs pred.pred Expr.pp pp_out_params_args)
                (in_args, out_params_args)
            with _ -> Asrt.pp fmt a))
    | a -> Asrt.pp_atom fmt a
  in
  Fmt.list ~sep:(Fmt.any " *@ ") pp_atom_asrt fmt a

let pp_sspec
    ?(preds_printer : (Format.formatter -> string * Expr.t list -> unit) option)
    ~(preds : preds_tbl_t)
    (fmt : Format.formatter)
    (sspec : Spec.st) =
  let pp_a = pp_asrt ?preds_printer ~preds in
  Fmt.pf fmt "[[ @[<hv>%a@] ]]@\n[[ @[<hv>%a@] ]]@\n%a" pp_a (fst sspec.ss_pre)
    Fmt.(list ~sep:semi pp_a)
    (List.map fst sspec.ss_posts)
    Flag.pp sspec.ss_flag

let pp_spec
    ?(preds_printer : (Format.formatter -> string * Expr.t list -> unit) option)
    ~(preds : preds_tbl_t)
    (fmt : Format.formatter)
    (spec : Spec.t) =
  let normal_specs, error_specs =
    List.partition
      (fun (spec : Spec.st) -> spec.ss_flag = Flag.Normal)
      spec.spec_sspecs
  in
  let pp_sspec = pp_sspec ?preds_printer ~preds in
  Fmt.pf fmt "@[<v 2>spec %s (@[<h>%a@])%a@\n%a;@\n%a@]" spec.spec_name
    Fmt.(list ~sep:comma string)
    spec.spec_params Spec.pp_raw_args spec
    Fmt.(list ~sep:(any "@\n") pp_sspec)
    normal_specs
    Fmt.(list ~sep:(any "@\n") pp_sspec)
    error_specs

let pp_normal_spec
    ?(preds_printer : (Format.formatter -> string * Expr.t list -> unit) option)
    ~(preds : preds_tbl_t)
    (fmt : Format.formatter)
    (spec : Spec.t) =
  let normal_specs =
    List.filter
      (fun (spec : Spec.st) -> spec.ss_flag = Flag.Normal)
      spec.spec_sspecs
  in
  let pp_sspec = pp_sspec ?preds_printer ~preds in
  Fmt.pf fmt "@[<v 2>spec %s (@[<h>%a@])%a@\n%a@]" spec.spec_name
    Fmt.(list ~sep:comma string)
    spec.spec_params Spec.pp_raw_args spec
    Fmt.(list ~sep:(any "@\n") pp_sspec)
    normal_specs

let add_spec (prog : 'a prog) (spec : Spec.t) : unit =
  let params = KB.of_list (List.map (fun x -> Expr.PVar x) (Spec.input_params spec)) in
  let proc =
    match Prog.get_proc prog.prog spec.spec_name with
    | None -> raise (Failure "DEATH. ADDING SPEC TO UNKNOWN PROC!")
    | Some proc -> proc
  in

  let pred_ins =
    Hashtbl.fold
      (fun name (pred : pred) pred_ins ->
        Hashtbl.add pred_ins name (Pred.ins_indexes pred.pred);
        pred_ins)
      prog.preds
      (Hashtbl.create Config.medium_tbl_size)
  in

  let posts_from_sspecs sspecs =
    List.map
      (fun (sspec : Spec.st) ->
        (fst sspec.ss_pre, Some (sspec.ss_flag, List.map fst sspec.ss_posts)))
      sspecs
  in

  let new_uspec (spec : Spec.t) : spec =
    let posts =
      List.map
        (fun (x, y) -> (x, (None, y)))
        (posts_from_sspecs spec.spec_sspecs)
    in
    let mp = init ~use_params:true KB.empty params pred_ins posts in
    match mp with
    | Error _ ->
        let msg =
          Fmt.str "Spec addition: specification of %s cannot be turned into MP."
            spec.spec_name
        in
        L.fail msg
    | Ok mp ->
        L.(
          verbose (fun m ->
              m "Successfully created MP of specification of %s" spec.spec_name));
        let new_spec : spec = { data = spec; mp } in
        new_spec
  in

  let extend_spec (uspec : spec) (sspecs : Spec.st list) : spec =
    let spec = Spec.extend uspec.data sspecs in
    let new_mp =
      List.fold_left
        (fun current_mp (asrt, post) ->
          match s_init ~preds:pred_ins params asrt with
          | Error _ ->
              if !Config.under_approximation then (
                L.verbose (fun m ->
                    m
                      "WARNING!!! IT IS NOT POSSIBLE TO BUILD MP FOR INFERRED \
                       SPEC of %s!PRE:@\n\
                       @[%a@]@\n"
                      uspec.data.spec_name Asrt.pp asrt);
                current_mp)
              else failwith "Couldn't build MP when extending spec!"
          | Ok step_list ->
              let new_mp = of_step_list ?post step_list in
              add_linear_mp current_mp new_mp)
        uspec.mp (posts_from_sspecs sspecs)
    in
    let uspec' : spec = { data = spec; mp = new_mp } in
    uspec'
  in

  let new_uspec =
    match Hashtbl.find_opt prog.specs spec.spec_name with
    | None -> new_uspec spec
    | Some uspec -> extend_spec uspec spec.spec_sspecs
  in

  Hashtbl.replace prog.specs spec.spec_name new_uspec;
  Hashtbl.replace prog.prog.procs spec.spec_name
    { proc with proc_spec = Some new_uspec.data }

let remove_spec (prog : 'a prog) spec_name =
  let proc = Prog.get_proc_exn prog.prog spec_name in
  Hashtbl.replace prog.prog.procs spec_name { proc with proc_spec = None };
  Hashtbl.remove prog.specs spec_name

let update_coverage (prog : 'a prog) (proc_name : string) (index : int) : unit =
  try
    let count = Hashtbl.find prog.coverage (proc_name, index) in
    Hashtbl.replace prog.coverage (proc_name, index) (count + 1)
  with Not_found -> Hashtbl.replace prog.coverage (proc_name, index) 0

let first_time_running (prog : 'a prog) (proc_name : string) (index : int) :
    bool =
  not (Hashtbl.mem prog.coverage (proc_name, index))

let pp_pred_defs fmt pred_defs =
  let pp_binding fmt (_, mp_pred) = Pred.pp fmt mp_pred.pred in
  Fmt.(hashtbl ~sep:(any "@\n") pp_binding) fmt pred_defs
