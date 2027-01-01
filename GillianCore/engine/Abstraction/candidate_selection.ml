(** Select a stored predicate or magic wand without consuming it. Inputs
    determine eligibility. Output hints guide selection. The caller checks the
    selected outputs either immediately or after unfolding. *)

type 'a candidate_score = {
  item : 'a;
  order : int;
  values : Expr.t list;
  matched : int;
  hints : (Expr.t * exn) list;
}

let known_outputs ins args =
  let _, count =
    List.fold_left
      (fun (i, n) arg ->
        if Containers.SI.mem i ins || Option.is_none arg then (i + 1, n)
        else (i + 1, n + 1))
      (0, 0) args
  in
  count

let outranks best row score =
  score > best.matched || (score = best.matched && row.order <= best.order)

let prefer best row = if outranks best row row.matched then row else best
let same_row a b = [%eq: Expr.t list] a.values b.values
let maximum row = row.matched + List.length row.hints

(* For immediate checks only a full match can succeed. Use the earliest
   possible full match when the current winner is one of these rows and
   no other row could succeed independently. The walker's required check
   will either prove that choice or rule out all of them. *)
let immediate ~count best pending =
  match List.filter (fun row -> maximum row = count) pending with
  | [] -> best
  | { hints = []; _ } :: _ -> best
  | ({ hints = (_, e) :: _; _ } as first) :: rest as possible ->
      let keys row = Expr.Set.of_list (List.map fst row.hints) in
      let required = keys first in
      if
        (not (List.exists (same_row best) possible))
        || List.exists
             (fun row -> not (Expr.Set.subset required (keys row)))
             rest
      then raise e;
      first

(* An unfold may bind fresh variables or establish new facts. Even a
   partial score can therefore select a resource that will succeed.
   To maximize a challenger's lead, count each unresolved equality as
   true if it helps the challenger at least as much as the winner. On a
   tie this also maximizes its score against the fixed syntactic score.
   Both comparisons must use the same answers. *)
let can_displace best winner row =
  let add delta counts (key, _) =
    Expr.Map.update key
      (fun n -> Some (Option.value ~default:0 n + delta))
      counts
  in
  let counts = List.fold_left (add 1) Expr.Map.empty row.hints in
  let counts = List.fold_left (add (-1)) counts winner.hints in
  let score c =
    List.fold_left
      (fun n (key, _) -> if Expr.Map.find key counts >= 0 then n + 1 else n)
      c.matched c.hints
  in
  let points = score row in
  outranks best row points
  && outranks { winner with matched = score winner } row points

let after_unfold best pending =
  (* If the syntactic pass still wins, a challenger must beat both its
     fixed score and the semantic score of that same resource. *)
  let winner =
    match List.find_opt (same_row best) pending with
    | Some row -> row
    | None -> best
  in
  let check row =
    match row.hints with
    | (_, e) :: _
      when (not (same_row best row))
           && outranks best row (maximum row)
           && can_displace best winner row -> raise e
    | _ -> ()
  in
  List.iter check pending;
  best

let find_best ~outputs ~args ~ins ~on_error ~semantic_eq ~initial candidates =
  let ins_count = Containers.SI.cardinal ins in
  let known_outs_count = known_outputs ins args in
  let open Gillian_result.Exc in
  (* All rows in this lookup share a path condition. Record only decisions,
     using an unordered key so either orientation settles the same hint.
     Keep the actual solver query in its original orientation. *)
  let decisions = ref Expr.Map.empty in
  let equality_key l r =
    if Expr.compare l r <= 0 then Expr.BinOp (l, Equal, r)
    else Expr.BinOp (r, Equal, l)
  in
  let decide compare_values left right =
    let key = equality_key left right in
    match Expr.Map.find_opt key !decisions with
    | Some answer -> answer
    | None ->
        let answer = compare_values left right in
        decisions := Expr.Map.add key answer !decisions;
        answer
  in
  let equal =
    match semantic_eq with
    | None -> Expr.equal
    | Some f -> decide f
  in
  (* A later comparison may settle earlier hints, even on partial rows. *)
  let refresh row =
    let matched, hints =
      List.fold_left
        (fun (n, remaining) ((key, _) as hint) ->
          match Expr.Map.find_opt key !decisions with
          | Some true -> (n + 1, remaining)
          | Some false -> (n, remaining)
          | None -> (n, hint :: remaining))
        (row.matched, []) row.hints
    in
    { row with matched; hints }
  in
  let full row =
    maximum row = known_outs_count
    && List.for_all
         (fun (key, _) -> Expr.Map.find_opt key !decisions = Some true)
         row.hints
  in
  let score_candidate order (item, values) =
    let rec score i inputs matched hints vs targets =
      match (vs, targets) with
      | [], [] when inputs = ins_count ->
          Some { item; order; values; matched; hints }
      | cv :: vs, tv :: targets -> (
          let matches v = equal cv v in
          match tv with
          | _ when Containers.SI.mem i ins ->
              if Option.fold ~none:false ~some:matches tv then
                score (i + 1) (inputs + 1) matched hints vs targets
              else None
          | None -> score (i + 1) inputs matched hints vs targets
          | Some v -> (
              match matches v with
              | true -> score (i + 1) inputs (matched + 1) hints vs targets
              | false -> score (i + 1) inputs matched hints vs targets
              | exception (Verification_inconclusive _ as e) ->
                  let hint = (equality_key cv v, e) in
                  score (i + 1) inputs matched (hint :: hints) vs targets))
      | _ -> None
    in
    try score 0 0 0 [] values args with
    | (Verification_inconclusive _ | Gillian_internal_error _) as e -> raise e
    | e ->
        on_error e;
        None
  in
  let rec scan order best pending = function
    | [] -> (best, pending)
    | _ when Option.fold ~none:false ~some:full best || List.exists full pending
      -> (best, pending)
    | values :: rest -> (
        match score_candidate order values with
        | None -> scan (order + 1) best pending rest
        | Some row ->
            let pending = if row.hints = [] then pending else row :: pending in
            let best =
              match best with
              | None -> row
              | Some b -> prefer b row
            in
            scan (order + 1) (Some best) pending rest)
  in
  (* The syntactic winner has priority on an equal score. *)
  let initial = Option.map (fun row -> { row with order = -1 }) initial in
  match scan 0 initial [] candidates with
  | best, [] -> best
  | None, _ -> None
  | Some best, pending ->
      let pending = List.rev_map refresh pending in
      let best = List.fold_left prefer best pending in
      Some
        (match outputs with
        | `Immediate -> immediate ~count:known_outs_count best pending
        | `After_unfold -> after_unfold best pending)

(* Prefer the syntactic winner on ties, otherwise the earliest candidate.
   A complete syntactic match needs no solver calls. *)
let select ?(outputs = `Immediate) ~args ~ins ~on_error ~semantic_eq candidates
    =
  let initial =
    find_best ~outputs ~args ~ins ~on_error ~semantic_eq:None ~initial:None
      candidates
  in
  let equal l r = Expr.equal l r || semantic_eq l r in
  find_best ~outputs ~args ~ins ~on_error ~semantic_eq:(Some equal) ~initial
    candidates
  |> Option.map (fun c -> c.item)

let highest_score ~args ~ins ~equal candidates =
  find_best ~outputs:`Immediate ~args ~ins ~on_error:raise
    ~semantic_eq:(Some equal) ~initial:None candidates
  |> Option.map (fun c -> (c.item, c.matched))
