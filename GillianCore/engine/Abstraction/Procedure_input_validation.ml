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

type origin = Attached | Axiomatic

type case = {
  index : int;
  location : Location.t option;
  error : string option;
}

type contract = {
  owner : string;
  origin : origin;
  has_body : bool;
  spec : Spec.t;
  inputs : string list;
  cases : case list;
}

(* Direct indexed programs can declare a procedure without any commands.
   Its attached contract still determines axiom precedence. *)
let has_body = function
  | Some proc -> Array.length proc.Proc.proc_body > 0
  | None -> false

let uses_axiom ~total proc =
  not total || Option.is_none (Option.bind proc (fun p -> p.Proc.proc_spec))

(** Inspect all effective contracts before selection. Use the table key even
    when the header is malformed. Indices refer to the supplied declarations.
    On a second pass the expansion map translates these back to source slots. *)
let inspect ~total (prog : ('a, int) Prog.t) =
  let contracts = ref [] in
  let inspect_contract origin owner proc (spec : Spec.t) =
    let header = interface ~macros:prog.macros owner proc spec in
    let inputs = Spec.input_params spec in
    let allowed = SS.of_list inputs in
    let inspect_case index (s : Spec.st) =
      let pre, loc = s.ss_pre in
      let location = match loc with None -> spec.spec_location | _ -> loc in
      let error =
        match header with
        | Some _ -> header
        | None -> check_pre prog.preds allowed pre
      in
      { index; location; error }
    in
    let cases = List.mapi inspect_case spec.spec_sspecs in
    let has_body = has_body proc in
    contracts := { owner; origin; has_body; spec; inputs; cases } :: !contracts
  in
  Hashtbl.iter
    (fun name (proc : ('a, int) Proc.t) ->
      Option.iter (inspect_contract Attached name (Some proc)) proc.proc_spec)
    prog.procs;
  Hashtbl.iter
    (fun name spec ->
      let proc = Prog.get_proc prog name in
      if uses_axiom ~total proc then inspect_contract Axiomatic name proc spec)
    prog.only_specs;
  (* Preserve traversal order for callers that report only the first error. *)
  List.rev !contracts
