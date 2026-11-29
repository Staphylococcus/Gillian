(** Configuration for the framework

    This mostly consists of modifiable flags and hardcoded values *)

(** {2 Global config} *)

let under_approximation = ref false

let results_dir, set_result_dir =
  let rd = ref ".gillian" in
  ((fun () -> !rd), fun r -> rd := r)

let file_content_overrides : (string, string) Hashtbl.t = Hashtbl.create 0

let with_lexbuf file f =
  match Hashtbl.find_opt file_content_overrides file with
  | Some content -> Lexing.from_string content |> f
  | None ->
      let inx = open_in file in
      let lexbuf = Lexing.from_channel inx in
      let x = f lexbuf in
      let () = close_in inx in
      x

let entry_point = ref "main"
let json_ui = ref false
let ci = ref false
let current_exec_mode : Exec_mode.t ref = ref Exec_mode.Verification
let previously_normalised = ref false
let unfolding = ref true
let manual_proof = ref false
let max_branching = ref 100
let leak_check = ref false

(* let perform_syntax_checks = ref false *)
let lemma_proof = ref false
let dump_annots = ref false
let debug_log_verbose = ref false

(* FIXME: it seems like ngil files are never used anymore *)

(** {2 Hashtable sizes} *)

let small_tbl_size = 0
let medium_tbl_size = 0
let big_tbl_size = 0

(** {2 Bi-abduction config}
    These values seem to never be modified *)

let specs_to_stdout = ref false

(** {2 Debugging config} *)

(** Whether Gillian is running in debugger mode *)
let debug = ref false

(** {2 Printing config} *)

let no_heap = ref false

(** {2 Limited printing} *)

let pbn = ref false

(** {2 Statistics} *)

let stats = ref false

(** {2 Symbolic execution} *)

(** TODO: This should have a better name. *)

let bi_dflt = ref true
let bi_unfold_depth = ref 1
let bi_unroll_depth = ref 1
let bi_no_spec_depth = ref 0
let bi_ignore_procs : string list ref = ref []
let delay_entailment = ref true

(* If true, will dump a folder containing all smt queries made to the solver *)
let dump_smt = ref false

(** {2 Bulk testing} *)

(** If activated, at the end of bulk execution or bulk wpst, and only with the
    Rely runner, a list of all failures will be printed in [stdout] *)
let bulk_print_all_failures = ref true

(** {2 Runtime settings} *)

let set_runtime_paths, get_runtime_paths =
  let runtime_paths : string list ref = ref [] in
  let set ?default_folders ls =
    let new_runtime_paths =
      match (ls, default_folders) with
      | [], Some fs -> fs
      | l, _ -> l
    in
    runtime_paths := new_runtime_paths
  in
  let get () = !runtime_paths in
  (set, get)

(** @canonical Gillian.Utils.Config.Verification *)
module Verification = struct
  type things_to_verify = Specific | All | ProcsOnly | LemmasOnly

  let total = ref false
  let closed_entry = ref false
  (* These entries are checked from emp under the full closed-entry rules.
     Their results can only be used with no owned heap, including loop frames. *)
  let closed_initializers = ref Containers.SS.empty

  let with_closed_initializer f =
    let previous = !closed_entry in
    closed_entry := true;
    Fun.protect ~finally:(fun () -> closed_entry := previous) f

  (* A checked invariant can hide heap locations in predicates or loop frames.
     Never regain fixed-name allocation within the same verification, even on
     another symbolic branch or after restoring a frame. This process-wide
     restriction is conservative; it is not a path-local freshness claim. *)
  let closed_entry_heap_abstracted = ref false

  let with_fresh_closed_entry_heap_phase f =
    let previous = !closed_entry_heap_abstracted in
    closed_entry_heap_abstracted := false;
    Fun.protect ~finally:(fun () -> closed_entry_heap_abstracted := previous) f

  let proof_dependencies = ref ([] : (string * string) list)
  let proof_inline_before = ref ([] : (string * string) list)
  (* Verification-only final Store exports. Never caller facts or cached input. *)
  let proof_final_locals = ref ([] : (string * string * string) list)
  let procs_to_verify = ref ([] : string list)
  let lemmas_to_verify = ref ([] : string list)
  let things_to_verify = ref All
  let things_to_exclude = ref Containers.SS.empty

  let set_procs_to_verify = function
    | [] -> ()
    | a ->
        procs_to_verify := a;
        things_to_verify := Specific

  let set_lemmas_to_verify = function
    | [] -> ()
    | a ->
        lemmas_to_verify := a;
        things_to_verify := Specific
end

(** {2 Resetting}
    With the addition of in-file config statements, we want to be able to
    "reset" the config when analysis is run multiple times in one "instance",
    i.e. the LSP. *)
let reset_config_f = ref None

let reset_config () =
  match !reset_config_f with
  | Some f ->
      reset_config_f := None;
      f ()
  | None -> ()

let usage_logs = ref false
let usage_logs_file = ref "./gillian_usage_log.jsonl"
let usage_logs_git_ref = ref "HEAD"
