(* The CLI omits source metadata for precompiled GIL. Supply it here so
   both modes exercise the same verifier with the same input. *)
open Gillian
open IncrementalAnalysis
module PC = Js2jsil_lib.JS2GIL_ParserAndCompiler
module Parser = Gil_parsing.Make (PC.Annot)
module Memory = Combinators.Abstraction.Make (Semantics.Symbolic) (PC)
module State = Symbolic.SState.Make (Monadic.MonadicSMemory.Lift (Memory)) (PC)
module V = Abstraction.Verifier.Make (State) (PC) (Semantics.External)

(* Fresh processes can enumerate the same hash tables in different orders.
   Sort only table entries, preserving duplicates and all nested values. *)
let completed_file dir name =
  let path = Filename.concat dir name in
  let sort_rows = function
    | `List rows -> `List (List.sort Stdlib.compare rows)
    | _ -> failwith ("expected a table in " ^ path)
  in
  match name with
  | "verif_results.json" | "sources.json" ->
      Yojson.Safe.from_file path |> sort_rows |> Yojson.Safe.to_string
  | "call_graph.json" -> (
      match Yojson.Safe.from_file path with
      | `Assoc fields ->
          let sort_nodes = function
            | "nodes", nodes -> ("nodes", sort_rows nodes)
            | field -> field
          in
          Yojson.Safe.to_string (`Assoc (List.map sort_nodes fields))
      | _ -> failwith ("expected a graph in " ^ path))
  | _ -> In_channel.with_open_bin path In_channel.input_all

let compare_completed control retry =
  let files dir =
    Sys.readdir dir |> Array.to_list |> List.sort String.compare
  in
  let names = files control in
  if names <> files retry then failwith "different snapshot files";
  List.iter
    (fun name ->
      if completed_file control name <> completed_file retry name then
        failwith ("different evidence in " ^ name))
    names

let run incremental =
  let path = "input.gil" in
  let files = SourceFiles.make () in
  SourceFiles.add_source_file files ~path;
  let parsed = Result.get_ok (Parser.parse_eprog_from_file path) in
  let prog =
    Parser.eprog_to_prog ~other_imports:[] parsed.labeled_prog |> Result.get_ok
  in
  let prog = Verify.LogicPreprocessing.preprocess prog true in
  V.start_time := Unix.gettimeofday ();
  Gil_syntax.Prog_env.using_prog prog @@ fun () ->
  match V.verify_prog ~init_data:() prog incremental (Some files) with
  | Ok () -> 0
  | Error e ->
      let module E = Utils.Gillian_result.Error in
      prerr_endline (E.show e);
      E.to_error_code e

let () =
  if Sys.argv.(1) = "compare" then (
    compare_completed Sys.argv.(2) Sys.argv.(3);
    exit 0);
  Logging.Mode.set_mode Disabled;
  PC.initialize Verification;
  let incremental =
    match Sys.argv.(1) with
    | "full" -> false
    | "incremental" -> true
    | _ -> invalid_arg "expected full or incremental"
  in
  let status = run incremental in
  if status = 124 then (
    (* Observe both live tables before another invocation can reset them.
       Keep the verifier's own results directory untouched. *)
    let dir = Utils.Config.results_dir () in
    Utils.Config.set_result_dir "live";
    V.postprocess_files None;
    Utils.Config.set_result_dir dir);
  if Array.length Sys.argv = 3 && Sys.argv.(2) = "retry" then (
    if status <> 124 then failwith "expected an interrupted first run";
    Out_channel.with_open_text "mode" (fun out -> output_string out "control\n");
    exit (run incremental));
  exit status
