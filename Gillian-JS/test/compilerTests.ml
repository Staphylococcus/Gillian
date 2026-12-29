open Gillian.Gil_syntax
open Gillian.Utils
open Alcotest
module Compiler = Js2jsil_lib.JS2GIL_ParserAndCompiler

let compile mode path =
  Config.current_exec_mode := mode;
  Compiler.initialize mode;
  Compiler.parse_and_compile_files [ path ]

let program mode path =
  match compile mode path with
  | Ok { gil_progs = [ (_, prog) ]; _ } -> prog
  | Ok _ -> fail "Expected one JavaScript module"
  | Error e -> failf "%a" Gillian_result.Error.pp e

let assertions proc =
  Array.to_list proc.Proc.proc_body
  |> List.filter_map (function
       | annot, Some i, Cmd.Logic (SL (SepAssert (_, binders))) ->
           Some (i, annot, binders)
       | _ -> None)

let reachable proc start target =
  let visited = Array.make (Array.length proc.Proc.proc_body) false in
  let rec visit i =
    if i = target then true
    else if visited.(i) then false
    else (
      visited.(i) <- true;
      let _, _, cmd = proc.proc_body.(i) in
      List.exists visit (Cmd.successors cmd i))
  in
  visit start

let verification () =
  let prog = program Verification "trailing.js" in
  let procedure name = Proc.indexed_of_labeled (Prog.get_proc_exn prog name) in
  let lines =
    Array.of_list
      (In_channel.with_open_text "trailing.js" In_channel.input_lines)
  in
  let check_assertions name expected =
    let proc = procedure name in
    let found = assertions proc in
    let source (i, annot, _) =
      match Annot.Basic.get_origin_loc annot with
      | Some { loc_source; loc_start; loc_end } ->
          check string "source file" "trailing.js"
            (Filename.basename loc_source);
          let line = lines.(loc_start.pos_line - 1) in
          check int "end line" loc_start.pos_line loc_end.pos_line;
          check (pair int int) "comment span"
            (String.index line '/', String.length line)
            (loc_start.pos_column, loc_end.pos_column);
          loc_start.pos_line
      | None -> failf "%s command %d lacks a source location" name i
    in
    check (list int) name expected (List.map source found);
    (proc, found)
  in
  let _, fallthrough = check_assertions "fallthrough" [ 6; 7 ] in
  check
    (list (list string))
    "bind before use" [ [ "#seen" ]; [] ]
    (List.map (fun (_, _, binders) -> binders) fallthrough);
  let loop, body = check_assertions "loop" [ 55; 55 ] in
  List.iter
    (fun (i, annot, _) ->
      check bool "body reachable" true (reachable loop 0 i);
      check bool "loop annotation" true (Annot.Basic.get_loop_info annot <> []);
      check bool "loop back edge" true (reachable loop (i + 1) i))
    body;
  let ret, dead = check_assertions "afterReturn" [ 75 ] in
  List.iter
    (fun (i, _, _) ->
      check bool "return bypasses tactic" false (reachable ret 0 i))
    dead;
  let branch, taken = check_assertions "branch" [ 33; 33 ] in
  let guards_tactics = function
    | _, _, Cmd.GuardedGoto (_, yes, no) ->
        List.for_all
          (fun (i, _, _) ->
            reachable branch yes i && not (reachable branch no i))
          taken
    | _ -> false
  in
  check bool "only the true branch reaches both assertions" true
    (Array.exists guards_tactics branch.proc_body);
  ignore (check_assertions "empty" [ 19 ]);
  let check_binding name =
    let bindings =
      Array.to_list (procedure name).proc_body
      |> List.filter_map (function
           | _, _, Cmd.Call (call, _) -> call.bindings
           | _ -> None)
    in
    match bindings with
    | [ ("lbl", [ ("#x", Expr.Lit (Num 1.)) ]) ] -> ()
    | _ -> failf "%s should pass the substitution to exactly one call" name
  in
  List.iter check_binding [ "boundCall"; "boundConstructor" ];
  ignore (check_assertions "switchFallthrough" [ 84 ]);
  ignore (check_assertions "switchDirect" [ 96 ]);
  ignore (check_assertions "switchDefault" [ 109 ])

let concrete () =
  let prog = program Concrete "execution.js" in
  let procedures = List.map (Prog.get_proc_exn prog) [ "main"; "counted" ] in
  check bool "concrete execution has no separation logic" false
    (List.exists
       (fun proc ->
         Array.exists
           (function
             | _, _, Cmd.Logic (SL _) -> true
             | _ -> false)
           proc.Proc.proc_body)
       procedures)

let dangling () =
  match compile Verification "dangling.js" with
  | Error (Gillian_result.Error.CompilationError { msg; _ }) ->
      check bool "identify misplaced use_subst" true
        (String.ends_with
           ~suffix:"use_subst requires a function or constructor call"
           (String.trim msg))
  | Error e -> failf "%a" Gillian_result.Error.pp e
  | Ok _ -> fail "Accepted use_subst without a call"

let () =
  match Sys.argv.(1) with
  | "verification" -> verification ()
  | "concrete" -> concrete ()
  | "dangling" -> dangling ()
  | _ -> invalid_arg "unknown compiler test"
