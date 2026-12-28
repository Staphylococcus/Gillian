open Cmdliner
open Command_line_utils
open Syntaxes.Result
module L = Logging

module Make
    (ID : Init_data.S)
    (PC : ParserAndCompiler.S with type init_data = ID.t)
    (Verification :
      Verifier.S with type annot = PC.Annot.t and type SPState.init_data = ID.t)
    (Gil_parsing : Gil_parsing.S with type annot = PC.Annot.t)
    (Debug_adapter : Debug_adapter.S) : Console.S = struct
  module Common_args = Common_args.Make (PC)
  open Common_args

  let no_lemma_proof =
    let doc = "Do not verify the proofs of lemmas." in
    Arg.(value & flag & info [ "no-lemma-proof" ] ~doc)

  let total =
    let doc =
      "Require total correctness in the supported GIL fragment: direct calls, \
       acyclic control flow and natural-ranked self recursion."
    in
    Arg.(value & flag & info [ "total" ] ~doc)

  (* Keep --total as the only option with its prefix. Cmdliner accepts even
     --t as an abbreviation, while a one-letter alias would define -t. *)
  let proof_report =
    let doc =
      "Write a versioned JSON result for each original case to a new FILE. \
       Requires --total. Only a complete report supplies evidence."
    in
    Arg.(value & opt (some string) None & info [ "proof-report" ] ~doc ~docv:"FILE")

  let proof_witness =
    let doc =
      "Request a logical variable (for example '#n') from each failed check's \
       saved model. Repeat for more names. Requires --proof-report."
    in
    Arg.(value & opt_all string [] & info [ "proof-witness" ] ~doc ~docv:"NAME")

  let procs_only =
    let doc = "Only verify procs." in
    Arg.(value & flag & info [ "procs-only" ] ~doc)

  let closed_entry =
    let doc =
      "Check one parameterless entry from an empty state. Requires --total; \
       executes helper bodies without heap abstraction or reusable summaries."
    in
    Arg.(value & flag & info [ "closed-entry" ] ~doc)

  let closed_initializer =
    let doc =
      "Prove NAME from emp under closed-entry rules before its callers. Requires \
       --total without --closed-entry. Its result is usable only from an empty \
       owned heap, including predicate and loop frames; it is not frameable."
    in
    Arg.(value & opt_all string [] & info [ "closed-initializer" ] ~doc ~docv:"NAME")

  let proc_arg =
    let doc =
      "Specifies a procedure or list of procedures that should be verified. By \
       default, everything is verieid, but only if neither --proc nor --lemma \
       is specified. A combination of --lemma and --proc can be used."
    in
    let docv = "PROC_NAME" in
    Arg.(value & opt_all string [] & info [ "proc" ] ~doc ~docv)

  let proof_dependency =
    let doc =
      "Prove CALLEE before CALLER for a resolved dynamic call. Both must be \
       selected under --total, without --closed-entry. This only orders \
       proofs; it does not select procedures, resolve calls or discharge \
       obligations."
    in
    Arg.(
      value
      & opt_all (pair ~sep:':' string string) []
      & info [ "proof-dependency" ] ~doc ~docv:"CALLER:CALLEE")

  let proof_inline_before =
    let doc =
      "Order CALLER before CALLEE in fresh total procedure verification. \
       When CALLER's proof reaches CALLEE, check its actual body. Both \
       procedures must be selected and proved in this run."
    in
    Arg.(
      value
      & opt_all (pair ~sep:':' string string) []
      & info [ "proof-inline-before" ] ~doc ~docv:"CALLER:CALLEE")

  let lemma_arg =
    let doc =
      "Specifies a procedure or list of lemmas that should be verified. By \
       default, everything is verified, but only if neither --proc nor --lemma \
       is specified. A combination of --lemma and --proc can be used."
    in
    let docv = "LEMMA_NAME" in
    Arg.(value & opt_all string [] & info [ "lemma" ] ~doc ~docv)

  let proof_final_local =
    let parse text = match String.split_on_char ':' text with
      | [proc;source;target] when proc <> "" && source <> "" &&
          String.length target > 1 && target.[0] = '#' ->
          Ok (proc,source,target)
      | _ -> Error (`Msg "Expected PROC:LOCAL:#WITNESS")
    in
    let print fmt (proc,source,target) =
      Format.fprintf fmt "%s:%s:%s" proc source target in
    let doc = "Export an existing final local as a fresh public POST witness. " ^
      "Requires a selected, complete, verified normal body under --total; " ^
      "adds only checked verification equalities, never caller assumptions. " ^
      "Incremental/cached verification is not allowed." in
    Arg.(value & opt_all (conv (parse,print)) [] &
      info ["proof-final-local"] ~doc ~docv:"PROC:LOCAL:#WITNESS")

  let no_unfold =
    let doc = "Disable automatic unfolding of non-recursive predicates." in
    Arg.(value & flag & info [ "no-unfold" ] ~doc)

  let manual =
    let doc = "Disable automatic folding and unfolding heuristics." in
    Arg.(value & flag & info [ "m"; "manual" ] ~doc)

  let usage_logs =
    let doc = "Write usage logs" in
    Arg.(value & flag & info [ "usage-logs" ] ~doc)

  let usage_logs_git_ref =
    let doc = "Git ref against which files are compared for usage logs" in
    Arg.(value & opt string "HEAD" & info [ "usage-logs-ref" ] ~doc)

  let usage_logs_file =
    let doc = "File to write usage logs to" in
    Arg.(
      value
      & opt string "./gillian_usage_log.jsonl"
      & info [ "usage-logs-file" ] ~doc)

  let parse_eprog files already_compiled =
    if not already_compiled then
      let+ progs = PC.parse_and_compile_files files in
      let e_progs = progs.gil_progs in
      let () = Gil_parsing.cache_labelled_progs (List.tl e_progs) in
      let e_prog = snd (List.hd e_progs) in
      let source_files = progs.source_files in
      (e_prog, progs.init_data, Some source_files)
    else
      let+ e_prog, init_data =
        let* Gil_parsing.{ labeled_prog; init_data } =
          Gil_parsing.parse_eprog_from_file (List.hd files)
        in
        let+ init_data =
          match ID.of_yojson init_data with
          | Ok d -> Ok d
          | Error e -> Gillian_result.compilation_error e
        in
        (labeled_prog, init_data)
      in
      (e_prog, init_data, None)

  let verify ?report files already_compiled outfile_opt no_unfold incremental =
    Gillian_result.try_ @@ fun () ->
    let* () =
      if !Config.Verification.proof_final_locals <> [] &&
         ((not !Config.Verification.total) || incremental) then
        Gillian_result.operation_error
          "Final-local bindings require fresh total verification."
      else Ok ()
    in
    let* () =
      if
        !Config.Verification.proof_dependencies <> []
        && ((not !Config.Verification.total)
           || !Config.Verification.closed_entry)
      then
        Gillian_result.operation_error
          "Proof dependencies require --total without --closed-entry."
      else Ok ()
    in
    let* () =
      if
        !Config.Verification.proof_inline_before <> []
        && ((not !Config.Verification.total)
           || !Config.Verification.closed_entry || incremental)
      then
        Gillian_result.operation_error
          "Early inlining requires fresh total procedure verification."
      else Ok ()
    in
    let* () =
      if not (Containers.SS.is_empty !Config.Verification.closed_initializers)
         && ((not !Config.Verification.total) || !Config.Verification.closed_entry)
      then Gillian_result.operation_error
        "Closed initializers require --total without --closed-entry."
      else Ok ()
    in
    Verification.start_time := Unix.gettimeofday ();
    Fmt.pr "Parsing and compiling...\n@?";
    let* e_prog, init_data, source_files_opt =
      parse_eprog files already_compiled
    in
    let () =
      let pp_annot fmt annot =
        Fmt.pf fmt "%a"
          (Yojson.Safe.pretty_print ?std:None)
          (PC.Annot.to_yojson annot)
      in
      burn_gil
        ~pp_prog:(Prog.pp_labeled ~pp_annot)
        ~init_data:(ID.to_yojson init_data) e_prog outfile_opt
    in
    (* Prog.perform_syntax_checks e_prog; *)
    Fmt.pr "Preprocessing...\n@?";
    let* prog =
      Gil_parsing.eprog_to_prog ~other_imports:PC.other_imports e_prog
    in
    Linked_program_capture.with_session @@ fun capture ->
    let () = Linked_program_capture.capture capture ~phase:"linked"
      ~annot_to_json:PC.Annot.to_yojson ~annot_of_json:PC.Annot.of_yojson prog in
    let () =
      L.verbose (fun m ->
          m "@\nProgram as parsed:@\n%a@\n"
            (Prog.pp_indexed ?pp_annot:None)
            prog)
    in
    let check cases =
      let prog = LogicPreprocessing.preprocess ?cases prog (not no_unfold) in
      let () =
        L.verbose (fun m ->
            m "@\nProgram after logic preprocessing:@\n%a@\n"
              (Prog.pp_indexed ?pp_annot:None)
              prog)
      in
      let () = Linked_program_capture.capture capture ~phase:"post-logic"
        ~annot_to_json:PC.Annot.to_yojson ~annot_of_json:PC.Annot.of_yojson prog in
      Prog_env.using_prog prog @@ fun () ->
      Verification.verify_prog ?cases ~init_data prog incremental source_files_opt
    in
    if not !Config.Verification.total then check None
    else
      let cases = Total_cases.create prog in
      match report with
      | None -> check (Some cases)
      | Some (path, witnesses) ->
          let slots = Total_cases.slots cases in
          let expected = List.map (fun (s : Total_cases.slot) -> s.identity) slots in
          Total_report.write ~path ~witnesses ~expected @@ fun emit ->
          (* Excluded targets have no proof group. Their verdict is fixed from
             the outset, even if a trusted case belongs to an active group. *)
          List.iter (fun (s : Total_cases.slot) -> if s.skipped then emit s) slots;
          let observe (s : Total_cases.slot) = if not s.skipped then emit s in
          check (Some (Total_cases.observe cases observe))

  let verify_once
      files
      already_compiled
      outfile_opt
      no_unfold
      stats
      no_lemma_proof
      manual
      incremental
      procs_to_verify
      lemmas_to_verify
      procs_only
      total
      closed_entry
      closed_initializers
      proof_dependencies
      proof_inline_pairs
      proof_final_locals
      report_path
      witness_names
      () =
    (* Attention: if you plan to add UX verification, you must be careful about predicates.
       In our current formalism, they must be stricly exact. *)
    let () = Fmt_tty.setup_std_outputs () in
    let () = Config.Verification.total := total in
    let () = Config.Verification.closed_entry := closed_entry in
    let () = Config.Verification.closed_initializers := Containers.SS.of_list closed_initializers in
    let () = Config.Verification.proof_dependencies := proof_dependencies in
    let () = Config.Verification.proof_inline_before := proof_inline_pairs in
    let () = Config.Verification.proof_final_locals := proof_final_locals in
    let () = Config.stats := stats in
    let () = Config.lemma_proof := not no_lemma_proof in
    let () = Config.current_exec_mode := Verification in
    let () = PC.initialize Verification in
    let () = Config.manual_proof := manual in
    let () =
      match (procs_to_verify, lemmas_to_verify, procs_only) with
      | [], [], true -> Config.Verification.things_to_verify := ProcsOnly
      | _ ->
          Config.Verification.set_procs_to_verify procs_to_verify;
          Config.Verification.set_lemmas_to_verify lemmas_to_verify
    in
    let r =
      match (report_path, witness_names) with
      | None, [] -> verify files already_compiled outfile_opt no_unfold incremental
      | None, _ -> Gillian_result.operation_error "--proof-witness requires --proof-report."
      | Some _, _ when not total || incremental ->
          Gillian_result.operation_error "--proof-report requires fresh verification with --total."
      | Some _, names when not (List.for_all Names.is_lvar_name names) ->
          Gillian_result.operation_error "--proof-witness requires a logical name starting with #."
      | Some path, names ->
          verify ~report:(path, Containers.SS.of_list names)
            files already_compiled outfile_opt no_unfold incremental
    in
    let () = if stats then L.Statistics.print_statistics () in
    let () = Common_args.exit_on_error r in
    exit 0

  let cmd_name = "verify"

  let verify_t =
    Term.(
      const verify_once $ files $ already_compiled $ output_gil $ no_unfold
      $ stats $ no_lemma_proof $ manual $ incremental $ proc_arg $ lemma_arg
      $ procs_only $ total $ closed_entry $ closed_initializer $ proof_dependency
      $ proof_inline_before $ proof_final_local $ proof_report $ proof_witness)

  let verify_info =
    let doc = "Verifies a file of the target language" in
    let man =
      [
        `S Manpage.s_description;
        `P "Verifies a given file, after compiling it to GIL";
      ]
    in
    Cmd.info ~exits:Common_args.exit_code_info cmd_name ~doc ~man

  let verify_cmd = Console.Normal (Cmd.v verify_info (Common_args.use verify_t))

  module Debug = struct
    let debug_verify_info =
      let doc = "Starts Gillian in debugging mode for verification" in
      let man =
        [
          `S Manpage.s_description;
          `P
            "Starts Gillian in debugging mode for verification, which \
             communicates via the Debug Adapter Protocol";
        ]
      in
      Cmd.info cmd_name ~doc ~man

    let start_debug_adapter
        procs_only
        manual
        usage_logs
        usage_logs_git_ref
        usage_logs_file
        () =
      Config.current_exec_mode := Utils.Exec_mode.Verification;
      let () =
        if procs_only then Config.Verification.(things_to_verify := ProcsOnly)
      in
      Config.manual_proof := manual;
      Config.usage_logs := usage_logs;
      Config.usage_logs_git_ref := usage_logs_git_ref;
      Config.usage_logs_file := usage_logs_file;
      Debug_adapter.start ()

    let debug_verify_t =
      Common_args.use
        Term.(
          const start_debug_adapter $ procs_only $ manual $ usage_logs
          $ usage_logs_git_ref $ usage_logs_file)

    let debug_verify_cmd =
      Console.Debug (Cmd.v debug_verify_info debug_verify_t)
  end

  module Lsp = struct
    let debug_verify_info =
      let doc = "Starts Gillian in language server mode for verification" in
      let man =
        [
          `S Manpage.s_description;
          `P
            "Starts Gillian in language server mode for verification, which \
             communicates via the Language Server Protocol";
        ]
      in
      Cmd.info cmd_name ~doc ~man

    let start_language_server
        procs_only
        manual
        usage_logs
        usage_logs_git_ref
        usage_logs_file
        () =
      Config.current_exec_mode := Utils.Exec_mode.Verification;
      let () =
        if procs_only then Config.Verification.(things_to_verify := ProcsOnly)
      in
      Config.manual_proof := manual;
      Config.usage_logs := usage_logs;
      Config.usage_logs_git_ref := usage_logs_git_ref;
      Config.usage_logs_file := usage_logs_file;
      let analyse file = verify [ file ] false None false false in
      Lsp_server.run analyse

    let lsp_verify_t =
      Common_args.use
        Term.(
          const start_language_server
          $ procs_only $ manual $ usage_logs $ usage_logs_git_ref
          $ usage_logs_file)

    let lsp_verify_cmd = Console.Lsp (Cmd.v debug_verify_info lsp_verify_t)
  end

  let cmds = [ verify_cmd; Debug.debug_verify_cmd; Lsp.lsp_verify_cmd ]
end
