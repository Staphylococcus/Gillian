open Total_cases

module Ids = Set.Make (struct
  type t = identity

  let compare = Stdlib.compare
end)

let reject message =
  raise
    (Gillian_result.Exc.Gillian_error
       (OperationError ("Total report: " ^ message)))

let io f =
  try f () with
  | Sys_error msg -> reject msg
  | Unix.Unix_error (error, _, _) -> reject (Unix.error_message error)

let result_json witnesses (slot : slot) =
  let { kind; name; index } = slot.identity in
  let kind =
    match kind with
    | Procedure -> "procedure"
    | Lemma -> "lemma"
  in
  let verdict, fields =
    match verdict slot with
    | Proved -> ("proved", [])
    | Vacuously_proved why -> ("vacuously_proved", [ ("reason", `String why) ])
    | Unknown why -> ("unknown", [ ("reason", `String why) ])
    | Unproved failure ->
        let diagnostic =
          Gillian_result.Error.analysis_failure_to_yojson failure.diagnostic
        in
        let bindings =
          match Total_witness.project ~requested:witnesses slot with
          | None -> []
          | Some w -> [ ("bindings", Total_witness.bindings_to_yojson w) ]
        in
        ("unproved", ("diagnostic", diagnostic) :: bindings)
  in
  `Assoc
    ([
       ("kind", `String kind);
       ("name", `String name);
       ("index", `Int index);
       ("verdict", `String verdict);
     ]
    @ fields)

(* Keep a parseable, incomplete checkpoint between groups. Overwrite only the
   closing delimiters when appending. A hard interruption during a write can
   truncate the document, but only the final seek can ever set complete. *)
let write ~path ~witnesses ~expected run =
  let pending =
    List.fold_left
      (fun ids id ->
        if Ids.mem id ids then reject "duplicate original case";
        Ids.add id ids)
      Ids.empty expected
    |> ref
  in
  let out =
    io (fun () ->
        open_out_gen
          [ Open_wronly; Open_creat; Open_excl; Open_binary ]
          0o600 path)
  in
  Fun.protect ~finally:(fun () -> close_out_noerr out) @@ fun () ->
  let checkpoint () =
    let pos = pos_out out in
    output_string out "]}\n";
    flush out;
    seek_out out pos
  in
  let flag =
    io (fun () ->
        output_string out {|{"version":1,"complete":|};
        let pos = pos_out out in
        output_string out {|false,"results":[|};
        checkpoint ();
        pos)
  in
  let first = ref true in
  let emit (slot : slot) =
    if not (Ids.mem slot.identity !pending) then
      reject "duplicate or unexpected result";
    let json = Yojson.Safe.to_string ~std:true (result_json witnesses slot) in
    if not (String.is_valid_utf_8 json) then reject "invalid UTF-8 in result";
    io (fun () ->
        if not !first then output_char out ',';
        output_string out json;
        checkpoint ());
    first := false;
    pending := Ids.remove slot.identity !pending
  in
  let result = run emit in
  match result with
  | Error (Gillian_result.Error.InternalError _ | CompilationError _) -> result
  | _ ->
      if not (Ids.is_empty !pending) then reject "missing original case results";
      io (fun () ->
          let file = Unix.fstat (Unix.descr_of_out_channel out) in
          let current = Unix.stat path in
          if file.st_dev <> current.st_dev || file.st_ino <> current.st_ino then
            reject "output path changed during verification";
          seek_out out flag;
          output_string out "true ";
          close_out out);
      result
