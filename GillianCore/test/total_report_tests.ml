open Utils
open Total_case_tests
module Report = Engine.Total_report
module Json = Yojson.Safe.Util

let with_case f =
  with_total [ "answer" ] @@ fun () ->
  let slots, result = run (program answer) in
  expect_success result;
  let slot = List.hd slots in
  Closed_entry.with_temp_directory @@ fun root ->
  let path = Filename.concat root "report.json" in
  let write expected body =
    Gillian_result.try_ @@ fun () ->
    Report.write ~path ~witnesses:Containers.SS.empty ~expected body
  in
  f slot write path

let require_incomplete path =
  let json = Yojson.Safe.from_file path in
  Alcotest.(check bool)
    "no evidence" false
    (Json.member "complete" json |> Json.to_bool);
  Json.member "results" json |> Json.to_list

let coverage problem () =
  with_case @@ fun slot write path ->
  let id = slot.identity in
  let other = { id with index = 1 } in
  let expected, emitted =
    match problem with
    | `Missing -> ([ id; other ], [ slot ])
    | `Duplicate -> ([ id; other ], [ slot; slot ])
    | `Kind -> ([ { id with kind = Lemma } ], [ slot ])
    | `Name -> ([ { id with name = "other" } ], [ slot ])
    | `Index -> ([ other ], [ slot ])
  in
  (match
     write expected (fun emit ->
         List.iter emit emitted;
         Ok ())
   with
  | Error (OperationError _) -> ()
  | _ -> Alcotest.fail "invalid coverage accepted");
  ignore (require_incomplete path)

let interrupt mode () =
  with_case @@ fun slot write path ->
  let result =
    write [ slot.identity ] (fun emit ->
        emit slot;
        match mode with
        | `Raise -> raise Exit
        | `Return -> Gillian_result.internal_error "aborted after last result")
  in
  Alcotest.(check bool) "run failed" true (Result.is_error result);
  match require_incomplete path with
  | [ row ] when Json.member "verdict" row = `String "proved" -> ()
  | _ -> Alcotest.fail "expected one provisional proof"

let induction () =
  with_total [ "answer" ] @@ fun () ->
  let cases = Cases.create (program answer) in
  let slot = List.hd (Cases.slots cases) in
  Closed_entry.with_temp_directory @@ fun root ->
  let path = Filename.concat root "induction.json" in
  let result =
    Report.write ~path ~witnesses:Containers.SS.empty
      ~expected:[ slot.identity ] (fun emit ->
        let inventory = Cases.observe cases emit in
        Cases.prepare (Some inventory) Procedure "answer" 0 1;
        let check = Cases.find (Some inventory) Procedure "answer" (0, 0) in
        expect_success
          (Cases.run check (fun () ->
               Cases.use_induction check;
               Cases.record check Passed;
               Ok ()));
        Cases.finish_group inventory Procedure "answer"
          (Gillian_result.operation_error "unavailable support"))
  in
  Alcotest.(check bool) "preserve negative run" true (Result.is_error result);
  let json = Yojson.Safe.from_file path in
  Alcotest.(check bool)
    "finished" true
    (Json.member "complete" json |> Json.to_bool);
  match Json.member "results" json |> Json.to_list with
  | [ row ] when Json.member "verdict" row = `String "unknown" -> ()
  | _ -> Alcotest.fail "published a proof before checking support"

let tests =
  List.map
    (fun (name, f) -> Alcotest.test_case name `Quick f)
    [
      ("missing result", coverage `Missing);
      ("duplicate cannot replace another case", coverage `Duplicate);
      ("unexpected kind", coverage `Kind);
      ("unexpected name", coverage `Name);
      ("unexpected case index", coverage `Index);
      ("exception after the last result", interrupt `Raise);
      ("fatal error after the last result", interrupt `Return);
      ("publish only after checking induction", induction);
    ]
