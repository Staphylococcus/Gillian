open Gil_syntax
open Utils
open Total_case_tests
module W = Engine.Total_witness

let selection () =
  let verify names =
    with_total [ "answer" ] @@ fun () ->
    Smt.clear_query_caches ();
    let (slots, result), commands =
      Smt.trace_commands (fun () ->
          run
            (program
               {|
spec answer(n,x)
[[ (n == #n) * types(#n : Int) * (x == #x) * types(#x : Int) ]] [[ (ret == #n) ]] normal;
[[ (n == #n) * types(#n : Int) * (x == #x) * types(#x : Int) ]] [[ (ret i< #x) ]] normal
proc answer(n,x) { ret := n; return };
|}))
    in
    match (slots, List.map Cases.verdict slots, result) with
    | ( [ good; bad ],
        [ Proved; Unproved failure ],
        Error (AnalysisFailures [ diagnostic ]) ) ->
        let project slot =
          W.project ~requested:(Containers.SS.of_list names) slot
        in
        let w, extra =
          Smt.trace_commands (fun () ->
              Alcotest.(check bool)
                "no witness for a proof" true
                (project good = None);
              let w = project bad in
              Option.iter (fun w -> ignore (W.bindings_to_yojson w)) w;
              w)
        in
        Alcotest.(check int)
          "no solver commands during projection" 0 (List.length extra);
        Alcotest.(check bool)
          "observed native model retrieval" true
          (List.exists
             (function
               | Sexplib.Sexp.List [ Atom "get-model" ] -> true
               | _ -> false)
             commands);
        Alcotest.(check bool)
          "preserved failure" true
          (failure.diagnostic = diagnostic);
        (match w with
        | None -> Alcotest.(check (list string)) "selection off" [] names
        | Some w ->
            Alcotest.(check bool)
              "original procedure case" true
              (w.identity = { kind = Procedure; name = "answer"; index = 1 });
            Alcotest.(check bool)
              "same diagnostic" true
              (w.diagnostic = diagnostic));
        ( ( commands,
            List.map (fun (s : Cases.slot) -> (s.identity, s.inputs)) slots,
            diagnostic ),
          Option.map (fun (w : W.t) -> w.bindings) w )
    | _ -> Alcotest.fail "expected one proved and one failed case"
  in
  let off, none = verify [] in
  let subset, one = verify [ "#n" ] in
  let all, partial = verify [ "#n"; "#x"; "#missing" ] in
  Alcotest.(check bool)
    "same solver traffic, scope and failure" true
    (off = subset && subset = all);
  match (none, one, partial) with
  | ( None,
      Some [ ("#n", Some (Int n)) ],
      Some [ ("#missing", None); ("#n", Some (Int m)); ("#x", Some (Int x)) ] )
    when Z.equal n m && Z.geq n x -> ()
  | _ -> Alcotest.fail "expected only selected values of the counterexample"

let model ?(typed = true) bindings =
  let gamma = Hashtbl.create 16 in
  let facts =
    List.map
      (fun (name, value) ->
        if typed then Hashtbl.add gamma name (Literal.type_of value);
        Expr.BinOp (LVar name, ValueEqual, Lit value))
      bindings
  in
  let result = Smt.exec_sat (Expr.Set.of_list facts) gamma in
  Hashtbl.clear gamma;
  Option.get result

(* Supply two generated checks of the second original lemma case. The first
   has the same target name, so a lookup by name alone would be ambiguous. *)
let failures jobs names =
  with_total ~lemmas:[ "claim" ] [] @@ fun () ->
  let prog =
    program
      {|
lemma claim() [[ emp ]] [[ emp ]] [* *]
proc unused() { ret := 0i; return };
|}
  in
  let lemma = Prog.get_lemma_exn prog "claim" in
  Hashtbl.replace prog.lemmas "claim"
    { lemma with lemma_specs = lemma.lemma_specs @ lemma.lemma_specs };
  let cases = Cases.create prog in
  let t = Some cases in
  Cases.prepare t Lemma "claim" 0 1;
  Cases.prepare t Lemma "claim" 1 (List.length jobs);
  let fail index (part, msg, model) =
    let check = Cases.find t Lemma "claim" (index, part) in
    let diagnostic = Gillian_result.Error.make_analysis_failure msg in
    ignore
      (Cases.run check (fun () ->
           Cases.record check (Failed { diagnostic; model });
           Error (AnalysisFailures [ diagnostic ])))
  in
  fail 0 (0, "another case", Some (model [ ("#other", Bool true) ]));
  List.iter (fail 1) jobs;
  Smt.clear_query_caches ();
  let slot = List.nth (Cases.slots cases) 1 in
  let witness =
    Option.get (W.project ~requested:(Containers.SS.of_list names) slot)
  in
  (match Cases.verdict slot with
  | Unproved failure
    when failure.diagnostic = witness.diagnostic
         && witness.identity = { kind = Lemma; name = "claim"; index = 1 } -> ()
  | _ -> Alcotest.fail "lost original lemma identity or failure");
  witness

let siblings reverse () =
  let left = (0, "left", Some (model [ ("#left", Bool false) ])) in
  let right = (1, "right", Some (model [ ("#right", Int Z.zero) ])) in
  let jobs = if reverse then [ right; left ] else [ left; right ] in
  let w = failures jobs [ "#other"; "#left"; "#right" ] in
  match (w.diagnostic.msg, w.bindings) with
  | "right", [ ("#left", None); ("#other", None); ("#right", Some (Int n)) ]
    when Z.equal n Z.zero -> ()
  | _ -> Alcotest.fail "a sibling supplied or displaced the reported witness"

let missing () =
  let w = failures [ (0, "no model", None) ] [ "#other"; "#missing" ] in
  Alcotest.(check bool)
    "missing model leaves every request unavailable" true
    (w.bindings = [ ("#missing", None); ("#other", None) ])

(* An independent reader of the public scalar representation. *)
let decode (json : Yojson.Safe.t) : Literal.t option =
  let units = List.map Yojson.Safe.Util.to_int in
  match json with
  | `Assoc [ ("type", `String "unavailable") ] -> None
  | `Assoc [ ("type", `String "integer"); ("value", `String n) ] ->
      Some (Int (Z.of_string n))
  | `Assoc [ ("type", `String "number"); ("value", `String n) ]
    when String.length n = 16 ->
      Some (Num (Int64.float_of_bits (Int64.of_string ("0x" ^ n))))
  | `Assoc [ ("type", `String "boolean"); ("value", `Bool b) ] -> Some (Bool b)
  | `Assoc [ ("type", `String "bytes"); ("value", `List xs) ] ->
      Some (String (String.of_seq (List.to_seq (List.map Char.chr (units xs)))))
  | `Assoc [ ("type", `String "utf16"); ("value", `List xs) ] ->
      Some (Utf16String (Utf16.of_canonical (Utf16.of_code_units (units xs))))
  | _ -> Alcotest.failf "unexpected encoding %a" Yojson.Safe.pp json

let round_trip typed () =
  let utf16 xs =
    Literal.Utf16String (Utf16.of_canonical (Utf16.of_code_units xs))
  in
  let bindings : (string * Literal.t) list =
    [
      ("#big", Int (Z.shift_left Z.one 140));
      ("#negative", Int (Z.neg (Z.succ (Z.shift_left Z.one 119))));
      ("#pzero", Num 0.);
      ("#nzero", Num (-0.));
      ("#finite", Num (-0.1));
      ("#subnormal", Num (Int64.float_of_bits 1L));
      ("#inf", Num infinity);
      ("#ninf", Num neg_infinity);
      ("#nan", Num nan);
      ("#bool", Bool true);
      ("#false", Bool false);
      ("#empty", String "");
      ("#bytes", String "\x00\xff\x80a");
      ("#units", utf16 [ 0xd800; 0; 0xd83d; 0xde00; 0xdc00; 0xffff ]);
      ("#blank", utf16 []);
    ]
  in
  let m =
    model ~typed
      (("#location", Loc "$loc_1") :: ("#private", Int Z.one) :: bindings)
  in
  let w =
    failures
      [ (0, "failed", Some m) ]
      ("#location" :: "#absent" :: "$$private" :: List.map fst bindings)
  in
  let json =
    W.bindings_to_yojson w |> Yojson.Safe.to_string |> Yojson.Safe.from_string
    |> Yojson.Safe.Util.to_assoc
  in
  Alcotest.(check int)
    "only requested bindings"
    (List.length bindings + 3)
    (List.length json);
  let get name = decode (List.assoc name json) in
  List.iter
    (fun name -> Alcotest.(check bool) name true (get name = None))
    [ "#location"; "#absent"; "$$private" ];
  List.iter
    (fun (name, value) ->
      match get name with
      | Some actual when Literal.same_value actual value -> ()
      | _ ->
          Alcotest.failf "lost %s: %a" name Yojson.Safe.pp
            (List.assoc name json))
    bindings

let no_substitution () =
  let m = model [ ("#left", Bool true) ] in
  let other = model [ ("#right", Bool true) ] in
  let w =
    failures [ (0, "left", Some m); (1, "right", Some other) ] [ "#left" ]
  in
  Alcotest.(check bool)
    "selection cannot pick a different failure" true
    (w.diagnostic.msg = "right" && w.bindings = [ ("#left", None) ])

let tests =
  List.map
    (fun (name, f) -> Alcotest.test_case name `Quick f)
    [
      ("selection leaves verification unchanged", selection);
      ("no model", missing);
      ("no substitution from a more useful model", no_substitution);
      ("complementary siblings", siblings false);
      ("reordered siblings", siblings true);
      ("native scalar round trip", round_trip true);
      ("wrapped scalar round trip", round_trip false);
    ]
