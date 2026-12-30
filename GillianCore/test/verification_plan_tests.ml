open Gil_syntax
open Utils.Containers
open Engine.Verification_plan
module Parser = Gil_parsing.Make (Annot.Basic)

let program text =
  let unwrap = function
    | Ok value -> value
    | Error error -> Alcotest.failf "%a" Utils.Gillian_result.Error.pp error
  in
  let parsed = unwrap (Parser.parse_eprog_from_string text) in
  unwrap (Parser.eprog_to_prog ~other_imports:[] parsed.labeled_prog)

let plan ?(mode = Total) ?(exclude = []) names prog =
  create ~mode ~entry_points:(SS.singleton "main") ~requested:(SS.of_list names)
    ~excluded:(SS.of_list exclude) prog

let get plan name = StringMap.find name plan.procedures
let expect label expected actual = Alcotest.(check bool) label true (expected = actual)

let names label expected actual =
  Alcotest.(check (list string)) label (SS.elements (SS.of_list expected))
    (SS.elements actual)

let predicates = "pred P(): types(y : Int);\npred Q(): P();\n"
let caller = {|
spec caller() [[ emp ]] [[ emp ]] normal
proc caller() { ret := 1i; return };
|}

let helper ?(header = "spec") ?(body = "ret := 0i") cases =
  header ^ " helper() " ^ String.concat "; " cases ^
  "\nproc helper() { " ^ body ^ "; return };\n"

let invalid = "[[ Q() ]] [[ emp ]] normal"
let valid = "[[ emp ]] [[ emp ]] normal"
let shared = "[[ emp ]] [[ Q() ]] normal"
let both = [ "helper"; "caller" ]

let mixed_cases () =
  List.iter (fun (cases, bad, good) ->
      let prog = program (predicates ^ helper cases ^ caller) in
      let all = plan both prog and one = plan [ "caller" ] prog in
      let h = get all "helper" and other = get one "helper" in
      expect "one invalid case bars the entire summary" (Ineligible Invalid_inputs) h.summary;
      expect "independent caller" Candidate (get one "caller").summary;
      expect "checked sibling" [Source.Attached, good] (obligations h);
      expect "caller-only planning retains source identities"
        { h with selection = Unselected } other;
      expect "unselected sibling" [] (obligations other);
      match other.contracts with
      | [ { origin = Attached; cases; _ } ] ->
          Alcotest.(check (list int)) "original indices" [0; 1]
            (List.map (fun c -> c.input.index) cases);
          let rejected = List.nth cases bad in
          expect "rejection remains located" true (Option.is_some rejected.input.location);
          Alcotest.(check (option string)) "predicate reason"
            (Some "predicate P: undeclared input y") rejected.input.error;
          expect "rejection does not change trust" Checked rejected.trust;
          expect "valid case" None (List.nth cases good).input.error
      | _ -> Alcotest.fail "lost the attached contract")
    [ [invalid; valid], 0, 1; [valid; invalid], 1, 0 ]

let modes () =
  let prog = program (helper [valid] ^ caller) in
  let summary mode selected = (get (plan ~mode selected prog) "helper").summary in
  expect "selected" Candidate (summary Total both);
  expect "no total proof" (Ineligible Not_selected) (summary Total ["caller"]);
  expect "partial summary" Candidate (summary Partial ["caller"]);
  expect "closed entry" (Ineligible Closed_entry_mode) (summary Closed_entry both);
  let excluded = get (plan ~exclude:["helper"] both prog) "helper" in
  expect "explicit exclusion" Excluded excluded.selection;
  expect "excluded cases" [] (obligations excluded);
  let trusted = program (helper ["trusted " ^ valid; valid]) in
  let h = get (plan both trusted) "helper" in
  expect "trusted case cannot supply total proof" (Ineligible Unchecked_cases) h.summary;
  expect "check the other case" [Source.Attached, 1] (obligations h);
  expect "partial trusted contract" Candidate (get (plan ~mode:Partial both trusted) "helper").summary;
  let incomplete = program (helper ~header:"incomplete spec" [valid]) in
  expect "incomplete total" (Ineligible Incomplete) (get (plan both incomplete) "helper").summary;
  expect "incomplete partial" Candidate (get (plan ~mode:Partial both incomplete) "helper").summary

let declarations () =
  let prog = program {|
axiomatic spec known() [[ emp ]] [[ emp ]] normal
axiomatic spec bad() [[ (x == 0i) ]] [[ emp ]] normal
proc bare() { ret := 0i; return };
|} in
  let selected = ["known"; "bad"; "bare"; "absent"] in
  let p = plan selected prog in
  expect "unknown" None (StringMap.find_opt "absent" p.procedures);
  expect "body only" (true, Ineligible No_contract)
    ((get p "bare").has_body, (get p "bare").summary);
  expect "valid axiom without body" (false, Ineligible No_body)
    ((get p "known").has_body, (get p "known").summary);
  expect "invalid declaration survives" (false, Ineligible Invalid_inputs)
    ((get p "bad").has_body, (get p "bad").summary);
  let partial = plan ~mode:Partial selected prog in
  expect "partial axiom" Candidate (get partial "known").summary;
  expect "invalid partial axiom" (Ineligible Invalid_inputs) (get partial "bad").summary;
  expect "bodyless declarations do not run" [] (obligations (get partial "known"))

let empty_body () =
  let prog = program ("axiomatic spec helper() " ^ valid ^ "\n" ^ helper [valid]) in
  let original = get (plan both prog) "helper" in
  expect "nonempty control" (true, Candidate, [Source.Attached, 0])
    (original.has_body, original.summary, obligations original);
  let proc = Prog.get_proc_exn prog "helper" in
  Hashtbl.replace prog.procs "helper" { proc with proc_body = [||] };
  let h = get (plan both prog) "helper" in
  Alcotest.(check bool) "no executable commands" false h.has_body;
  expect "still selected with the same source case and shadowed axiom"
    { original with has_body = false; summary = Ineligible No_body } h;
  List.iter (fun mode ->
      let h = get (plan ~mode both prog) "helper" in
      expect "no body obligation" [] (obligations h))
    [Total; Partial; Closed_entry];
  match Source.inspect ~total:true prog with
  | [fact] -> Alcotest.(check bool) "source agrees on body presence" false fact.has_body
  | _ -> Alcotest.fail "expected only the attached contract"

let axiom_precedence () =
  let attached = helper [valid] in
  let source n =
    program (predicates ^ "axiomatic spec helper() " ^
      String.concat "; " (invalid :: List.init n (fun _ -> shared)) ^ "\n" ^ attached)
  in
  let short = plan both (source 0) and long = plan both (source 3) in
  let h = get long "helper" in
  expect "shadowed" true h.shadowed_axiom;
  expect "effective contract only" [Source.Attached, 0] (obligations h);
  expect "no fallback slots" (get short "helper") h;
  expect "attached eligible" Candidate h.summary;
  names "no shadowed POST roots" [] long.predicates.live_roots;
  names "no shadowed PRE roots" [] long.predicates.rejected_pre_roots;
  let partial = plan ~mode:Partial both (source 3) in
  let h = get partial "helper" in
  expect "both partial sources" [Source.Attached; Axiomatic]
    (List.map (fun c -> c.origin) h.contracts);
  expect "no rescue through a second contract" (Ineligible Invalid_inputs) h.summary;
  names "effective partial PRE" ["Q"] partial.predicates.rejected_pre_roots;
  names "effective partial POST" ["Q"] partial.predicates.live_roots

let live_roots () =
  let source = predicates ^ helper [invalid; valid] ^ caller in
  let check extra roots live =
    let p = (plan ["caller"] (program (source ^ extra))).predicates in
    names "rejected PRE" ["Q"] p.rejected_pre_roots;
    names "rejected graph" ["Q"; "P"] p.rejected;
    names "direct live references" roots p.live_roots;
    names "retained dependencies" live p.live
  in
  check "" [] [];
  check "pred Other(): types(z : Int);" [] ["Other"];
  check "pred Other(): Q();" [] ["Other"; "Q"; "P"];
  List.iter (fun extra -> check extra ["Q"] ["Q"; "P"])
    [ "lemma Live() [[ Q() ]] [[ emp ]] [* *]";
      "macro live(): unfold Q()";
      "bispec other(): [[ Q() ]]";
      "spec other() [[ emp ]] [[ Q() ]] normal\nproc other() { ret := 1i; return };" ];
  let body = helper ~body:"unfold P(); ret := 0i" [invalid] in
  let p = plan ["caller"] (program (predicates ^ body ^ caller)) in
  names "unselected body keeps just the transitive dependency" ["P"] p.predicates.live

let before_elaboration () =
  let definitions = "pred P(x): emp;\npred Q(): types(y : Int) * P();\n" in
  List.iter (fun header ->
      let source = definitions ^ helper ~header [invalid] ^ caller in
      let inspect extra = (plan ["caller"] (program (source ^ extra))).predicates in
      let dead = inspect "" in
      names "follow even the wrong-arity edge" ["Q"; "P"] dead.rejected;
      names "no other uses" [] dead.live;
      let shared = inspect "macro live(): unfold Q()" in
      names "macro keeps the malformed definition live" ["Q"; "P"] shared.live)
    ["spec"; "axiomatic spec"]

let sibling_dependency () =
  List.iter (fun (header, prefix, origin, trust) ->
      List.iter (fun cases ->
          let prog = program (predicates ^ helper ~header cases ^ caller) in
          List.iter (fun selected ->
              let p = plan selected prog in
              let h = get p "helper" in
              expect "has body" true h.has_body;
              expect "rejected" (Ineligible Invalid_inputs) h.summary;
              names "valid sibling POST" ["Q"] p.predicates.live_roots;
              names "shared dependency" ["Q"; "P"] p.predicates.live;
              match h.contracts with
              | [ c ] ->
                  expect "origin" origin c.origin;
                  let bad = List.find (fun c -> Option.is_some c.input.error) c.cases in
                  expect "invalid case keeps trust" trust bad.trust
              | _ -> Alcotest.fail "expected one contract")
            [both; ["caller"]])
        [[prefix ^ invalid; shared]; [shared; prefix ^ invalid]])
    [ "spec", "trusted ", Source.Attached, Trusted;
      "axiomatic spec", "", Source.Axiomatic, Skipped ]

let input_modes () =
  let prog = program {|
spec helper(x) raw_args("x", "extra") [[ (extra == 1i) ]] [[ emp ]] normal
proc helper(x) { ret := x; return };
|} in
  let h = get (plan both prog) "helper" in
  expect "legal helper" Candidate h.summary;
  expect "ordered slots" ["x"; "extra"] (List.hd h.contracts).inputs;
  let entry = create ~mode:Total ~entry_points:(SS.of_list ["main"; "helper"])
      ~requested:(SS.of_list both) prog in
  List.iter (fun p ->
      expect "raw slots require a non-entry total helper"
        (Ineligible Raw_args_unavailable) (get p "helper").summary)
    [entry; plan ~mode:Partial both prog];
  let prog = program (helper [valid]) in
  let proc = Prog.get_proc_exn prog "helper" in
  let spec = Option.get proc.proc_spec in
  let replace spec =
    Hashtbl.replace prog.procs "helper" { proc with proc_spec = Some spec };
    get (plan both prog) "helper"
  in
  let imported = replace { spec with spec_to_verify = false } in
  expect "skipped import" (Ineligible Unchecked_cases) imported.summary;
  expect "no check for skipped import" [] (obligations imported);
  let empty = replace { spec with spec_sspecs = [] } in
  expect "empty header retains identity" (Ineligible Empty_contract) empty.summary

let command_roots () =
  let prog = program {|
spec helper() [[ L() -* R() ]] [[ emp ]] normal
proc helper() {
  package (From() -* Into());
  fold A(); unfold B(); unfold_all C;
  consume (D()); sep_assert (E()); ret := 0i; return
};
|} in
  let p = plan [] prog in
  names "wand, package, fold, unfold and embedded assertions"
    ["L"; "R"; "From"; "Into"; "A"; "B"; "C"; "D"; "E"] p.predicates.live_roots

let stable_plan () =
  Total_case_tests.with_total both @@ fun () ->
  let prog = program (predicates ^ helper [invalid; shared] ^ caller ^ {|
pred Other(): A();
pred A(): B();
pred B(): A();
macro live(): unfold B()
axiomatic spec known() [[ emp ]] [[ emp ]] normal
|}) in
  let baseline = plan both prog in
  names "cycle and shared graph" ["P"; "Q"; "Other"; "A"; "B"] baseline.predicates.live;
  let rebuild table =
    let copy = Hashtbl.create ~random:true 1 in
    let entries = Hashtbl.fold (fun k v acc -> (k, v) :: acc) table [] in
    List.iter (fun (k,v) -> Hashtbl.add copy k v) entries;
    copy
  in
  let reordered =
    { prog with procs = rebuild prog.procs; preds = rebuild prog.preds;
                only_specs = rebuild prog.only_specs; macros = rebuild prog.macros }
  in
  let compare_plan prog =
    let p = plan both prog in
    expect "same procedures" (StringMap.bindings baseline.procedures)
      (StringMap.bindings p.procedures);
    let a = baseline.predicates and b = p.predicates in
    List.iter (fun (x, y) -> expect "same dependency set" true (SS.equal x y))
      [a.live_roots, b.live_roots; a.rejected_pre_roots, b.rejected_pre_roots;
       a.live, b.live; a.rejected, b.rejected]
  in
  compare_plan reordered;
  let module Cases = Engine.Total_cases in
  let inventory = Cases.observe (Cases.create reordered)
      (fun _ -> Alcotest.fail "planning emitted a verdict") in
  Cases.reject_input (Some inventory) "caller" 0 None "report-only control";
  compare_plan reordered;
  expect "planner did not populate rejected helper slots" false
    (Cases.rejected_inputs (Some inventory) "helper")

let tests = List.map (fun (name, f) -> Alcotest.test_case name `Quick f)
  [ "mixed cases", mixed_cases;
    "selection, trust and mode", modes;
    "declaration identity", declarations;
    "empty indexed body", empty_body;
    "axiom precedence", axiom_precedence;
    "live predicate roots", live_roots;
    "dependencies before predicate elaboration", before_elaboration;
    "trusted sibling dependencies", sibling_dependency;
    "raw inputs, imports and empty contracts", input_modes;
    "logic command roots", command_roots;
    "order and observer independence", stable_plan ]
