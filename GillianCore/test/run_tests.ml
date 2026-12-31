let test_suites : unit Alcotest.test list =
  [
    ("Reduction.ListPrefix", List_prefix.tests);
    ("Reduction.ListPrefixSearch", List_prefix.search);
    ("Monadic.ListPrefix", List_prefix.branches);
    ("Gil_syntax.Reducers", Gil_syntax_tests.Visitors.tests);
    ("Gil_syntax.Literals", Gil_syntax_tests.Literals.tests);
    ("PMap", Pmap_tests.tests);
    ("Reduction.NumToInt", Num_to_int.tests);
    ("SMT", Smt_tests.tests);
  ]

let () = Alcotest.run "Gillian" test_suites
