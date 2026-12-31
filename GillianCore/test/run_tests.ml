let test_suites : unit Alcotest.test list =
  [
    ("Reduction.ListPrefix", List_prefix.tests);
    ("Reduction.AlignedLists", Aligned_lists.tests);
    ("Gil_syntax.Reducers", Gil_syntax_tests.Visitors.tests);
    ("Reduction.Bounded", Bounded.tests);
    ("Reduction.GuardedCasts", Bounded.guarded_casts);
    ("Reduction.Integrality", Bounded.integrality);
    ("SMT.RealCasts", Bounded.real_casts);
    ("Gil_syntax.Literals", Gil_syntax_tests.Literals.tests);
    ("Reduction.NumToInt", Num_to_int.tests);
    ("Reduction.CastEquality", Cast_equality.tests);
  ]

let () = Alcotest.run "Gillian" test_suites
