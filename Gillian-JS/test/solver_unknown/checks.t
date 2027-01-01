Each formula must reach Z3. A single unknown must retry the same formula
and preserve the decisive verdict, including both outcomes of checkChoice.

  $ sh check.sh production control
  $ SMT_TIMEOUT=1000 sh check.sh production retry
  $ sh check.sh production exhaust
  $ sh check.sh production no-reason
  $ sh check.sh production protocol
  $ sh check.sh infeasible control
  $ sh check.sh infeasible retry
  $ sh check.sh infeasible exhaust
  $ sh check.sh matching control
  $ SMT_TIMEOUT=1000 sh check.sh matching retry
  $ sh check.sh matching exhaust
  $ sh check.sh matching no-reason
  $ sh check.sh matching protocol
  $ sh check.sh refuted control
  $ sh check.sh refuted retry
  $ sh check.sh refuted exhaust

Only a decisive refutation during a predicate fold permits backtracking
to the successful alternative.

  $ sh check.sh alternative control
  $ sh check.sh alternative retry
  $ sh check.sh alternative exhaust
  $ sh check.sh alternative protocol

Stored predicates require input equality. Exhaustion must neither report
a mismatch nor allow the next alternative to succeed.

  $ sh check.sh candidate control
  $ sh check.sh candidate retry
  $ sh check.sh candidate exhaust
  $ sh check.sh candidate protocol
  $ sh check.sh candidate_choice control
  $ sh check.sh candidate_choice retry
  $ sh check.sh candidate_choice exhaust
  $ sh check.sh candidate_choice protocol

A decisive mismatch on an earlier input makes the remaining query unnecessary.

  $ sh check.sh mismatch control

An optional output hint can exhaust its retries. Keep the matching input
and check the output independently. A solver fault must still escape.

  $ sh check.sh hint control
  $ sh check.sh hint hint-only
  $ sh check.sh hint exhaust
  $ sh check.sh hint protocol

The right-hand outputs of a magic wand also guide candidate selection.
Exhausting the hint must still allow a required proof or refutation.
Left-hand arguments are required, and the choice of wand can bind a
variable for a later assertion.

  $ sh check.sh wand control
  $ sh check.sh wand retry
  $ sh check.sh wand hint-only
  $ sh check.sh wand exhaust
  $ sh check.sh wand protocol
  $ sh check.sh wand_refuted control
  $ sh check.sh wand_refuted hint-only
  $ sh check.sh wand_refuted exhaust
  $ sh check.sh wand_input control
  $ sh check.sh wand_input exhaust
  $ sh check.sh wand_binding control
  $ sh check.sh wand_binding exhaust
  $ sh check.sh wand_frame control
  $ sh check.sh wand_frame hint-only
  $ sh check.sh wand_frame exhaust

When two stored predicates match the inputs, an undecided output can
change which candidate wins. Never lose that candidate to a tie or a
later alternative. If it already wins the tie, check its outputs as usual.

  $ sh check.sh rank control
  $ sh check.sh rank retry
  $ sh check.sh rank exhaust
  $ sh check.sh rank_choice exhaust
  $ sh check.sh rank_first hint-only
  $ sh check.sh rank_first exhaust

Only a candidate that could satisfy every known output matters.
A later decision can settle an earlier hint for the same equality.

  $ sh check.sh rank_partial control
  $ sh check.sh rank_partial exhaust
  $ sh check.sh rank_partial_choice control
  $ sh check.sh rank_partial_choice exhaust
  $ sh check.sh rank_duplicate control
  $ sh check.sh rank_duplicate hint-only
  $ sh check.sh rank_refuted control
  $ sh check.sh rank_refuted hint-only

The first matching row binds an output for a subsequent obligation.
A later match cannot silently replace it, regardless of which binding
would satisfy that obligation. A proof of the same equality settles both.

  $ sh check.sh rank_binding control
  $ sh check.sh rank_binding retry
  $ sh check.sh rank_binding exhaust
  $ sh check.sh rank_binding_other control
  $ sh check.sh rank_binding_other exhaust
  $ sh check.sh rank_binding_repeat control
  $ sh check.sh rank_binding_repeat hint-only

When both hints exhaust on the same equality, neither result can put
the second row first. Check the first row's output independently.

  $ sh check.sh rank_binding_repeat retry
  $ sh check.sh rank_binding_repeat two-hints
  $ sh check.sh rank_binding_repeat exhaust
  $ sh check.sh wand_binding_repeat control
  $ sh check.sh wand_binding_repeat retry
  $ sh check.sh wand_binding_repeat hint-only
  $ sh check.sh wand_binding_repeat two-hints
  $ sh check.sh wand_binding_repeat exhaust
  $ sh check.sh rank_binding_refuted control
  $ sh check.sh rank_binding_refuted two-hints

A third, independent row can still win if the shared comparison fails.

  $ sh check.sh rank_binding_third control
  $ sh check.sh rank_binding_third exhaust

The second row wins syntactically, but proving y = 0 makes the first
row the earliest possible match. Both still need the same x = 0.

  $ sh check.sh rank_binding_syntax control
  $ sh check.sh rank_binding_syntax retry
  $ sh check.sh rank_binding_syntax two-hints
  $ sh check.sh rank_binding_syntax exhaust
  $ sh check.sh wand_binding_syntax control
  $ sh check.sh wand_binding_syntax two-hints
  $ sh check.sh wand_binding_syntax exhaust

Explicit unfold checks outputs after consuming the predicate. Fresh
bindings and facts from the definition can make a partial match succeed.
An unresolved ranking must never change which assertion succeeds.

  $ sh check.sh unfold_binding control
  $ sh check.sh unfold_binding retry
  $ sh check.sh unfold_binding exhaust
  $ sh check.sh unfold_binding_other control
  $ sh check.sh unfold_binding_other retry
  $ sh check.sh unfold_binding_other exhaust
  $ sh check.sh unfold_learned control
  $ sh check.sh unfold_learned retry
  $ sh check.sh unfold_learned exhaust
  $ sh check.sh unfold_input control
  $ sh check.sh unfold_input retry
  $ sh check.sh unfold_input exhaust
  $ sh check.sh unfold_input protocol

When both partial scores depend on the same hint, keep the first
binding. The separate output check must still carry matching context.

  $ sh check.sh unfold_binding_repeat control
  $ sh check.sh unfold_binding_repeat hint-only
  $ sh check.sh unfold_binding_repeat two-hints
  $ sh check.sh unfold_output control
  $ sh check.sh unfold_output retry
  $ sh check.sh unfold_output exhaust
  $ sh check.sh unfold_output protocol

The syntactic winner gains twice as much as its challenger from a
shared equality. Neither answer lets the challenger take the lead.

  $ sh check.sh unfold_repeated_score control
  $ sh check.sh unfold_repeated_score exhaust

Checking outputs after splitting a wand also counts as matching.

  $ sh check.sh package_split control
  $ sh check.sh package_split retry
  $ sh check.sh package_split exhaust
  $ sh check.sh package_split protocol

A reverse comparison can refute the earlier hint. Preserve the genuine
mismatch and let an alternative proceed.

  $ sh check.sh rank_reverse control
  $ sh check.sh rank_reverse hint-only
  $ sh check.sh rank_reverse_choice control
  $ sh check.sh rank_reverse_choice hint-only
  $ sh check.sh rank_reverse_first hint-only

Invalid S-expression syntax must stop verification for both check-sat
replies and acknowledgements within a command batch.

  $ sh check.sh matching syntax
  $ sh check.sh alternative syntax
  $ sh check.sh candidate_choice syntax
  $ sh check.sh matching batch-syntax
  $ sh check.sh candidate_choice batch-syntax

A failure during solver replacement must preserve the initial fault,
including when another alternative would otherwise verify.

  $ sh check.sh candidate restart-syntax
  $ sh check.sh candidate_choice restart-syntax
  $ sh check.sh candidate restart-batch-syntax
  $ sh check.sh candidate_choice restart-batch-syntax

Direct required checks stop verification on exhaustion. An optional
countermodel can never overturn the failure that prompted it.

  $ sh check.sh satisfiability control
  $ sh check.sh satisfiability retry
  $ sh check.sh satisfiability exhaust
  $ sh check.sh entailment control
  $ sh check.sh entailment retry
  $ sh check.sh entailment exhaust
  $ sh check.sh entailment no-reason
  $ sh check.sh entailment protocol
  $ sh check.sh countermodel control
  $ sh check.sh countermodel retry
  $ sh check.sh countermodel exhaust

Test the transcript checker in isolation. Progress output and filenames
must not supply fields missing from the inconclusive diagnostic.

  $ mkdir stub
  $ cat > stub/gillian-js <<'EOF'
  > #!/bin/sh
  > printf 'unknown\nunknown\nunknown\n' > attempts
  > printf 'Verifying one spec of procedure %s... ' "$progress"
  > printf 'Verification inconclusive %s (injected unknown)\n' "$message"
  > exit 124
  > EOF
  $ chmod +x stub/gillian-js
  $ diagnostic() { PATH="$PWD/stub:$PATH" progress="$2" message="$3" sh check.sh "$1" exhaust; }
  $ diagnostic matching checkSquare 'in checkSquare during matching (entailment)'
  $ diagnostic matching checkSquare 'in anotherProcedure during matching (entailment)' 2>/dev/null
  [1]
  $ diagnostic matching checkSquare 'in checkSquare at matching.gil:4 (entailment)' 2>/dev/null
  [1]
  $ diagnostic matching checkSquare 'in checkSquare during matching (satisfiability)' 2>/dev/null
  [1]
  $ diagnostic production checkChoice 'in checkChoice during Produce: final check'
  $ diagnostic production checkChoice 'in checkChoiceExtra during production' 2>/dev/null
  [1]
  $ diagnostic production checkChoice 'in checkChoice at production.gil:8' 2>/dev/null
  [1]
