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
  $ diagnostic matching checkSquare 'in checkSquare during matching'
  $ diagnostic matching checkSquare 'in anotherProcedure during matching' 2>/dev/null
  [1]
  $ diagnostic matching checkSquare 'in checkSquare at matching.gil:4' 2>/dev/null
  [1]
  $ diagnostic production checkChoice 'in checkChoice during Produce: final check'
  $ diagnostic production checkChoice 'in checkChoiceExtra during production' 2>/dev/null
  [1]
  $ diagnostic production checkChoice 'in checkChoice at production.gil:8' 2>/dev/null
  [1]

Run the matching contract separately until its handler propagates
uncertainty, then add the command to the tests above.

Run sh check.sh matching exhaust
