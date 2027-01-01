#!/bin/sh
set -eu
case "$1" in
  production)
    proc=checkChoice
    target='(assert (< (/ 1701 1) $$x))'
    check='production final admissibility (satisfiability)'
    decisive=1 ;;
  matching)
    proc=checkSquare
    target='(assert (< (* $$x $$x) (/ 0 1)))'
    check='matching (entailment)'
    decisive=0 ;;
  *) exit 2 ;;
esac
src=$PWD
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
cp "$src/solver.sh" .
ln -s "$(command -v z3)" ./z3
export Z3_EXEC=$PWD/solver.sh
unset SMT_TIMEOUT
echo "$target" >target

fail() {
  cat output >&2
  echo "$1 (exit $rc, queries: $(paste -sd ' ' attempts))" >&2
  exit 1
}

verify() {
  echo "$1" >mode
  expected=$2
  shift 2
  : >attempts
  rc=0
  "$src/interruption.exe" "$@" >output 2>&1 || rc=$?
  [ "$rc" = "$expected" ] || fail "Expected exit $expected"
}

check_cleanup() {
  awk -v proc="$proc" -v check="$check" '
    index($0, "Verifying one spec of procedure " proc "... s Success") { completed = 1 }
    index($0, "Verification inconclusive in " proc " during " check " (injected unknown)") {
      interrupted = completed
      exit
    }
    END { exit !interrupted }
  ' output || fail "Expected a successful test before the interruption diagnostic"
  [ "$(tr -d '[:space:]' <live/verif_results.json)" = '[]' ] || fail "Leaked results"
  [ "$(tr -d '[:space:]' <live/call_graph.json)" = '{"nodes":[]}' ] || fail "Leaked graph"
}

check_decision() {
  # The same-process trace also contains the interrupted attempt. Count
  # only the two completed tests after it, and require a single summary.
  awk -v proc="$proc" -v status="$decisive" '
    BEGIN { prefix = "Verifying one spec of procedure " proc "... " }
    /Verification inconclusive/ { tests = 0; next }
    index($0, prefix) == 1 {
      verdict = substr($0, length(prefix) + 1)
      if (++tests == 1 && verdict != "s Success") mismatch = 1
    }
    /^(All specs succeeded|There were failures):/ {
      summaries++
      if (tests != 2 || ($0 ~ /^All specs succeeded:/) != (status == 0)) mismatch = 1
    }
    END {
      correct = status == 0 ? verdict == "s Success" : verdict ~ /^(s f|f s) Failure$/
      exit (mismatch || tests != 2 || summaries != 1 || !correct)
    }
  ' output || fail "Wrong target verdict or verification summary"
}

restore_start() {
  if [ -d before ]; then cp -R before .gillian; fi
}

if [ "$2" = incremental ] || [ "${3-}" = prior ]; then
  cp "$src/prior.gil" input.gil
  verify control 0 full
  grep -q prior .gillian/verif_results.json || fail "Missing seed result"
  grep -q proc_prior .gillian/call_graph.json || fail "Missing seed graph"
  cp -R .gillian before
fi
cp -f "$src/interrupted_$1.gil" input.gil

# The direct control must actually reach the selected obligation.
verify control "$decisive" "$2"
check_decision
[ "$(cat attempts)" = forwarded ] || fail "Control skipped the query"
[ "$(grep -Fo "\"$proc\"" .gillian/verif_results.json | wc -l)" -eq 2 ] || fail "Missing control evidence"
grep -q "proc_$proc" .gillian/call_graph.json || fail "Missing control graph"
if [ "$2" = incremental ]; then
  grep -q "$proc" .gillian/diff.txt || fail "Control did not take the incremental path"
fi
mv .gillian direct
restore_start

verify exhaust 124 "$2"
[ "$(paste -sd ' ' attempts)" = 'unknown unknown unknown' ] || fail "Expected exhaustion"
check_cleanup
if grep -Eq 'All specs succeeded|There were failures' output; then fail "Binary summary"; fi
if [ -d before ]; then
  diff -r before .gillian || fail "Changed the previous snapshot"
else
  [ ! -e .gillian ] || fail "Published a partial snapshot"
fi

verify control "$decisive" "$2"
check_decision
[ "$(cat attempts)" = forwarded ] || fail "Fresh process skipped the query"
"$src/interruption.exe" compare direct .gillian || fail "Different evidence after restart"

mv .gillian restarted
mv live first-live
restore_start
verify exhaust "$decisive" "$2" retry
[ "$(paste -sd ' ' attempts)" = 'unknown unknown unknown forwarded' ] ||
  fail "Same process skipped the retry"
check_cleanup
check_decision
"$src/interruption.exe" compare direct .gillian || fail "Different evidence after same-process retry"
