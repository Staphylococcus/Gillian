#!/bin/sh
set -eu
kind=procedure
case "$1" in
  satisfiability)
    target='(assert (< (/ 1701 1) $$x))'
    proc=assumeBound
    check=satisfiability
    decisive=0
    verdict='s Success' ;;
  entailment)
    target='(assert (< (* $$x $$x) (/ 0 1)))'
    kind=lemma
    proc=squareLemma
    check=entailment
    decisive=0
    verdict='s Success' ;;
  countermodel)
    target='' ;;
  production)
    target='(assert (< (/ 1701 1) $$x))'
    proc=checkChoice
    check='produc(e|tion)|admissibility'
    decisive=1
    verdict='(s f|f s) Failure' ;;
  infeasible)
    target='(assert (< (* $$x $$x) (/ 0 1)))'
    proc=checkInfeasible
    check=production
    decisive=0
    verdict='s Success' ;;
  matching)
    target='(assert (< (* $$x $$x) (/ 0 1)))'
    proc=checkSquare
    check='match(ing)?|entailment'
    decisive=0
    verdict='s Success' ;;
  *) exit 2 ;;
esac
reason='injected unknown'
case "$2" in
  control) expected=forwarded ;;
  retry) expected='unknown forwarded' ;;
  exhaust) expected='unknown unknown unknown' ;;
  no-reason) expected='unknown unknown unknown'; reason='solver returned unknown after retries' ;;
  protocol) expected=malformed ;;
  *) exit 2 ;;
esac

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
src=$(dirname "$0")
cp "$src/$1.gil" "$dir/input.gil"
cp "$src/solver.sh" "$dir/"
ln -s "$(command -v z3)" "$dir/z3"
cd "$dir"
printf '%s\n' "$target" > target
echo "$2" > mode
: > attempts
rc=0
# Use Gillian's default retry schedule even under a short caller timeout.
unset SMT_TIMEOUT
Z3_EXEC="$PWD/solver.sh" gillian-js verify -a input.gil -l disabled > output 2>&1 || rc=$?

fail() {
  cat output >&2
  echo "$1 (exit $rc, attempts: $actual)" >&2
  exit 1
}
actual=$(paste -sd ' ' attempts)
# Both failures request the same model. Only a decisive answer is reusable.
case "$1/$2" in
  countermodel/exhaust|countermodel/no-reason) expected="$expected $expected" ;;
esac
[ "$actual" = "$expected" ] || fail "Expected $expected for $target"
if [ "$2" = protocol ]; then
  [ "$rc" = 125 ] && grep -Fq 'SMT failure' output ||
    fail "Expected a solver protocol error"
elif [ "$1" = countermodel ]; then
  [ "$rc" = 1 ] && [ "$(grep -c 'Pure assertion failed: false' output)" = 2 ] ||
    fail "Expected both assertion failures regardless of model availability"
elif [ "$2" = exhaust ] || [ "$2" = no-reason ]; then
  if grep -Eq 'All specs succeeded|There were failures|Original Backtrace' output; then
    fail "Unexpected verification summary or backtrace"
  fi
  # Progress may precede the diagnostic on the same line. Require all
  # fields in the diagnostic itself, with complete procedure and check names.
  [ "$rc" = 124 ] && awk -v proc="$proc" -v check="$check" -v reason="$reason" '
    function token(pattern) {
      return "(^|[^[:alnum:]_.])(" pattern ")([^[:alnum:]_.]|$)"
    }
    sub(/^.*Verification inconclusive/, "") &&
      $0 ~ token(proc) && tolower($0) ~ token(check) &&
      index($0, reason) { found = 1 }
    END { exit !found }
  ' output ||
    fail "Expected Verification inconclusive for $proc during $1"
else
  [ "$rc" = "$decisive" ] && grep -Eq "$kind $proc[.][.][.] $verdict$" output ||
    fail "Expected $verdict for $proc"
fi
