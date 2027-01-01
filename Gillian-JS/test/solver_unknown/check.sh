#!/bin/sh
set -eu
kind=procedure
fixture=$1
observe=''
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
    check='matching [(]entailment[)]'
    decisive=0
    verdict='s Success' ;;
  refuted)
    target='(assert (< (/ 0 1) $$x))'
    proc=checkNonpositive
    check='matching [(]entailment[)]'
    decisive=1
    verdict='f Failure' ;;
  alternative)
    target='(assert (< (/ 0 1) $$x))'
    proc=checkAlternative
    check='matching [(]entailment[)]'
    decisive=0
    verdict='s Success' ;;
  rank|rank_choice|rank_first|rank_partial|rank_partial_choice|rank_duplicate|wand|wand_frame)
    target='(assert (not (= $$x (/ 0 1))))(assert (<= (* $$x $$x) (/ 0 1)))'
    proc=checkRank
    case "$1" in wand|wand_frame) proc=checkWand ;; esac
    check='matching [(]entailment[)]'
    decisive=0
    verdict='s Success'
    if [ "$1" = rank_partial ]; then decisive=1; verdict='f Failure'; fi ;;
  rank_binding|rank_binding_other|rank_binding_repeat|rank_binding_third|rank_binding_syntax|\
  wand_binding|wand_binding_repeat|wand_binding_syntax|unfold_binding|unfold_binding_other|\
  unfold_learned|unfold_binding_repeat|unfold_repeated_score|unfold_output)
    target='(assert (not (= $$x (/ 0 1))))(assert (<= (* $$x $$x) (/ 0 1)))(assert (<= (* $$y $$y) (/ 0 1)))'
    proc=checkBinding
    check='matching [(]entailment[)]'
    decisive=0
    verdict='s Success'
    case "$1" in
      rank_binding_other|unfold_binding_other) decisive=1; verdict='f Failure' ;;
      unfold_binding_repeat|unfold_repeated_score|unfold_output)
        # The independent output check after unfold reverses the equality.
        reverse='(assert (not (= (/ 0 1) $$x)))(assert (<= (* $$x $$x) (/ 0 1)))(assert (<= (* $$y $$y) (/ 0 1)))'
        if [ "$1" = unfold_output ]; then
          fixture=unfold_binding_repeat
          target=$reverse
        else
          observe=$reverse
        fi ;;
    esac ;;
  rank_reverse|rank_reverse_choice|rank_reverse_first)
    target='(assert (not (= $$x (/ 0 1))))'
    observe='(assert (not (= (/ 0 1) $$x)))'
    proc=checkReverse
    check='matching [(]entailment[)]'
    decisive=1
    verdict='f Failure'
    if [ "$1" = rank_reverse_choice ]; then decisive=0; verdict='s Success'; fi ;;
  candidate|candidate_choice|mismatch|hint|rank_refuted|rank_binding_refuted|wand_refuted|wand_input|unfold_input|package_split)
    target='(assert (not (= $$x (/ 0 1))))'
    check='matching [(]entailment[)]'
    decisive=1
    verdict='f Failure'
    case "$1" in
      candidate|package_split) proc=checkCandidate ;;
      unfold_input) proc=checkCandidate; decisive=0; verdict='s Success' ;;
      candidate_choice) proc=checkCandidateChoice; decisive=0; verdict='s Success' ;;
      mismatch) proc=checkMismatch; decisive=0; verdict='s Success' ;;
      hint) proc=checkHint ;;
      rank_refuted) proc=checkRank ;;
      rank_binding_refuted) proc=checkBinding ;;
      wand_refuted) proc=checkWand ;;
      wand_input) proc=checkWand; decisive=0; verdict='s Success' ;;
    esac ;;
  *) exit 2 ;;
esac
reason='injected unknown'
case "$2" in
  control) expected=forwarded ;;
  retry) expected='unknown forwarded' ;;
  hint-only) expected='unknown unknown unknown forwarded' ;;
  two-hints) expected='unknown unknown unknown unknown unknown unknown forwarded' ;;
  exhaust) expected='unknown unknown unknown' ;;
  no-reason) expected='unknown unknown unknown'; reason='solver returned unknown after retries' ;;
  protocol|syntax|batch-syntax) expected=malformed ;;
  restart-syntax|restart-batch-syntax) expected='malformed restart' ;;
  *) exit 2 ;;
esac

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
src=$(dirname "$0")
cp "$src/$fixture.gil" "$dir/input.gil"
cp "$src/solver.sh" "$dir/"
ln -s "$(command -v z3)" "$dir/z3"
cd "$dir"
printf '%s\n' "$target" "$observe" > target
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
# Only a decisive answer is reusable. The two failures request the same
# model, and the required output check repeats the optional hint query.
case "$1/$2" in
  mismatch/control) expected='' ;;
  unfold_binding_repeat/two-hints) expected='unknown unknown unknown unknown unknown unknown reverse' ;;
  unfold_repeated_score/exhaust) expected="$expected $expected $expected reverse" ;;
  unfold_binding_repeat/*|unfold_repeated_score/*) expected="$expected reverse" ;;
  rank_reverse/hint-only|rank_reverse_choice/hint-only)
    expected='unknown unknown unknown reverse' ;;
  rank_reverse_first/hint-only) expected=reverse ;;
  rank_binding_repeat/exhaust|wand_binding_repeat/exhaust|rank_binding_syntax/exhaust|wand_binding_syntax/exhaust)
    expected="$expected $expected $expected" ;;
  countermodel/exhaust|countermodel/no-reason|hint/exhaust|hint/no-reason|rank_first/exhaust|\
  wand/exhaust|wand_frame/exhaust|wand_refuted/exhaust|rank_binding_third/exhaust)
    expected="$expected $expected" ;;
esac
[ "$actual" = "$expected" ] || fail "Expected $expected for $target"
if [ "$expected" = 'malformed restart' ]; then
  [ "$rc" = 125 ] && grep -Fq 'SMT failure while reading solver reply' output ||
    fail "Expected the original solver protocol error after restart failure"
elif [ "$expected" = malformed ]; then
  [ "$rc" = 125 ] && grep -Fq 'SMT failure' output ||
    fail "Expected a solver protocol error"
elif [ "$1" = countermodel ]; then
  [ "$rc" = 1 ] && [ "$(grep -c 'Pure assertion failed: false' output)" = 2 ] ||
    fail "Expected both assertion failures regardless of model availability"
elif { [ "$2" = exhaust ] || [ "$2" = no-reason ]; } &&
     [ "$1" != rank_partial ] && [ "$1" != rank_partial_choice ] &&
     [ "$1" != unfold_repeated_score ]; then
  if grep -Eq "All specs succeeded|There were failures|Couldn't satisfy postcondition|Original Backtrace" output; then
    fail "Unexpected verification verdict or backtrace"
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
  if [ "$1" = unfold_binding_other ]; then
    grep -Fq 'Pure assertion failed' output || fail "Expected an assertion failure"
  elif [ "$1" = package_split ]; then
    grep -Fq "Couldn't assert (#x == 0.)" output || fail "Expected a split output mismatch"
  elif [ "$verdict" = 'f Failure' ]; then
    grep -Fq "Couldn't satisfy postcondition" output || fail "Expected a postcondition failure"
  fi
fi
