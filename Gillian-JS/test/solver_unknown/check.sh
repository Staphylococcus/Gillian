#!/bin/sh
set -eu
case "$1" in
  production)
    target='(assert (< (/ 1701 1) $$x))'
    proc=checkChoice
    check='produc(e|tion)|admissibility'
    decisive=1
    verdict='(s f|f s) Failure' ;;
  matching)
    target='(assert (< (* $$x $$x) (/ 0 1)))'
    proc=checkSquare
    check='match(ing)?|entailment'
    decisive=0
    verdict='s Success' ;;
  *) exit 2 ;;
esac
case "$2" in
  control) expected=forwarded ;;
  retry) expected='unknown forwarded' ;;
  exhaust) expected='unknown unknown unknown' ;;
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
[ "$actual" = "$expected" ] || fail "Expected $expected for $target"
if [ "$2" = exhaust ]; then
  # Progress may precede the diagnostic on the same line. Require all
  # fields in the diagnostic itself, with complete procedure and check names.
  [ "$rc" = 124 ] && awk -v proc="$proc" -v check="$check" '
    function token(pattern) {
      return "(^|[^[:alnum:]_.])(" pattern ")([^[:alnum:]_.]|$)"
    }
    sub(/^.*Verification inconclusive/, "") &&
      $0 ~ token(proc) && tolower($0) ~ token(check) &&
      index($0, "injected unknown") { found = 1 }
    END { exit !found }
  ' output ||
    fail "Expected Verification inconclusive for $proc during $1"
else
  [ "$rc" = "$decisive" ] && grep -Eq "procedure $proc[.][.][.] $verdict$" output ||
    fail "Expected $verdict for $proc"
fi
