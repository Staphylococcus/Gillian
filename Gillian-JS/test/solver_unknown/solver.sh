#!/bin/sh
# Simple_smt starts Z3 with an empty environment. The test runner supplies
# the selector and the real solver in a private working directory.
set -eu
read -r mode < mode
read -r target < target
assertions=
injected=no

# Use SMT-LIB echo so Z3 emits the injected replies in protocol order.
# Match the entire assertion set, including the empty model query.
while IFS= read -r line; do
  case "$line" in
    '(reset)') assertions=; injected=no ;;
    '(assert '*) assertions=$assertions$line ;;
    '(check-sat)')
      injected=no
      if [ "$assertions" = "$target" ]; then
        case "$mode" in
          protocol)
            echo malformed >> attempts
            line='(echo "malformed")' ;;
          exhaust|retry|no-reason)
            echo unknown >> attempts
            line='(echo "unknown")'
            injected=yes
            if [ "$mode" = retry ]; then mode=control; fi ;;
          control) echo forwarded >> attempts ;;
        esac
      fi ;;
    '(get-info :reason-unknown)')
      if [ "$injected" = yes ] && [ "$mode" = no-reason ]; then
        line='(echo "unsupported")'
      elif [ "$injected" = yes ]; then
        line='(echo "(:reason-unknown ""injected unknown"")")'
      fi ;;
  esac
  printf '%s\n' "$line"
done | ./z3 "$@"
