#!/bin/sh
# Simple_smt starts Z3 with an empty environment. The test runner supplies
# the selector and the real solver in a private working directory.
set -eu
read -r mode < mode
case "$mode" in
  restart-*)
    if [ -s attempts ]; then
      # Fail the replacement's first startup acknowledgement.
      echo restart >> attempts
      echo ')'
      exit 0
    fi
    mode=${mode#restart-} ;;
esac
# An optional second assertion set records the reverse equality without
# changing its reply.
{ read -r target; read -r observe || observe=''; } < target
assertions=
injected=no

# Use SMT-LIB echo so Z3 emits the injected replies in protocol order.
# Match the entire assertion set, including the empty model query.
while IFS= read -r line; do
  case "$line" in
    '(reset)') assertions=; injected=no ;;
    '(assert '*)
      assertions=$assertions$line
      if [ "$mode" = batch-syntax ] && [ "$assertions" = "$target" ]; then
        echo malformed >> attempts
        line='(echo ")")'
      fi ;;
    '(check-sat)')
      injected=no
      if [ -n "$observe" ] && [ "$assertions" = "$observe" ]; then
        echo reverse >> attempts
      fi
      if [ "$assertions" = "$target" ]; then
        # A long-lived verifier can remove the injection between runs.
        if [ "$mode" = exhaust ]; then read -r mode < mode; fi
        case "$mode" in
          protocol)
            echo malformed >> attempts
            line='(echo "malformed")' ;;
          syntax)
            echo malformed >> attempts
            line='(echo ")")' ;;
          exhaust|retry|no-reason|hint-only|two-hints)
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
        # Gillian requests a reason when the hint exhausts its retries.
        case "$mode" in
          two-hints) mode=hint-only ;;
          hint-only) mode=control ;;
        esac
      fi ;;
  esac
  printf '%s\n' "$line"
done | ./z3 "$@"
