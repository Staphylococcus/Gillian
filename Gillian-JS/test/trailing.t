Only paths that reach the end of a statement list execute its trailing tactics.

  $ gillian-js verify trailing.js -l disabled --proc fallthrough --proc empty --proc branch --proc loop --proc afterReturn > output
  $ grep 'Obtained .* symbolic tests' output
  Obtained 5 symbolic tests in total

Each reachable false assertion must fail verification at the tactic.

  $ for proc in wrongFallthrough wrongEmpty wrongBranch wrongLoop; do
  >   status=0
  >   gillian-js verify trailing.js -l disabled --proc "$proc" > output 2>&1 || status=$?
  >   echo "$proc: $status"
  >   grep "Couldn't assert" output
  > done
  wrongFallthrough: 1
    Couldn't assert (#seen == 1.).
  wrongEmpty: 1
    Couldn't assert (1. == 2.).
  wrongBranch: 1
    Couldn't assert (#seen == 0.).
  wrongLoop: 1
    Couldn't assert (#seen == 0.).
