Only paths that reach the end of a statement list execute its trailing tactics.

  $ gillian-js verify trailing.js -l disabled --proc fallthrough --proc empty --proc branch --proc loop --proc afterReturn --proc switchDirect > output
  $ grep 'Obtained .* symbolic tests' output
  Obtained 6 symbolic tests in total

Each reachable false assertion must fail verification at the tactic.

  $ for proc in wrongFallthrough wrongEmpty wrongBranch wrongLoop switchFallthrough switchDefault; do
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
    Couldn't assert (#seen == 2.).
  switchFallthrough: 1
    Couldn't assert (1. == 2.).
  switchDefault: 1
    Couldn't assert (1. == 2.).

Concrete execution ignores proof commands. Documentation tags remain comments.

  $ gillian-js exec execution.js -l disabled
  $ gillian-js exec documentation.js -l disabled
  $ gillian-js wpst documentation.js -l disabled > output
