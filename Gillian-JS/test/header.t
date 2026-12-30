The Amazon header reader loads the version byte after checking the fixed
header length. The byte bounds imply a numeric first element, and the
read must return that value.

  $ gillian-js verify header.js --proc readVersion -l disabled > output
  $ grep 'Obtained .* symbolic tests' output
  Obtained 1 symbolic tests in total

An unsupported version must reach the assertion after getUint8(0).

  $ status=0
  $ gillian-js verify header.js --proc wrongVersion -l disabled > output 2>&1 || status=$?
  $ echo "$status"
  1
  $ grep "Couldn't assert" output
    Couldn't assert (l-nth(#data, 0i) == 1.).
