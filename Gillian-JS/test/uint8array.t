Folded view facts, DataView construction, and supported slices

  $ gillian-js verify uint8array.js -l disabled --proc=viewBounds --proc=dataView --proc=sliceAtEnd --proc=sliceRange > valid
  $ grep '^Verifying one spec' valid | sort
  Verifying one spec of procedure dataView... s Success
  Verifying one spec of procedure sliceAtEnd... s Success
  Verifying one spec of procedure sliceRange... s Success
  Verifying one spec of procedure viewBounds... s Success

Unsupported indices must fail at the call, before producing the result.

  $ gillian-js verify uint8array.js -l disabled --proc=fractionalStart --proc=fractionalEnd --proc=reversed > invalid
  [1]
  $ grep -o "Couldn't assert ([^)]*)" invalid | sort
  Couldn't assert (2. <= 1.)
  Couldn't assert (is_int 0.5)
  Couldn't assert (is_int 2.5)
