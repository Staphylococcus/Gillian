Preserve both wrapper and target alternatives, prove exclusions from facts,
and respect existing direct lookup, fresh binding and auto-folding.

  $ gillian-js verify -a cases.gil -l disabled --proc=expose --proc=equivalent --proc=both --proc=choose --proc=direct --proc=fallback --proc=freshOut --proc=excluded > valid
  $ grep '^Verifying one spec' valid | sort
  Verifying one spec of procedure both... s s Success
  Verifying one spec of procedure choose... s s Success
  Verifying one spec of procedure direct... s Success
  Verifying one spec of procedure equivalent... s Success
  Verifying one spec of procedure excluded... Vanished
  Verifying one spec of procedure expose... s Success
  Verifying one spec of procedure fallback... s Success
  Verifying one spec of procedure freshOut... s s Success

A missing target, an unaccounted type-production failure or a wrong output
must prevent a speculative proof.

  $ gillian-js verify -a cases.gil -l disabled --proc=missing --proc=unresolved --proc=wrong > invalid
  [1]
  $ grep '^Verifying one spec' invalid | sort
  Verifying one spec of procedure missing... f Failure
  Verifying one spec of procedure unresolved... f Failure
  Verifying one spec of procedure wrong... f Failure
  $ grep -c 'Unfold of Leaf: the out-parameter' invalid
  3

Manual proofs require explicit exposure.

  $ gillian-js verify -a cases.gil -l disabled --manual --proc=expose > manual
  [1]
  $ grep -c 'Missing predicate Leaf' manual
  1

The second target definition refutes a one-sided postcondition.

  $ gillian-js verify -a cases.gil -l disabled --proc=oneSided > sibling
  [1]
  $ grep '^Verifying one spec' sibling
  Verifying one spec of procedure oneSided... f s Failure
  $ grep -c "Couldn't satisfy postcondition" sibling
  1

Keep the witness and frame of a successful auto-fold even when a wrapper
offers another witness or contains other concrete predicates.

  $ gillian-js verify -a cases.gil -l disabled --proc=witness --proc=abstractFrame --proc=branchingFrame > recovered
  $ grep '^Verifying one spec' recovered | sort
  Verifying one spec of procedure abstractFrame... s Success
  Verifying one spec of procedure branchingFrame... s Success
  Verifying one spec of procedure witness... s Success
  $ gillian-js verify -a cases.gil -l disabled --proc=otherWitness > other
  [1]
  $ grep '^Verifying one spec' other
  Verifying one spec of procedure otherWitness... f Failure
  $ grep -c "Couldn't satisfy postcondition" other
  1

At c = 0.5 the product is integral. The second definition remains feasible
and supplies no Leaf, so recovery cannot establish the requested output.

  $ gillian-js verify -a cases.gil -l disabled --proc=fractional > fractional
  [1]
  $ grep '^Verifying one spec' fractional
  Verifying one spec of procedure fractional... f Failure
  $ grep -c 'Unfold of Leaf: the out-parameter #v' fractional
  1
