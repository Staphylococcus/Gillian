# Plain JavaScript frontend

From the repository root, run

```sh
dune build Gillian-JS/bin/gillian_js.exe
python3 Gillian-JS/regressions/plain-js/run.py _build/default/Gillian-JS/bin/gillian_js.exe
```

The compiler accepts ES5 source directly. Callers that need a source transform
must run it before calling Gillian. The CLI rejects the former
`--es2015-front-end` option. These checks use the bundled runtime and require
neither Node.js nor Babel.

A strict function that reads its own `arguments` initializes the object from
the actual arguments before the body runs. Reassigning a parameter leaves
the original indexed value intact. A nested function owns its own object.
Verification rejects non-strict reads because it cannot model the alias
between parameters and indexed properties. It preserves the script's mode.

## Total verification of strict arguments

Both partial and total verification prove `snapshot` and reject
`wrongSnapshot` at its postcondition. Select the caller alone. Gillian
executes the real `create_arguments_object` helper, including every property
write. It uses the actual argument count even when the caller supplies more
or fewer values than the function declares.

The JSIL and GIL command `variant(expression)` at a loop header asks total
verification to check each iteration without abstracting the heap or locals.
Partial verification ignores this annotation. The allocator starts at the
last index and uses `variant(as_int (indx + 1))` to count the remaining
properties. The count reaches zero before the exit test, including on an
empty call.

- A negative or nondecreasing rank fails the proof.
- A symbolic rank or one above Gillian's expansion budget gives `unknown`
  (exit 124). The fixture checks the default boundary of 100 arguments and
  the diagnostic for 101. This limit only affects the proof.
- For induction over symbolic counts, use an invariant with a variant.
  Total verification still rejects cycles without a ranked header.

The suite checks version 1 reports, nested ownership, reassignment, explicit
`undefined`, NaN and signed zero. It also changes the rank and a property
value separately in temporary runtime copies to check that Gillian detects
each error for the expected reason.
