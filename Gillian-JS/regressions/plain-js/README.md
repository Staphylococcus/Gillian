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

The fixture checks three separate behaviors.

- Partial verification proves `snapshot` and rejects `wrongSnapshot` at
  the postcondition. Both execute the real arguments initializer.
- Total verification proves `outer`, which declares a strict inner function
  without calling it. It also proves `reassign` and rejects the same
  function with an incorrect result in `wrong`.
- Total verification reports `unknown` for `snapshot`. The loop in
  `create_arguments_object` lacks a ranked invariant. The test checks this
  specific reason in a complete version 1 report. A missing runtime body or
  an unrelated failure would fail the check.
