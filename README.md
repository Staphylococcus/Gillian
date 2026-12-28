![CI](https://github.com/GillianPlatform/Gillian/workflows/CI/badge.svg?branch=master)

# The Gillian Platform

## Structure

The project contains:

```bash
.
├── Gillian-C   # Instantiation of Gillian for CompCert-C.
├── Gillian-JS  # Instantiation of Gillian for ES5 JavaScript.
├── GillianCore # The Gillian library.
└── wisl        # Instantiation of Gillian for a small While language
                # for research and teaching.
```

## Documentation
You can view the latest documentation [here](https://GillianPlatform.github.io).

## Total verification cases

With `verify --total`, Gillian rejects an unknown procedure or lemma in an
explicit selection, even if another name matches. Partial verification keeps
its existing selection behavior.

`Engine.Total_cases` tracks each procedure or lemma by kind, name and zero-based
position in the original specification list. Create the inventory before logic
preprocessing and pass it to both preprocessing and verification. Each slot
keeps skipped cases, preparation errors, pending checks and execution outcomes
distinct. An empty slot alone establishes no proof. A failed pure postcondition
can retain the model of its own surviving match error. Gillian discards models
from recovered alternatives and leaves ambiguous failures without a model.

Run the controls from the repository root with
`dune exec GillianCore/test/run_tests.exe -- test "Total cases"`.

# License
Gillian is licensed under the [BSD-3 License](https://choosealicense.com/licenses/bsd-3-clause/).
