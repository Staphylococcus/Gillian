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

See [procedure contract bindings](GillianCore/procedure-contracts.md) for
the decision on entry values, private observations and summary reuse.
Gillian checks procedure preconditions against the declared inputs before
unfolding and again at verifier entry. A local assignment cannot justify a
PRE name. Declare a formal or use a logical variable for a proof witness.
Partial and total summary calls require the exact argument count, including
any declared `raw_args` slots. Body execution still sees the original vector.

### JSON report for total verification

Use `--proof-report FILE` with `verify --total` to read case results without
parsing logs. For example, from the repository root, run the mixed GIL
fixture with two requested bindings.

```sh
dune build Gillian-JS/bin/gillian_js.exe
out=$(mktemp -d)
_build/default/Gillian-JS/bin/gillian_js.exe verify -a --total \
  Gillian-JS/regressions/total-report/mixed.gil \
  --proof-report "$out/cases.json" \
  --proof-witness='#n' --proof-witness='#missing'
```

The fixture intentionally exits with code 124. It proves independent cases,
finds a contradictory precondition, rejects a postcondition and cannot use
the failed helper to prove its caller. The report contains all four verdicts.
Omit the report and witness options to use the ordinary CLI. The report
does not change the verifier's aggregate exit status.

Use a **new file for every invocation**, outside Gillian's results directory
and separate from other outputs. Gillian creates it exclusively after linking
and identifying the requested cases. A failed invocation can leave no file,
an incomplete document or a partial write. Never reuse an earlier report.

By default Gillian selects all non-internal procedures and lemmas.
`--procs-only` selects procedures. To choose names, repeat `--proc NAME`
and `--lemma NAME` in any combination. Explicit names replace the default
selection and repeated names select the same target once. Include at least
one procedure and the required supporting proofs. Select all original cases
of each named target together. Total verification requires a fresh run.

#### Version 1

```json
{
  "version": 1,
  "complete": true,
  "results": [
    {"kind": "procedure", "name": "answer", "index": 0, "verdict": "proved"}
  ]
}
```

Read the file as one UTF-8 JSON object. **Reject the entire report** on a
parse error, an unfamiliar version, or anything other than `complete: true`.
Gillian writes provisional results as proof groups finish. It marks the
report complete only after verification returns and each requested case
has exactly one result. Completion allows failures and inconclusive checks.
Clients decide which verdicts they accept.

Key results by `(kind, name, index)`. The kind is `procedure` or `lemma`.
The index starts at zero in the original specification list, before
preprocessing. A split case still has one result. Execution order can change.

| `verdict` | Meaning and additional fields |
| --- | --- |
| `proved` | All feasible checks and required supporting proofs succeeded. |
| `vacuously_proved` | The string `reason` explains why the precondition cannot hold. |
| `unknown` | The string `reason` describes a skipped or unresolved check or missing support. |
| `unproved` | A definitive failure takes precedence over unresolved checks. The `diagnostic` object records its `msg`, nullable `in_target` and `loc`, and boolean `is_preprocessing`. |

A non-null `loc` gives `loc_source`, `loc_start` and `loc_end`. Each position
has `pos_line` and `pos_column`. Repeat `--proof-witness='#name'` to include a
[`bindings` object](#reading-a-failed-checks-scalar-bindings) on each
`unproved` result. Only the requested logical names appear, once each.
Without that option Gillian omits `bindings`.

The [example client](Gillian-JS/regressions/total-report/client.py) checks
completion and exact case coverage before returning any result. Run the
CLI and internal controls with Python 3 and the usual build dependencies.

```sh
python3 -B Gillian-JS/regressions/total-report/run.py _build/default/Gillian-JS/bin/gillian_js.exe
python3 -B Gillian-JS/regressions/total-report/procedure_inputs.py _build/default/Gillian-JS/bin/gillian_js.exe
dune exec GillianCore/test/run_tests.exe -- test "Total cases|Total witnesses|Total report"
```

### Original case identities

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

### Interpreting total verification

After verification finishes, call `Engine.Total_cases.verdict` on each original
slot. An interrupted run supplies no proof, even for an earlier successful slot.

| Verdict | Evidence |
| --- | --- |
| `Vacuously_proved reason` | The precondition reduces to false, or every expansion produces states and the solver rejects all of them as unsatisfiable. |
| `Unproved failure` | A definitive failure takes precedence over unresolved siblings. The failure keeps its diagnostic and any model from the same check. |
| `Unknown reason` | A check remains incomplete, the verifier skipped it, or required support is missing. |
| `Proved` | All feasible checks succeed and every required supporting proof holds. |

Each original case fixes its free precondition variables and any implicit
lemma parameters before unfolding. Every expansion keeps those inputs
through normalization and postcondition matching, even for names such as
`#lvar_0` and `#loc_0`. Lemma applications and explicit unfolds require
fresh, distinct output names. Before evaluating the arguments, the verifier
checks the outputs against every free logical variable in those arguments,
the current proof state and any suspended caller.

A logical variable that occurs only in a postcondition can take a value during
matching. A caller cannot choose that value through `use_subst`. In total
mode a substitution selects only cases with the requested label and
can supply each declared input witness at most once. When a call omits
a binding, the matcher keeps postcondition-only witnesses local even if
the caller uses the same name. The verifier still checks
the selected precondition against the call arguments.

The normalizer substitutes predicate arguments simultaneously. For example,
in a call `P(y, true)` to `P(x : Int, y : Bool)`, the integer constraint
applies to the caller's `y`. The parser gives each `_` a distinct name
that avoids explicit names, even those later in the input. Before unfolding
predicates, the verifier reserves both explicit names and the implicit
logical bindings of lemma parameters.

The normalizer uses exact value equality (`v==`) to substitute logical
variables and restore their bindings. Numeric equality (`==`) allows
opposite signed zeros and rejects NaN even when comparing it to itself.
When both equalities can bind a witness, the matcher tries the exact
binding first and checks the numeric constraint against that value.
The matcher prefers a direct binding over solving an arithmetic expression
backwards, since floating-point operations can round. It also retains the
previous order, which tries exact constraints first, when that order yields
a different plan. This can recover the other sign of zero even when an
alias or a negated comparison distinguishes it.

If neither order proves a total postcondition, Gillian can choose different
orders for independent witnesses. For example, with `ret` equal to `+0.0`,
the following assertions need `#x` from subtraction and `#y` directly
from `0.1`. Subtracting `1.0` from `1.1` would round to a different value.

```text
(ret == #x) * (0.0 v== -0.0 - #x) * (0.1 == #y) * (#y + 1.0 v== 1.1)
```

Bindings that depend on each other share one order. Each attempt starts
from the same final state and checks the full postcondition, including
comparisons across groups. Gillian tries up to 32 additional orders per
final state, one at a time. If alternatives remain at the limit, the
case receives `unknown` unless another check definitively fails.

In total verification, a lemma application or predicate unfold can supply
the first usable binding for a postcondition. For example, `ret i< #w`
can use a witness that `apply Pick() [bind: #w]` supplies in the body.
The verifier plans each final state's checks with that state's bindings,
including exact aliases. A witness of `-0.0` matches a return value of
`+0.0` under `==` and fails under `v==`.

If a final state still lacks a matching plan, the case receives `unknown`
unless another check definitively fails. Independent cases continue.
Ordinary verification still requires a plan before execution.

The normalizer distinguishes an unsatisfiable state from a feasible state
that disappears during memory substitution. An empty expansion, failed
resource production, or an empty result from simplification before a
memory action, final simplification, or postcondition matching cannot
establish a proof. In total mode the matcher
can exhaust its alternatives without producing a match or a diagnostic.
The verifier treats that result as inconclusive. The same rule covers a
procedure or lemma with no completed outcomes, an unresolved required solver
query, or exhausted exploration. Checked pruning can leave a valid proof
when another feasible alternative succeeds.

If a procedure or lemma uses its own specification as an induction hypothesis,
the verifier requires the whole group to succeed. Otherwise, a case that
relied on induction receives `Unknown` even if its local checks passed.
Direct proofs and definitive failures keep their verdicts.

The verifier skips matching plans for declarations with no executable checks.
Only feasible cases contribute to callable summaries. The verifier checks
every original case before admitting a summary and retains the surviving
precondition guards. An entirely vacuous group supplies no callable summary
and keeps the CLI's nonzero exit. A local failure can block a caller while
independent checks continue. The CLI exit status describes the whole run.

See the [explicit-unfold controls](Gillian-JS/regressions/explicit-unfold-totality/README.md#case-verdicts)
for examples of all four verdicts. Run the controls from the repository root with
`dune exec GillianCore/test/run_tests.exe -- test "Total cases"`.

### Reading a failed check's scalar bindings

After total verification finishes, a client can inspect a counterexample
without asking the solver for another model. Pass the original case slot
and a set of GIL logical names to `Engine.Total_witness.project`.

```ocaml
let witness_for slot =
  let requested = Utils.Containers.SS.of_list [ "#n"; "#x" ] in
  Engine.Total_witness.project ~requested slot
```

An empty set disables projection. Only an `Unproved` case can return a
witness. The witness carries the original case identity and the diagnostic
of the same failed check. Selection never changes which failure Gillian
reports. Keep both fields with the result of
`Engine.Total_witness.bindings_to_yojson`, which encodes only the bindings.

Each requested name appears once. Gillian reads concrete scalar definitions
from that check's saved model, including scalars inside GIL literal
constructors. A missing model, missing definition, ambiguous name, non-scalar
value or term that requires solver evaluation yields `unavailable`. Gillian
never fills gaps from another check. For example, a model that assigns
negative zero to `#n` and omits `#x` gives this object.

```json
{
  "#n": {"type": "number", "value": "8000000000000000"},
  "#x": {"type": "unavailable"}
}
```

| `type` | JSON `value` |
| --- | --- |
| `integer` | Decimal string of arbitrary length, with a leading minus for negative integers |
| `number` | Exactly 16 lowercase hex digits, most significant first. Interpret the bits as IEEE 754 binary64, preserving both zeros, finite values, infinities and NaN. SMT treats NaN as one value. |
| `boolean` | JSON `true` or `false` |
| `bytes` | Array of integers from 0 to 255 for a GIL byte string |
| `utf16` | Array of code units from 0 to 65535, including lone surrogates |
| `unavailable` | No `value` field |

Run `dune exec GillianCore/test/run_tests.exe -- test "Total witnesses"`
to check selection, solver commands, failure ownership and JSON round trips.

# License
Gillian is licensed under the [BSD-3 License](https://choosealicense.com/licenses/bsd-3-clause/).
