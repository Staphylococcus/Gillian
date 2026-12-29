# Which values can a procedure contract name?

**Decision for ROA-6835.** Bind each input once per call in both
the public precondition (PRE) and public postcondition (POST). Check private
observations against the actual exit store. Only logical witnesses can acquire
existential values during contract matching.

This is the target behavior. At `f7e67665` the fork still accepts false
proofs. ROA-6836 covers entry validation and call arity. ROA-6837 covers
final matching, omitted results and summary agreement. ROA-6839 covers
scope preservation.

## Binding rules

| Name | PRE | POST at body exit | Caller using the summary |
| --- | --- | --- | --- |
| Formal `x` | Argument at its position, or `undefined` if missing | Same entry value, even after `x := …` | Substitute that call's input only at matching arity |
| Surplus `raw_args` slot | Corresponding actual argument | Same entry value | Use the complete argument vector |
| `ret` | Forbidden | Actual result for this completion | Fresh result constrained only by the public POST |
| Other bare program name | Forbidden | Forbidden, even if a local exists | Never learn or export it |
| Logical `#a` free in PRE | Fixed for this case | Same identity through all expansions | Match against this invocation |
| POST-only `#w` | Absent | Existential, subject to all its constraints | Fresh per invocation, never caller-selected |
| `--proof-final-local=f:x:#w` | No binding | Require the final slot `x` and check `x v== #w` | Only the public facts about `#w` survive |
| `verify_scope` | No binding | Require the final source and check equality to the target scope list | Keep the public list and witness, omit the private equality |

Assignment changes the executable slot only. Snapshot values and location
identities without copying the heap. Express updates through `ret`, final
heap facts or an explicit observation. In JavaScript use
`scope(x: #value) * (ret == #value)`
to compare a lexical local with the result. A bare GIL name cannot perform
that lookup.

## Enforcement points

1. **Validate source before pruning.** Match ordered formals to the body.
   Check every PRE and POST against [Spec.input_params](GIL_Syntax/Spec.ml)
   and the table above, even for contradictory cases. Include linked imports,
   callable declarations, [checked overlays](../Gillian-JS/lib/Compiler/JS2GIL_ParserAndCompiler.ml)
   and direct verifier inputs. Reject duplicate inputs and reserve `ret` for
   the result. Preserve [raw argument restrictions](GIL_Syntax/Proc.ml).
2. **Recheck after expansion.** [Preprocessing](engine/Abstraction/LogicPreprocessing.ml)
   must check instantiated names before reduction, respecting predicate binders.
   [Normalization](engine/Abstraction/Normaliser.ml) may constrain only declared
   inputs. Check the initial store domain and pin the input values across
   simplification. Repeat these checks in direct verifier calls.
3. **Separate public and private matching.** [Verifier](engine/Abstraction/Verifier.ml)
   must build the public substitution from pinned inputs and the actual result.
   Resolve private sources separately from the exit store, even for a formal
   of the same name. Require presence, allowing `undefined`. Validate fresh
   targets in every original POST. Preserve private equalities for surviving
   alternatives even if simplification erases a witness. Zero alternatives
   still mean false. Keep these rules local to procedure contracts.
4. **Reuse only public facts.** Apply the following rules to direct calls
   and `Apply` in both modes. Reject output bindings via `use_subst`.

### Argument count and result at a call

[Body execution](engine/general_semantics/general/g_interpreter.ml) binds
missing formals to `undefined` and gives extra arguments no formal slots.
The `args` command sees the original vector, including extras and excluding
padding. Before padding or truncation, compare its length with
`Spec.summary_arity` (the full `raw_args` vector when present). Require an
exact match for **every** summary, including partial proofs and recursive
uses. On mismatch, execute the body with the original vector if the mode's
existing rules permit it. Otherwise report unsupported. Never widen a
summary's domain by adapting the argument list.

[Summary matching](engine/Abstraction/PState.ml) checks PRE against these
inputs. For each feasible completion, give the caller a fresh symbolic
result shared by all occurrences of `ret` in that POST alternative. The
caller must establish its claim for **every** result the public facts allow.
If POST omits `ret`, it supplies no result constraint. Never default to
`undefined`, reuse the destination's prior value or let the caller pick a
convenient witness. If the verifier cannot represent this result, decline
summary reuse and execute the body when permitted, else report unsupported.
The body must still produce an actual result.

## Outcomes and controls

Use the [v1 result contract](../README.md#version-1) without adding verdicts.
Give the procedure, original case index, phase, offending name, reason and
source location when available. Exit codes below describe isolated runs.

| Condition | Partial and total CLI | Total report when requested |
| --- | --- | --- |
| Malformed syntax or structurally invalid metadata that prevents loading | Compilation error, 2 | No usable report |
| Selected case under verification with an illegal PRE or POST name | Reject during preprocessing, 1 | `unproved` with `is_preprocessing: true` |
| Valid obligation outside supported semantics | Explain limitation, 124 | `unknown` with reason |
| False claim or missing required exit value | Analysis failure, 1 | `unproved` with diagnostic |
| Valid successful check | Success, 0 | `proved` |

Validate names even outside the [requested cases](engine/Abstraction/Total_cases.ml).
An illegal name in any case disqualifies the whole procedure's summary.
Keep its executable body available. An unselected case has no report row
and its name error alone does not fail the run. Requested cases that the
verifier skips or trusts retain their single `unknown` row. Never overwrite
that row or use an invalid contract as an assumption. Errors that prevent
linking still abort the run.

Complete the report with one row per requested case. A caller that needs
an unavailable summary gets `unknown` unless it has an independent failure
or executes the body. Mixed runs retain the existing aggregate exit policy.
Reject incomplete reports. Only a valid infeasible PRE can justify
`vacuously_proved`. An internal error (125) fails the regression.

### Regression cases

Run both modes with unfolding on and off. Check body and summary paths
independently, including direct calls and literal `Apply`. Use
`--proof-dependency=caller:helper` in total mode to isolate binding from
proof order. Compare with `--total --closed-entry --proc=caller`.

- **Invented input.** Keep the invalid PRE `x == 1i` on a parameterless
  helper returning `x` and promising `ret == 1i`. Let the caller claim the
  same result. Checking the helper alone fails preprocessing (exit 1), even
  if PRE also contains false. Request both in total summary mode and expect
  helper `unproved`, caller `unknown` and exit 124. With closed entry on the
  caller alone, ignore the invalid contract and execute the helper. Expect
  only caller `unproved` for `Undefined variable: x`, exit 1. Both reports
  must be complete. Declare `x` as a formal instead. Passing `1i` proves
  the result and passing `0i` fails.
- **Omitted result.** A helper with PRE and POST `emp` returns `1i`.
  Summary reuse cannot prove a caller's claim of `undefined` or even `1i`.
  Executing the body proves only the latter. An explicit `ret == undefined`
  with a matching body must support that caller claim.
- **Argument count.** Have the helper return `args`. For zero formals use
  POST `ret == {{ }}`. For one formal `x` use `ret == {{ x }}`. Calling the
  first with `1i` returns `{{ 1i }}`. Calling the second with no arguments
  returns `{{ }}`. Reject summary reuse in both cases. Inlining must refute
  `{{ }}` and `{{ undefined }}`, respectively. Explicitly passing
  `undefined` to the one-parameter helper must give `{{ undefined }}`.
- **Invented final value.** After `x := 0i; ret := x` in a parameterless
  procedure, reject the bare claim `x == 1i`. An explicit final observation
  must prove `#w == 0i` and reject `#w == 1i`. Reject JavaScript
  `@post (ret == x)` for a private or undeclared `x`. With the scope check
  above, a function that sets `x` to zero and returns one fails.
- **Reassigned formal.** At the baseline both modes prove this caller via
  the summary, while total closed-entry execution refutes it.

```text
spec helper(x)
[[ (x == 1i) ]] [[ (ret == x) ]] normal
proc helper(x) { x := 0i; ret := x; return };
spec caller()
[[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { ret := "helper"(1i); return };
```

The helper returns `0i` but promises its input `1i`. Under this decision the
helper fails and the caller lacks a valid summary. Change the helper's POST
to `ret == 0i` and the caller must fail for a claim of `1i` and pass for
`0i`. Remove the assignment instead and both original claims hold.

## Compatibility

The binding rules apply to partial and total proofs. Upstream partial
verification also accepted the invented input and invented final value
examples. The fork adds
[closed entry](../Gillian-JS/regressions/closed-entry/README.md)
(execute helpers, never publish the entry as a summary), total proof ordering,
rank checks and v1 reports. This decision extends the total summary arity
check to partial verification. Keep `raw_args` restricted
to total non-entry helpers with the formal prefix and proof-only surplus
slots. Final-local options require a fresh total run.

Recheck existing proofs and dependent callers before reuse, including
calls with mismatched arity and POSTs that omit `ret` or mention
reassigned formals. To preserve an intended final-value
claim, use an explicit observation. A bare formal would check the input.
