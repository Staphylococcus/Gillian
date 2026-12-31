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
| Explicit abstract location (`Expr.ALoc`) | Forbidden | Forbidden | Disqualifies the summary |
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

Reserve abstract locations for the verifier. Reject `Expr.ALoc` in every
PRE and POST, including both [GIL spellings](gil_parser/GIL_Lexer.mll) `_$l_x`
and `_$l_#x`. Check the expression kind, even in nested terms and direct
AST inputs. A concrete location such as `$lobj` remains legal, as does a
logical variable such as `#loc_0`. Use `(ret == #w) * types(#w : Obj)` for
an object witness. [Matching](engine/Abstraction/MP.ml) must establish the
type from the actual result. Preserve identities that the verifier creates
during heap reasoning and keep them distinct from source names.

## Enforcement points

1. **Validate source before pruning.** Match ordered formals to the body.
   Check every PRE and POST against [Spec.input_params](GIL_Syntax/Spec.ml)
   and the table above, even for contradictory cases. Include linked imports,
   callable declarations, [checked overlays](../Gillian-JS/lib/Compiler/JS2GIL_ParserAndCompiler.ml)
   and direct verifier inputs. Reject duplicate inputs and reserve `ret` for
   the result. Preserve [raw argument restrictions](GIL_Syntax/Proc.ml).
   [Source inspection](engine/Abstraction/Procedure_input_validation.ml) checks
   PREs before preprocessing and at direct verifier entry. It takes the mode
   explicitly and returns each effective contract's table owner, origin, body
   presence, ordered inputs and located case results. Selection and reporting
   cannot change these facts. The [compatibility adapter](engine/Abstraction/Procedure_inputs.ml)
   applies selection, records failures and builds the verifier's program view.
   On recheck, the existing expansion map assigns each failing alternative
   to its original case, even if earlier cases expanded to nothing. A source error
   identifies the owning procedure, original zero-based case and offending
   name. An invalid PRE cannot establish vacuous success. Check missing
   posts and verifier scope metadata even on unselected contracts.
   Declare each axiomatic specification once per file. Put multiple cases
   under one header. A body can coexist with an axiom. When a body has
   its own contract, total verification uses that contract's cases.
2. **Check predicate scope before substitution.** From each PRE and POST,
   follow predicate calls transitively, even with unfolding off. Visit each
   source declaration once per traversal to handle cycles. Complete these
   checks before joining declarations, dropping facts or expanding calls.
   Keep all clauses in source order from the first file that defines the
   predicate, giving local definitions precedence. Apply the
   [header rules](#joining-predicate-declarations) before joining clauses.
   Verification also rejects duplicate axioms before case allocation.
   Require unique names across each declaration's full
   [parameter list](GIL_Syntax/Pred.ml), including inputs and outputs
   together. Calls may repeat arguments.
   In all definitions, facts and guards, reject explicit abstract locations
   and any `Expr.PVar` outside that declaration's own parameters.
   Check actual arguments in the enclosing scope. A procedure formal,
   `ret` or an outer predicate parameter cannot implicitly bind a name
   inside the callee. Otherwise [substitution](engine/general_semantics/subst.ml)
   can turn an unbound name into a fresh logical witness. Report the
   predicate and offending name as a preprocessing error in every referring
   case, following the selection rules below.
3. **Recheck after expansion.** [Preprocessing](engine/Abstraction/LogicPreprocessing.ml)
   must check each instantiated PRE clause before reduction can discard it.
   Attribute an undeclared name to the original procedure case.
   [Normalization](engine/Abstraction/Normaliser.ml) treats an explicit procedure
   input set, even an empty one, as the complete store domain. Reserve original
   logical inputs before unfolding in both partial and total verification.
   Keep each case's original inputs even when an expansion drops their last
   occurrence. Two identical expanded PREs can bind different witnesses.
   Keep fresh predicate locals separate from those inputs. Pin input
   values across simplification and check every resulting entry store against
   the formal and raw argument slots, including in direct verifier calls.
   Lemma parameters only seed the store. A local may occur in just one branch.
4. **Separate public and private matching.** [Verifier](engine/Abstraction/Verifier.ml)
   must build the public substitution from pinned inputs and the actual result.
   Resolve private sources separately from the exit store, even for a formal
   of the same name. Require presence, allowing `undefined`. Validate fresh
   targets in every original POST. Preserve private equalities for surviving
   alternatives even if simplification erases a witness. Zero alternatives
   still mean false. Keep these rules local to procedure contracts.
5. **Reuse only public facts.** Apply the following rules to direct calls
   and `Apply` in both modes and each member of a partial `par` call.
   Reject output bindings via `use_subst`.

### Joining predicate declarations

**A join must preserve every clause and every restriction on its use.**
Changing declaration order must never grant permission to fold, unfold or
duplicate a predicate. For example, an unguarded definition cannot remove
the guard on another definition of the same name.

[Linking](GIL_Syntax/Prog.ml) checks whether one header can represent all
clauses before type elaboration. Verification and bi-abduction (ACT) reject
incompatible headers with a compilation error (exit 2). The diagnostic
names the predicate and conflict and includes an available source location.
Compare parameters by position, so renaming a formal preserves its meaning.

| Field | Rule for siblings |
| --- | --- |
| Arity, input/output split, parameter types | Require agreement at every position. An omitted annotation differs from an explicit type. |
| Abstract status and guard | Require the same status and structurally equal guards after positional renaming. Absence of a guard differs from a guard of `emp`. Total verification still declines guarded and abstract folding and unfolding. |
| Author facts | Partial verification and ACT require the same set of facts after positional renaming. Total verification discards all author facts. |
| `nounfold` | Any declaration can block eager unfolding. |
| `pure` | Require every declaration to opt in. Total verification also checks every reachable clause for resources, including through aliases. |
| Internal and normalized flags | Require agreement from all declarations before skipping dependency tracking or source checks. |

[Preprocessing](engine/Abstraction/LogicPreprocessing.ml) retains clause
labels and bodies in order, renaming formals into the shared header. Source
paths and locations identify declarations for diagnostics. They do not
grant proof permissions. The [linking controls](../Gillian-JS/regressions/total-report/declaration_linking.py)
exercise local and imported declarations in both orders.

The [direct verification tests](test/total_case_tests.ml) cover two more
entry points in the regression matrix.

| Row | Required behavior |
| --- | --- |
| L11 · Direct verification and matching plans | When callers skip preprocessing, plan every clause under the same header and use that definition at runtime. For `P(x)` allowing 0 or 1, returning `x` proves neither constant in either declaration order. A plan for a single clause cannot override the join. |
| L12 · String and file parsing | Both parsers preserve the order of local declarations and of alternatives within each declaration. Joining concatenates these lists in that order. |

### JavaScript scope across POST alternatives

[JavaScript lowering](../Gillian-JS/lib/JSLogic/JSSpec.ml) must track which
original alternatives use the function's final scope chain before any
simplification. Check each case separately. A global lookup alone needs
no final scope. For a nonempty POST in a verified normal non-entry case,
the current format supports one `verify_scope` binding for the whole case.

- If every alternative needs the chain, emit the binding and check the
  private equality on every surviving alternative.
- If none needs it, omit the binding.
- If only some need it, report the case as unsupported. Never drop the
  equality, impose it on the other alternatives or publish a summary.

Treat any other case that needs a final scope check its format cannot
express as unsupported too. During verification, carry the reason to case
selection, exclude the procedure's summary and keep its body available.
For a selected case in isolation, exit 124 in either mode and include one
`unknown` row with the reason in a requested total report. Standalone
compilation must report unsupported (124). Neither path may write a weaker
JSIL or GIL contract. Keep existing validation for explicit `verify_scope`
metadata in GIL and overlays, including rejection of orphan witnesses.

The [procedure input controls](../Gillian-JS/regressions/total-report/procedure_inputs.py)
cover two diagnostic boundaries in the regression matrix.

| Row | Required behavior |
| --- | --- |
| V6 · Scope after reduction | Require the exact public scope list in every source POST. Unfolding may decompose or simplify that list. Check that the witness survives in each remaining alternative. A new raw case still needs the exact list, even if it shares a witness with a previously checked case. |
| V7 · Input names | Report the first mismatched position, counting from one, and both names. Use `<missing>` for an absent slot. For an illegal `raw_args` name or a surplus input in the body, identify that input. Retain the original zero-based case number and PRE location. |

### Static verification planning

[Verification_plan](engine/Abstraction/Verification_plan.mli) inspects linked
source after declaration and metadata checks, before unfolding. Callers supply
the mode, entry points, requested procedures and exclusions. A missing map key
means an unknown name. A bodyless axiom still has a record. A direct indexed
program can also declare a procedure with an empty command array. It retains
its source cases but supplies neither body obligations nor a total summary.
In total mode an attached contract shadows the axiom, so the axiom adds no
cases or dependencies.

Each effective contract retains its original case indices, input diagnostics
and trust decisions. Selection determines which valid checked cases to attempt.
One invalid case rules out the entire summary, even if a sibling can run.
A candidate still needs the applicable proof and call-site checks. Planning
never invokes the solver or reads report slots.

The plan tracks references from rejected PREs separately from live references.
Valid cases contribute both PRE and POST even on unselected procedures.
Bodies, lemmas, macros, bispecs and unrelated predicates also keep their
dependencies live. A predicate can occur in both transitive sets.

ROA-6857 defines and tests this plan independently. ROA-6859 will connect it
to verification. ROA-6846 owns mixed-case execution and pruning predicates
that only rejected PREs reach.

### Expression domains in procedure assertions

[Expression_domain](engine/Abstraction/Expression_domain.mli) owns operand
order, path conditions, type requirements and definedness. For AND, OR and
implication, first check the left operand and its Boolean type under the
enclosing path. The right operand needs the left side to be false for OR
and true for AND and implication. Preserve every enclosing guard.

Outside quantifier bodies and datatype case arms, the [SMT encoder](smt/smt.ml)
applies the same rule to operand requirements, including conversion of a
wrapped value to Boolean. An inactive string operation on a numeric byte
must leave the path feasible.

An untyped variable may denote a set. A list constrains its element values
when the list runs. For example, `[typeof(x)]` contains a type even if `x`
denotes a set. A skipped `[x]` leaves that set possible, while a live `[x]`
requires a non-set element. Untyped constructor fields already have the
non-set sort declared by their datatype. That restriction ends at the arm
boundary or when another binder shadows the field.

Declarations and intrinsic primitive facts keep their existing scope.
Each operand contributes its dependencies once. Converting its value must
not copy the same requirements again at every enclosing operation.
When several operands share a list repetition, each use carries the defining
equations under its own guard. A quantifier with no bindings preserves the
enclosing scope. ROA-6877 covers closing requirements inside binders and case
arms so their local names cannot escape. See the [solver controls](test/smt_guards.ml).

- `check` emits guarded obligations. [Totality](engine/Abstraction/Totality.ml)
  uses this path to retain existing solver calls and diagnostic order.
  The producer may assume a PRE premise only after checking its domain.
  An identical predicate argument remains a value.
- `prepare` also checks program reads and returns an expression for the
  current proof context. Only a proof that the entire path is unreachable
  permits skipping a read or operation. Under either quantifier, that proof
  must cover every valuation. Keep outer guards outside shadowing binders.
  Total proofs retain their existing restrictions on quantified expressions.

Both traversals check the left operand and its Boolean type first.
Literal guards and direct contradictions can short-circuit locally. A
binder resets these local facts and preserves the outer path. Keep a
symbolic requirement under its guard, including a nonzero divisor or a
list bound. Never reduce that requirement again to guess why it succeeded.

Before a potentially missing read, a concrete evaluation of a symbolic
byte offset or rejection of unsupported syntax, ask for path exclusion
if a guard might prevent execution. `is_bound` can certify availability
without reading the store. A static numeric constant uses the same byte
bounds as its literal and needs no external evaluation.
For a non-Number literal such as `1i`, check the byte read's Number
requirement first. If the context establishes only the guarded requirement,
request exclusion before rejecting the unsupported read. Never apply
`is_int` to that literal.

For `s-nth(s, i)` under a symbolic guard, first require that `s` has
string type on that path. Unless `s` is a string literal, also guard the
byte-length bound with this type condition. That keeps reduction from
converting a non-string to bytes when the path is dead. The separate
type requirement still rejects a live non-string at the original read.
When the source contains a computation or the offset requires evaluation,
ask for path exclusion before visiting either operand. A type check on a
nested read can itself force that read before the outer conversion.

### Bounded string indices in partial proofs

After checking both operand types, traversal sends a nonliteral offset
to the proof context with the source, units and current path. The context
opens binders and substitutes store values before
[Index_domain](engine/Abstraction/Index_domain.mli) chooses a proof.
The prepared read keeps its original Number expression.

For integer casts and sums or differences with integral operands, prove
each conversion and each arithmetic result lies in the inclusive range
from −2⁵³ to 2⁵³ before using its integer equivalent. A small final result
alone cannot rule out intermediate rounding. Check nonnegativity and a
strict upper bound against the byte count or UTF-16 code-unit count.
Byte reads also require a host integer offset.

For symbolic Numbers, keep the integrality and sign checks. A constant
threshold can separate the two bounds if the index lies below it and the
length reaches it. When a shortcut fails, only a failed necessary condition
can establish an invalid read. Otherwise the proof remains unresolved.
Execution and total verification retain their existing index rules.

### Evidence for guarded operations

[Proof_context](engine/Abstraction/Proof_context.mli) defines the handoff
between traversal (ROA-6867) and proof state (ROA-6869).
[Traversal tests](test/assertion_domains.ml) supply controlled responses.
[Live proof tests](test/live_proof_context_tests.ml) run the same operations
through both traversals with symbolic states. `Totality.check_domain` still
adapts its existing callbacks locally. A successful `require` supplies only
`Established`. ROA-6858 owns adoption by normalization, body assertions
and postcondition matching.

[Live_proof_context.Make](engine/Abstraction/Live_proof_context.mli)
reads the store, types and checked facts at each request. It opens each
binder with fresh arbitrary variables before substituting store values.
Outer guards keep their original bindings. A contradictory path fact can
exclude the operand immediately. For local domain reduction, the context
adds each reduced guard to a private copy of the facts, outermost first.
For example, under `d == 0i` the nonzero requirement for division reduces
to false even if the caller knows `0i < d`. The required proof then asks
whether the caller's original facts exclude the full path. Only that proof
permits omission. The temporary assumptions never enter the caller's state.

Use `evaluate` on the prepared result in the same state. It substitutes
and reduces without repeating the executable evaluator's guard queries.
The caller still checks PRE consistency and final entailment separately.
Only mandatory proofs receive the counterexample callback. Consumers can
use `with_diagnostics` to report the original location on rejection and
keep a required solver unknown on the incomplete-proof path.

For `b ==> defined(E)`, a context can establish the implication even when
it knows nothing about whether execution reaches `E`. `Established` lets
traversal continue checking under `b`. Only `Unreachable` permits traversal
to omit `E` and keep its value out of parent obligations. The context must
prove that the full path excludes every valuation, including under an
existential. Each decision belongs to its original request.

`Rejected` reports a failure at the original operation. `Unresolved`
leaves an optional check pending and blocks a required proof. Neither
outcome justifies skipping an operand. Traversal reports a rejection or
mandatory unknown through `Check_failed` with the original decision.
If exclusion reaches the root without a guarded operand to replace,
traversal raises `Unreachable_path` so the caller can handle the whole
path without inventing a value.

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

In partial verification, a direct call or `Apply` outside an `incomplete`
summary's arity goes straight to the executable body. Even a successful PRE
match on adapted arguments would describe a different call. Use the existing
recursive expansion budget for this fallback and report unsupported (124)
on exhaustion. If the path reaches the branch limit during the fallback
or after the body returns, report unsupported (124) instead of dropping
the proof obligation. A complete summary, a bodyless declaration or a parallel
member still requires the exact count. Exact calls retain the usual PRE
matching and incomplete-spec fallback.

For recursive calls, check the full vector before evaluating the variant.
Only executable formals participate in the rank. A missing argument must
report an arity mismatch even if padding it would also fail the rank check.
The [arity controls](../Gillian-JS/regressions/total-report/procedure_inputs.py)
exercise direct calls and `Apply` through summaries and real bodies.

Partial `par` uses summaries only. In `par_f`, check every member's original
argument count, summary eligibility and bindings before `build_args` or
`run_par_spec`. If any member lacks a usable summary or has mismatched
arity, report unsupported for the whole command (124). Never execute
members sequentially or use a subset. Keep `par` outside the total fragment.

[Summary matching](engine/Abstraction/PState.ml) checks PRE against these
inputs. For each feasible completion, give the caller a fresh symbolic
result shared by all occurrences of `ret` in that POST alternative. Give
parallel members separate fresh results and witnesses, even for repeated
calls to the same procedure. The caller must establish its claim for
**every** result the public facts allow.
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
- **Unbound predicate name.** With `pred P(): (x == 1i);`, the baseline
  proves POST `P()` after `x := 0i; ret := x`. Reject `x` during preprocessing
  and exclude the summary, even if the procedure declares `x` or reaches
  `P()` through `pred Q(x): P();`. Repeat in PRE and POST with a free
  name in a fact or guard. With `pred P(): emp; facts: (x == 1i);`, reject
  PRE `P()` before invoking the solver (the partial baseline exits 125
  with `--no-unfold`). Change the original declaration to
  `pred P(x): (x == 1i);` and use POST `P(ret)`. Returning `0i` must now
  fail at the postcondition check and returning `1i` must pass.
- **Duplicate predicate parameters.** With `pred P(x; x): (x == 1i);`,
  the baseline proves POST `P(ret; 1i)` for a return value of `0i` only
  with unfolding on. In both settings, reject the duplicate `x` during
  preprocessing and exclude the summary. Apply the same rule to two inputs
  or two outputs with the same name. With `pred P(x; y): (y == x);`,
  POST `P(ret; 1i)` must fail for `0i` and pass for `1i`. POST `P(ret; ret)`
  must pass for either result.
- **Abstract location.** A helper with PRE `emp` returns `1i` and promises
  `ret == _$l_x`. At the baseline both summary modes prove the caller's
  `types(ret : Obj)`. Closed entry refutes it. Require the same preprocessing
  failure and summary exclusion as for the invented input, including for
  `_$l_#x`, a PRE occurrence or a folded predicate. With a helper returning
  `$lobj`, both `ret == $lobj` and the typed witness above must support the
  caller's claim.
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
- **Parallel arguments.** In partial mode repeat both mismatches with
  `par`. Expect 124 even when only the second member has the wrong count,
  as in `par [ok := "helper"(); ret := "helper"(1i)]` for the zero-formal
  helper. The baseline proves `ret == {{ }}` here. Check that the exact
  calls with zero arguments and one explicit `undefined`, respectively,
  still prove their matching results. Expect 124 in total mode for all
  these parallel calls.
- **Invented final value.** After `x := 0i; ret := x` in a parameterless
  procedure, reject the bare claim `x == 1i`. An explicit final observation
  must prove `#w == 0i` and reject `#w == 1i`. Reject JavaScript
  `@post (ret == x)` for a private or undeclared `x`. With the scope check
  above, a function that sets `x` to zero and returns one fails.
- **Mixed JavaScript POST.** Give that function
  `@post scope(x: #value) * (ret == #value); (ret == 2)`. The baseline
  omits `verify_scope` in both JSIL and GIL. Expect unsupported in either
  order, even if `(0 == 1)` replaces `(ret == 2)`. With two local
  observations, check that both share one binding. With two result-only
  alternatives, check that neither requires one.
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
parallel calls, calls with mismatched arity, explicit abstract locations,
predicates with undeclared names or duplicate parameters and POSTs that
omit `ret` or mention reassigned formals. Recheck JavaScript cases that
mix alternatives with and without a final scope observation.
To preserve an intended final-value claim, use an explicit observation.
A bare formal would check the input.
