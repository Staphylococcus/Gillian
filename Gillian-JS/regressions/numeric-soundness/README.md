# JavaScript numeric soundness repair

This fork repairs the demonstrated binary64 rounding false proofs. It is not yet
ready for general JavaScript certification: see the pending integration work below.
Source baseline: `3a1915d6ca74360e74ddd9cccf522e2427f1c70c`.

## What changed

- Encode GIL `NumberType` as SMT-LIB binary64, with round-to-nearest/ties-to-even
  addition, subtraction, multiplication and division, ordered comparisons, numeric
  equality, negation, absolute value and NaN classification.
- Remove real-algebra cancellation, reassociation and conversion distribution
  from floating-point simplification. Integer algebra remains separate.
- Preserve NaN and signed-zero behavior through equality simplification and
  structural expression identity. Solver caches also include the typing context.
- Decode binary64 counterexample models back into GIL numbers.
- Round integer-to-number conversion and truncate finite number-to-integer
  conversion toward zero. The previous symbolic `ToUint32Op` floor approximation
  is now unsupported; it did not implement JavaScript's modulo conversion.

The implementation uses Z3's existing floating-point theory:
https://smt-lib.org/theories-FloatingPoint.shtml.

## Validation

The source-built fork passes these controls (`patched-results.json` records hashes
and results). Negative cases must fail at their assertion or postcondition;
exceptions, timeouts, missing paths and exploration cutoffs do not pass.

| Case | Expected result |
|---|---|
| `number-rounding.js` | Accept: `2 ** 53 + 1` rounds back to `2 ** 53`. |
| `number-symbolic-monotonic.js` | Reject: `n + 1 > n` is false for an admitted input. |
| `deductive-number-monotonic.js` | Reject the same false postcondition. |
| `deductive-number-step-two.js` | Accept the valid `n + 2 > n` postcondition over that range. |
| `number-overflow-nan.js` | Accept overflow to infinity and subsequent NaN inequality. |
| `number-signed-zero.js` | Accept positive zero after adding positive zero. |
| `number-signed-zero-fail.js` | Reject the claim that equality to zero fixes its sign. |
| `heap-alias.js` | Accept an ordinary symbolic heap alias update. |

The core suite adds 484 direct solver comparisons against native binary64
arithmetic (four operators over 11 x 11 boundary-value pairs), plus symbolic
rounding, conversion, equality, simplification, cache and model-replay checks.

`baseline.json` preserves the original published-image observations. That image
is not independently attested as this source commit. An unmodified source build
of the commit above was also checked with the same OCaml 5.3 / Z3 4.13.3 toolchain:
it incorrectly accepted the deductive monotonicity claim. The patched build
rejects that claim with `Couldn't satisfy postcondition` when verifying
`--proc increment`.

## Reproduce

From the repository root, with the OCaml dependencies and Z3 available:

```sh
opam install ./gillian.opam ./gillian-js.opam --deps-only
dune build -p gillian,gillian-js
dune runtest GillianCore
GILLIAN_JS="dune exec --root $PWD -- gillian-js" \
  python3 Gillian-JS/regressions/numeric-soundness/run.py
```

The runner creates an isolated temporary directory for each case, retains logs
and writes a result manifest. `GILLIAN_JS` may also name an installed executable.
Verification cases explicitly select their named procedure; they do not validate
the bundled runtime lemmas. Every run has a 60-second process limit.

Concrete JavaScript witness:

```js
const n = 2 ** 53;
console.assert(n + 1 === n);
console.assert(!(n + 1 > n));
console.assert(n + 2 > n);
console.assert(1 / -0 === -Infinity);
```

## Symbolic Number remainder

The SMT backend implements [ECMAScript Number remainder](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-number-remainder)
for GIL `FMod`. JavaScript truncates the exact quotient toward zero. A rounded
binary64 quotient can overflow or cross an integer boundary, and IEEE
`fp.rem` chooses the nearest quotient (`7 % 4` must give 3). The encoding
uses neither division on floats nor an assumption about the operands.

Both SMT definitions handle either sign of a zero divisor by returning
NaN. Each tests both operands for finite integrality and magnitude
at most 2^53 − 1. When both pass, unsigned 53-bit remainder on the magnitudes
gives the exact result. Restoring the dividend's sign preserves negative zero.

Otherwise NaN inputs and infinite dividends give NaN. A larger divisor
magnitude, including infinity, leaves the dividend unchanged.

For finite, nonzero literal divisors other than powers of two, the encoder
uses an additional shortcut in the general path. Let `a = abs(x)` and
`b = abs(y)`. For `b ≤ a < 2b` the truncated quotient has magnitude one.
Sterbenz's lemma guarantees exact binary64 subtraction of these magnitudes,
including subnormal results. Doubling `b` is exact unless it overflows to
infinity, in which case every finite `a` satisfies the strict upper bound.
At `a = 2b` the remainder is zero. Both cases restore the dividend's sign,
so negative exact multiples produce negative zero. Symbolic divisors and
powers of two keep the original SMT definition to avoid extra solver work.

For the remaining finite inputs write each magnitude as `m × 2^(e − 1075)`.
Use exponent field 1 and no implicit leading bit for subnormals. In units of the divisor's
lowest bit the remainder is
`(mx × 2^(ex − ey)) mod my`. The exponent gap ranges from 0 to 2045.
Each of its 11 bits selects an exact integer factor. If `my` is a power of
two, a shift and mask give the same low bits even when the shift discards
high bits. The remainder fits in 53 bits. Scaling by 2^-52 and then by
2^(ey − 1023) is exact even for subnormals because the final spacing is at
least 2^-1074 and the result fits below the divisor. Finally apply the
dividend's sign.

### Reproduce

Run from the repository root. Node.js only regenerates the reference vectors.

```sh
node GillianCore/test/numeric_remainder.mjs
dune runtest GillianCore
dune build Gillian-JS/bin/gillian_js.exe
python3 Gillian-JS/regressions/numeric-soundness/remainder.py \
  _build/default/Gillian-JS/bin/gillian_js.exe
```

The native differential test checks 123 edge pairs and 128 seeded pairs
against Node.js 24.13.0 through concrete execution, constant folding,
reduction and direct SMT. It compares NaNs by classification and all other
results by bits. The frontend runner requires complete, non-vacuous reports
and checks the exact diagnostics for false contracts and the optional
`--forbid-div-by-zero` policy.

### Solver observations

One Linux run with OCaml 5.3.0 and Z3 4.13.3 gave the following costs.
Wall time includes compilation and total verification of one selected
procedure. CPU and resident memory sample the Z3 child at 10 ms intervals.
These observations set no performance thresholds.

| Contract | Wall time | Z3 CPU | Peak sampled Z3 RSS |
| --- | ---: | ---: | ---: |
| `integerTest` — arbitrary Number, both paths | 6.35 s | 6.17 s | 64 MiB |
| `negativeRemainder` — two symbolic safe integers | 2.84 s | 1.82 s | 147 MiB |
| `fractional` — nonintegral operands | 0.10 s | 0.02 s | 31 MiB |
| `zeroDivisor` — either zero sign | 0.24 s | 0.16 s | 125 MiB |

### Fractional interval regression

The `fraction` contract proves `x % 0.75 === x - 0.75` for `0.75 ≤ x < 1.5`.
The runner also requires a postcondition failure for claiming the result equals `x` and for
extending the subtraction claim to `x = 1.5`. At that endpoint the result
is zero, while subtraction gives 0.75.

Two runs per revision with OCaml 5.3.0 and Z3 4.13.3 used the same
30-second solver limit, normal logging and SMT query dumps. Times include
the full CLI invocation. All successful proofs below ended with UNSAT on
the required remainder queries.

| Contract | Before (`24e2990c`) | With the shortcut |
| --- | --- | --- |
| `fraction` | unknown, 30.14 s and 30.13 s | proved, 2.52 s and 3.11 s |
| `wrongFraction` | unproved, 4.41 s and 5.09 s | unproved, 2.95 s and 2.89 s |
| `inclusiveUpper` | unknown, 30.19 s and 30.20 s | unproved, 13.13 s and 9.86 s |
| `integerTest` | proved, 5.91 s and 11.25 s | proved, 6.45 s and 8.75 s |
| `negativeRemainder` | proved, 1.95 s and 2.93 s | proved, 2.77 s and 2.93 s |

With a 100 ms SMT budget, the required `fraction` query timed out.
Gillian returned exit 124 and verdict `unknown`, as in the earlier
`integerTest` timeout control.

### Integer remainder counterexamples

`integerWrongSign` claims `x % y >= 0` for integers `-8 ≤ x < 0` and
`1 < y ≤ 4`. The first guess satisfies the claim because JavaScript
returns negative zero. Increasing the dividend by one gives a legal
counterexample. Replay both results in Node.js with

```js
Object.is(-8 % 2, -0)  // true
-7 % 2                 // -1
```

In total verification, the numeric search considers direct remainders of
two distinct Number variables with explicit integer facts. If the first
guess gives an exact multiple and the divisor magnitude exceeds one,
the search can try one additional dividend across the whole query. It
requires safe integers for both operands and the successor, and leaves
literal bindings intact. Each attempt starts from the original facts and
types. Only a native SAT model of the complete query plus the guesses
establishes a witness. A conflict, UNSAT or unknown leaves the ordinary
fallback available.

Two runs per revision used OCaml 5.3.0, Z3 4.13.3, the same 1 s optional
and 30 s required limits, normal logging and SMT dumps. Times cover the
full CLI invocation. The baseline sometimes exhausted the required budget
in earlier testing.

| Contract | Before (`868f63c6`) | With the adjacent guess |
| --- | --- | --- |
| `integerWrongSign` | unproved, 22.17 s and 21.51 s | unproved, 0.14 s and 0.13 s |
| `integerExactMultiple` | proved, 2.20 s and 2.48 s | proved, 2.13 s and 2.40 s |
| `negativeRemainder` | proved, 2.34 s and 2.19 s | proved, 2.14 s and 2.30 s |
| `wrongSign` | unproved, 2.05 s and 1.61 s | unproved, 1.13 s and 1.68 s |

For `integerWrongSign`, the first optional query returned UNSAT and the
next returned SAT, replacing the expensive required SAT search.
`integerExactMultiple` restricts the inputs to `(-8, 2)`. Its bounds
exclude the adjacent guess. The required queries returned UNSAT, proving
both the comparison and negative zero identity. With a 100 ms limit a
required query timed out and Gillian reported `unknown` with exit 124.

In a separate native check, adding the independent Number constraint
`z % 1 == 0` to the counterexample query exhausted a 10 ms budget. Both
the adjacent guess and the required fallback returned unknown. Repeating
the check ran both again. At the normal budget, the adjacent guess gave
SAT and the repeat used the cached witness.

## Pending integration work

1. **Unrestricted verification has a regression.** Normalizing the bundled
   `ArrayOfArraysOfUInt8ArraysContentsAppend` lemma now reaches a mixed
   integer/binary64 query that Z3 4.13.3 cannot decide. The CLI fails during lemma
   preprocessing. The unmodified source succeeds at that preprocessing stage.
   The minimal query in `mixed-integer-float.smt2` reproduces `unknown` directly
   in Z3; the reported reason is incomplete arithmetic. Resolve this conversion
   integration before treating the fork as a general replacement. Explicitly
   selecting a procedure only scopes the regression tests; it does not fix this.
2. **The remaining numeric/runtime surface is not certified.** Several numeric
   operators remain unsupported, string/number conversions remain uninterpreted,
   and `NumToInt` now requires a finite concrete operand at the SMT boundary.
   Symbolic or non-finite operands fail closed until symbolic execution supplies
   a finiteness obligation and models the conversion fault.
   Bundled runtime specifications and other consumers of numeric equality need
   a broader audit. This patch does not claim complete backend soundness.
3. **General execution and termination remain separate work.** This patch changes
   Gillian's numeric machinery; it does not establish complete-fold proofs or
   production lowering correspondence.
