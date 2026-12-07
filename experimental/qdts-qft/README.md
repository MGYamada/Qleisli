# A Nat-indexed QFT experiment

This is a proof-only study for #884 and #888 on the v0.3.1 implementation.
The family has one ordered register at both ends.

```lean
def qft : (n : Nat) → QRIF n := (decode canonical).instantiate
theorem exact_fourier (n : Nat) : Verify n (qft n)
```

Here `QRIF n` is the narrow triangular circuit projection in
[Circuit.lean](Circuit.lean). It stands in for the indexed fiber discussed as
QIRF in #884. Its constructors force one H on the high wire, a row of positive
controlled rotations with bounded lower targets and exponents, then a child
on the remaining low wires. A single final permutation closes the body.
The zero-wire identity is internal. The [standard declaration](../../stdlib/src/transform.qli)
requires positive width. No new source syntax or public operation is introduced.

## What Lean proves

[Family.lean](Family.lean) uses ordinary Nat induction over the dependent
function. A library supplies an invariant, initialization, a step over an
abstract child, and an implication to the contract. The Lean type checker
checks these proofs. The Boolean `checkFamily` compares a proposed finite
plan and contract to that typed evidence. It cannot discover a proof or
validate arbitrary serialized recursion. `checkAt_sound` additionally binds
the supplied projection by equality. Neither function issues a handle.

[Fourier.lean](Fourier.lean) uses the following invariant. If the H choices
are read in time order as a little-endian number y and the input is x, the
unreduced path numerator t satisfies

```math
xy = t + 2^n k, \quad k \in \mathbb{N}.
```

At width n+1 write x = a + 2^n b and y = c + 2d. The ascending gradient
accumulates a, the H sign contributes 2^n b, and the whole row contributes
c x. The child on a and d contributes twice its numerator. The dropped
multiple of the new period has quotient k + b d. The H count increases by
one. This single step works without expanding the child. `swaps_axes`
proves the source loop's disjoint transpositions implement the reversal
from QftGraph. `unique_history` and `run_congr` establish uniqueness on the
used bits and independence of external padding.

[Meaning.lean](Meaning.lean) independently multiplies literal H entries
and controlled phase factors. `product_eq` relates them to the integer
interpreter, using RInfScalar's level alignment. `path_coefficient` connects
the product to the requested output. For all n and all basis labels,
`fourier_entry` proves

```math
\langle y|F_n|x\rangle =
\frac{\exp(2\pi i\,xy/2^n)}{\sqrt{2^n}}.
```

`coefficient_mem` proves membership in QPTL's unbounded dyadic cyclotomic
subalgebra of the complex numbers, including the H factor.
`adjoint_entry` derives the negative phase by conjugate transpose. It
does not verify a lowered inverse or grant inverse access. Only this
proof-side module imports QPTL/Mathlib. No dense operators, basis enumeration
or expanded products of sparse scalars are used by the family proof.

## Replay

Use Lean 4.35.0, Rust 1.99.1 and Python 3.11+ on Linux. From the repository
root, populate the official cache on a cold checkout, then run the trial.

```sh
(cd qptl && python3 ../scripts/fetch_mathlib.py QPTL)
CARGO_PROFILE_DEV_DEBUG=0 bash experimental/qdts-qft/run.sh
```

The script builds and audits the native checker, compiles the proof files
with warnings as errors, and replays the six compiled trial modules with
`leanchecker`. It regenerates the intermediate graphs and Lean literals in
a temporary directory. Printed theorem dependencies are confined to Lean's
standard propext, Classical.choice and Quot.sound.

[emit.rs](emit.rs) compiles the existing [ordinary client](../../tests/fixtures/authoring_sessions/qft-phase-gradient-v031/attempt-06/forward.qli)
through the real frontend, specialization, sparse elaboration and hierarchy
lowering. It requires a fresh native R-infinity check and byte equality to
the pure graph. [project.py](project.py) follows the implementation root,
tensor partitions, control polarity, permutations, take/put positions, H
leaves and phase parameters. It emits concrete Lean literals. For each one
Lean proves equality to the family projection and obtains the indexed
contract. It also checks Qft.matchCompiledCircuit via PathSum on those gates
and axes. The older literal template visits each diagonal row in the opposite
order, so this comparison uses normalized symbolic paths.

The Python traversal is **unproved**. These results concern its output.
The native check has its existing scope. Neither result establishes a
source-preservation theorem, a checked symbolic source-to-family translation,
or an all-width theorem on the compiler's complete graph.

## Observations on Linux x86-64

| n | Native graph bytes | H | Controlled phases | Projection and bounded symbolic check |
|---:|---:|---:|---:|---|
| 1 | 11,683 | 1 | 0 | pass |
| 2 | 52,962 | 2 | 1 | pass |
| 3 | 84,098 | 3 | 3 | pass |
| 4 | 141,537 | 4 | 6 | pass |
| 5 | 188,986 | 5 | 10 | pass |

[Tests.lean](Tests.lean) changes a width-three eighth turn into a quarter
turn and omits the width-two reversal. Both checks reject both mutations.
Each changes the entry at x = y = 1. Cross-width and wrong-plan/contract
replays fail. An H-only plan reuses the rule for a structural word property.

`width2048` and `fourier2048` apply the two universal theorems directly.
[Large.lean](Large.lean) separately materializes the Lean projection.
It visits 2,048 H gates, 2,096,128 controlled phases and 2,048 output axes.
The largest denominator exponent is 2,048. A single warm run took 1,379 ms
inside the Lean VM for generation and counting. The six trial .olean files
totalled 2,582,096 bytes, including 278,936 for Fourier and 568,888 for
Meaning. These sizes exclude imported dependencies. This is a structural benchmark
of the Lean generator only. It makes no 2,048-wire frontend, native
acceptance, simulation or device claim.

The plan and the number of outer induction cases have constant size.
Materializing the gate list takes Θ(n²) records and work in a unit-cost
index model. The output permutation takes Θ(n). Integer bit costs and
elaboration time are separate. The script prints timings and compiled
module sizes, which include definitions and metadata.

## Implications for #884 and #888

- **#884** Keep the dependent section simple. Separate the recursive body
  from the single output permutation. Reversing every recursive child
  changes the circuit. A production implementation needs a checked mapping
  from the two static folds to the same #382 Core family with ordered
  interfaces, source and provider identities, ownership and effects.
- **#888** Permit a stronger carry invariant with a checked exit. Keep local
  phase arithmetic and the path-to-entry proof in the library. Replace the
  experimental graph projection with a proved or independently checked
  transformation on the actual decoded graph. A plan tag alone cannot
  certify those bytes. Keep bounded scalar refusals separate from the
  unbounded theorem.

The experiment adds no production acceptance, governance, release gate or
new QS, PR, RS or EXACT guarantee. Reference adequacy remains subject to
human review. No full release or cross-platform validation was attempted.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
