# Size-indexed family proofs

The [design note](../../docs/src/design/family-induction.md) describes the
experiment for [Issue #750](https://github.com/MGYamada/Qleisli/issues/750).
The modules build in a temporary directory, separately from the production
protocol. They cannot issue an accepted handle.

Run from the repository root with the matching CLI and built Lean kernel.

```sh
bash experimental/family-induction/run.sh target/debug/qleisli
```

CI splits the run across two jobs. `--cli target/debug/qleisli` checks the
source, emits each proposal, runs the native verifier and uses `cmp` against
the [eight QIRF2 inputs](programs/qirf-v2). `--proofs` reads those same
versioned files. The combined command above feeds
the fresh copies directly to Lean after the byte comparison. The files
contain input programs only. Changes in the emitted bytes require review
against the source and the family definition.

The hosted Lean job builds the imports of `QleisliKernel.Interference`
and `Protocol.Qirf` first. It copies the resulting library to a temporary
directory and passes that absolute path to `--proofs`. The one-thread
replay can then run alongside the full kernel build and audit, isolated
from Lake's later writes. The job requires both processes to succeed.
Local runs use the matching built kernel library by default.

* [FamilyInduction.lean](FamilyInduction.lean) proves recursion, bounded
  fold and transfer to a literal substitution. It imports only Init.
* [RegisterAction.lean](RegisterAction.lean) interprets the relevant Raw
  events on exact amplitudes. [InitZero.lean](InitZero.lean) checks a base
  and an open successor body. [FlipAll.lean](FlipAll.lean) advances a
  single invariant through extraction, six gates and reinsertion.
* [FamilyTests.lean](FamilyTests.lean) tests mutations, inverted and empty
  ranges, matrix equality and exhaustion of the ordinary work budget.
* [CheckProposals.lean](CheckProposals.lean) decodes CLI output, transfers
  each universal theorem to an exact substitution and tests the independent
  matrix. It distinguishes `Bit` from `Bits<1>` at equal width.
  [FamilyAudit.lean](FamilyAudit.lean) inspects compiled declarations before
  replay with `leanchecker`.
* [SurfaceFixture.lean](SurfaceFixture.lean) fixes the independent Pauli
  rows and the ordered Raw checks. [SurfaceCircuit.lean](SurfaceCircuit.lean)
  derives each local readout. [SurfaceSpace.lean](SurfaceSpace.lean)
  composes them on shared data and an arbitrary external reference.
* [SurfaceTime.lean](SurfaceTime.lean) proves the fixed-carry invariant.
  [SurfacePublic.lean](SurfacePublic.lean) sums the private histories
  and transfers the instrument to a literal substitution for any number
  of rounds. [SurfaceProof.lean](SurfaceProof.lean) tests that binding.
* [SurfaceWitness.lean](SurfaceWitness.lean) proves the nonzero first
  syndrome of an encoded input. [SurfaceLogical.lean](SurfaceLogical.lean)
  lifts arbitrary logical matrices to the data axes.
  [SurfaceMutations.lean](SurfaceMutations.lean) detects logical X, logical Z
  and forgotten logical Z measurement, including the reference witness.

## Source study

[The two source declarations](programs/main.qli) are the first unchanged
attempt in an informed Codex study using the issue, existing standard library
and compiler examples. The first source SHA-256 is
`8286cf9f1f439ec6a9f0a2bf94cc09b318bab23157b585dce0d685d38008eee6`.
The Raw source checks at widths 0, 1, 2 and 3 for each entry reported
`outcome = ok`, empty diagnostics, no external request and no source
preservation proof. The emitted programs revealed that `empty()` keeps a
zero-width owner and `x` expands to H, four T gates and H. The proofs
follow those operations. The altered programs in the tests are deliberate
counterexamples. The study provides no authoring benchmark or general
source-lowering theorem.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
