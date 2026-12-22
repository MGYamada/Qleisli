# Experimental source

This directory retains attempts and experimental programs. They are not public
stdlib APIs or release-completion requirements merely because they are stored
here. Each experiment states its scope, provenance, license and actual evidence.

- [CUDA-Q simulation](cudaq/README.md) consumes only `emit-ir` output. Remove
  this experimental, untrusted tool once the [LLVQM path](https://github.com/MGYamada/Qleisli/issues/1313)
  qualifies. It carries no compatibility promise.
- [QFT attempts](qft/README.md): retained outside v0.3.0 and the current goal
  by the maintainer's explicit scope decision.
- [Instrument contracts](instrument-meaning/README.md): a bounded #46 equality
  experiment and adopted observing `apply_contract` design awaiting implementation.
- [Size-indexed families](family-induction/README.md) gives two Lean induction
  rules and checks freshly emitted Raw instances outside production dispatch.
- [Shor order finding](shor/README.md) proves probability bounds for one ideal
  trial with a fixed base in a standalone Lean project. The [English proof](shor/Shor-Order-Proof.pdf)
  accompanies the Lean source and retained [verification log](shor/results.txt).
  [Source notes](shor/Discrete-notes.md) describe the relationship to the upstream
  Shor project. The Qleisli [repository license](../LICENSE) is Apache-2.0.

Copyright 2026 Masahiko G. Yamada. SPDX-License-Identifier: Apache-2.0.
