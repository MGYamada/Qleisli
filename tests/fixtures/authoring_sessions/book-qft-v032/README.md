# Three-qubit textbook QFT, issue #1109

Codex (GPT-6) prepared this informed v0.3.x project before its first check.
The inputs were the issue's nested loop, the standard transform and gate
modules, the register examples and the agreed book plan. The numbered
snapshot is history. The live test uses the book listings.

Prediction: on label 1 the complete forward transform followed by the
standard inverse gives 1 (printed low bit first as 100). This one run
cannot establish equality. Compare the accepted three-qubit operators
exactly, including signs and wire order, and distinguish the inverse,
a missing reversal and a missing eighth turn in separate controls.

## Observations

- The source build at the baseline commit used the matching Lean 4.35.0
  checker after its build and audit. [Check](check-01.json) includes source
  processing and native acceptance. The checker path uses `$REPO` for the
  local checkout. There was no independent entry request in this run.
- [Simulation](run-01.json) returned only `100` with probability 1.
  The Apple Silicon v0.3.2 package at c194dfdaf also passed check and
  produced the same reading with its bundled checker. These observations
  do not qualify a v0.3.3 distribution.
- For the [operator test](../../../qft_hierarchy/book.rs), run
  `cargo test --locked --test qft_hierarchy book::` with the
  [source build environment](../../../../docs/src/learn/install.md#build-from-source).
  The composition hierarchy rejected the register control without bound
  basis-sector evidence. The finite test uses `lower_raw_with_kernel` to
  check the control obligations. Lean checked the textbook and standard
  bodies separately against all 64 entries of the positive Fourier matrix
  in the same ordered basis. The standard inverse, the missing reversal
  and the omitted eighth turn each failed that equation as expected.

The comparison concerns those two accepted three-qubit operators. It
does not prove preservation from source, the simulator or every width.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
