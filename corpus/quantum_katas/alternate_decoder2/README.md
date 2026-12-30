# A signed two-wire change of basis

Adapted from [`TwoQubitStatePartTwo_Alternate`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/Measurements/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Exchange the input axes, then apply D (H ⊗ H) D with D = diag(−1, 1, 1, 1).
Every basis input has uniform output probabilities. Both diagonal signs
survive interference.

The [kernel](kernel.qli) uses `a, b` in order of
increasing weight. The [driver](main.qli) prepares `(1, 0)`
in this order and measures every output in Z.

This is the coherent part of the alternate measurement solution. The driver
measures the two wires directly and omits the host integer conversion.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/decoder_missing_output_sign/kernel.qli)

Remove only the final sign at row zero, preserving all computational-basis
probabilities.
