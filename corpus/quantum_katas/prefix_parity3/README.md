# Parity with a prefix exception

Adapted from [`Oracle_HammingWithPrefix_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/DeutschJozsaAlgorithm/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

XOR the parity of two query bits and the indicator for prefix (0, 1) into the answer. Restore the negative control.

The [kernel](kernel.qli) takes and returns `first, second, answer` in that order.
The [driver](main.qli) prepares `011` and measures all outputs in Z.
The first wire is on the left and has weight one.

The prefix spans the whole query. Only the oracle is translated.

The [full-entry checks](../../authoring/returned-wires/README.md) cover every
basis input and both quadratures of each coefficient.
[Paired fault](../../semantic_faults/prefix_swapped_controls/kernel.qli) — Place the zero control on the other query bit and restore that bit.
