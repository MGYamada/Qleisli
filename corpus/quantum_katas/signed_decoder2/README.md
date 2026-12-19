# Decoding four signed superpositions

Adapted from [`TwoQubitStatePartTwo_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/Measurements/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Decode the four states with one positive and three negative amplitudes. Coherently complement both readout bits and put the low label bit first.

The [kernel](kernel.qli) takes and returns `low, high` in that order.
The [driver](main.qli) prepares `10` and measures all outputs in Z.
The first wire is on the left and has weight one.

The driver measures the two outputs directly. The kernel retains the signs of the reference basis change and omits the classical conversion to an integer.

The [full-entry checks](../../authoring/returned-wires/README.md) cover every
basis input and both quadratures of each coefficient.
[Paired fault](../../semantic_faults/decoder_reversed_label/kernel.qli) — Exchange the two decoded bits. The Z probabilities on every basis input are unchanged.
