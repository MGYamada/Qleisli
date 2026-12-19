# Majority into an arbitrary answer bit

Adapted from [`Oracle_MajorityFunction_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/DeutschJozsaAlgorithm/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Toggle the answer iff at least two of the three query bits are set. Keep the query unchanged.

The [kernel](kernel.qli) takes and returns `a, b, c, answer` in that order.
The [driver](main.qli) prepares `1010` and measures all outputs in Z.
The first wire is on the left and has weight one.

One coherent query. No promise on the answer, measurement or majority vote across repeated shots.

The [full-entry checks](../../authoring/returned-wires/README.md) cover every
basis input and both quadratures of each coefficient.
[Paired fault](../../semantic_faults/majority_missing_pair/kernel.qli) — Drop the contribution from the first and last query bits.
