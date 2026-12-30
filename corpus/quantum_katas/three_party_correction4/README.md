# Order of the three-party teleportation corrections

Adapted from [`ReconstructMessageWhenThreeEntangledQubits_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/Teleportation/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Apply Z controlled by the phase outcome followed by two X corrections. Flip
the data by first XOR second and multiply by −1 when phase and the original
data bit are set. All three controls survive.

The [kernel](kernel.qli) uses `phase, first, second, data` in order of
increasing weight. The [driver](main.qli) prepares `(1, 1, 0, 1)`
in this order and measures every output in Z.

Lift the three classical branch bits to coherent controls to expose the branch
phases. The source uses classical feedback. Preparation, transmission and
measurement of those controls are excluded.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/correction_reversed_order/kernel.qli)

Move Z after the two X corrections. The final data label agrees but the sign
can change.
