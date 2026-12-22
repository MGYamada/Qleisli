# One Grover iteration on an arbitrary input

Adapted from [`GroverIteration_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/GroversAlgorithm/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Negate label (1,0), then reflect about the uniform vector with eigenvalue +1 on that vector and −1 on its orthogonal complement.

The [kernel](kernel.qli) orders wires as a, b, with the first wire
at weight one. The [driver](main.qli) prepares `10` in that order
and measures all outputs in Z.

The operation parameter supplies one phase oracle. The fixed two-wire instance excludes initial preparation, oracle conversion and repeated search.

The [finite checks](../../authoring/finite-controls/README.md) compare
every basis column and both quadratures of each matrix entry.
[Paired fault](../../semantic_faults/grover_reversed_iteration/kernel.qli) — Reflect before applying the oracle.
