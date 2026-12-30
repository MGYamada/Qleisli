# A phase oracle with an exposed workspace

Adapted from [`OracleConverterImpl_Reference and Oracle_ArbitraryPattern_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/GroversAlgorithm/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

For the pattern (1, 0), multiply the input by −1 exactly when a = 1, b = 0 and
work = 0. Preserve every bit. The two initial workspace values prepare
opposite X eigenstates, so only one acquires a sign.

The [kernel](kernel.qli) uses `a, b, work` in order of
increasing weight. The [driver](main.qli) prepares `(1, 0, 0)`
in this order and measures every output in Z.

The upstream converter allocates a clean target. Returning it exposes whether
it was restored. The work = 1 sector specifies this particular reversible
extension. The surrounding search is excluded.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/kickback_unrestored_work/kernel.qli)

Omit the last bit flip when restoring the workspace, leaving the answer wire
inverted.
