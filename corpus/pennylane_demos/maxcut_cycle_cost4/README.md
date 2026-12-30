# The cost of a four-cycle as a coherent phase

Adapted from [`U_C`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_qaoa_maxcut/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

At γ = π/4 apply exp(−iπ Σ ZⱼZₖ/8) on the four cycle edges. A cut of size 0, 2
or 4 gives coefficient −i, +1 or +i. Every computational label is fixed.

The [kernel](kernel.qli) uses `a, b, c, d` in order of
increasing weight. The [driver](main.qli) prepares `(1, 0, 1, 0)`
in this order and measures every output in Z.

Use the four original edges (0,1), (0,3), (1,2), (2,3). Each parity phase is T
with a scalar exp(−iπ/8). Combining the four scalars gives −i. This cost
operator excludes the mixer, sampling and classical optimization.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/cycle_skipped_edge/kernel.qli)

Omit the edge between the first and last wires. The cut phase changes while
every basis label remains fixed.
