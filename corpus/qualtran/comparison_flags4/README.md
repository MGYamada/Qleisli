# Equality and both strict comparison flags

Adapted from [`SingleQubitCompare`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/arithmetic/comparison.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Return a, replace b with the equality bit and XOR the two strict unsigned comparisons into less and greater. For zero targets the final three bits are one-hot.

The [kernel](kernel.qli) orders wires as a, b, less, greater, with the first wire
at weight one. The [driver](main.qli) prepares `0100` in that order
and measures all outputs in Z.

A phase-free reversible extension defines the action on nonzero targets. It uses a Toffoli in place of the upstream zero-target AND. Measurement-based cleanup and resource costs are excluded.

The [finite checks](../../authoring/finite-controls/README.md) compare
every basis column and both quadratures of each matrix entry.
[Paired fault](../../semantic_faults/compare_inherited_less/kernel.qli) — Let the incoming less flag leak into the greater result.
