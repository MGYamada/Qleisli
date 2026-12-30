# A conditional Bell reflection with a relative quarter turn

Adapted from [`ReflectionUsingPrepare`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/reflections/reflection_using_prepare.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

For enable = 0 apply i(I − 2|Φ+⟩⟨Φ+|) with Φ+ = (|00⟩ + |11⟩)/√2. This
exchanges 00 and 11 with coefficient −i and fixes 01 and 10 with coefficient
i. For enable = 1 apply identity.

The [kernel](kernel.qli) uses `enable, a, b` in order of
increasing weight. The [driver](main.qli) prepares `(0, 0, 0)`
in this order and measures every output in Z.

The fixed preparation creates a Bell pair. The outer control is active on zero
and the coefficient is exactly i. The inverse and a template for arbitrary
preparation circuits are excluded.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/bell_control_missing_scalar/kernel.qli)

Drop the factor i from the active branch. Every basis probability remains the
same.
