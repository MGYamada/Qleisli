# Controlled reflection about the positive Y eigenstate

Adapted from [`ReflectionUsingPrepare`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/reflections/reflection_using_prepare.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

With control one, reflect about (|0⟩ + i|1⟩)/√2 using global factor −1, giving 2P − I for its projector P. Leave control zero unchanged.

The [kernel](kernel.qli) takes and returns `control, data` in that order.
The [driver](main.qli) prepares `10` and measures all outputs in Z.
The first wire is on the left and has weight one.

One data qubit and a positive control. The scalar on the active branch becomes a relative phase. No generic state-preparation machinery.

The [full-entry checks](../../authoring/returned-wires/README.md) cover every
basis input and both quadratures of each coefficient.
[Paired fault](../../semantic_faults/reflection_relative_sign/kernel.qli) — Negate just the active branch, leaving its output probabilities intact.
