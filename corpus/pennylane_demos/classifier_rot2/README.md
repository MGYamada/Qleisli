# A classifier layer with a complex relative phase

Adapted from [`layer (two-wire version)`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_variational_classifier/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Apply Rot(0, π/2, 0) and Rot(0, 0, −π/2) on the two wires, then CNOT from the first to the second. Preserve the rotation scalar.

The [kernel](kernel.qli) takes and returns `feature, target` in that order.
The [driver](main.qli) prepares `10` and measures all outputs in Z.
The first wire is on the left and has weight one.

One fixed layer. Data loading, bias, training and readout postprocessing are excluded.

The [full-entry checks](../../authoring/returned-wires/README.md) cover every
basis input and both quadratures of each coefficient.
[Paired fault](../../semantic_faults/classifier_drop_scalar/kernel.qli) — Keep the relative phase but lose the global phase of RZ.
