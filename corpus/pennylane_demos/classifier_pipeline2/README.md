# Loading two branches before an entangling classifier layer

Adapted from [`state_preparation and layer (two-wire versions)`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_variational_classifier/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Rotate the feature about Y by π/2. Apply RY(π) to the target for feature zero,
RY(π/2) for feature one. Follow with RZ(π/2) on the feature and a CNOT from
feature to target. The zero-input output probabilities on labels 0, 1, 2, 3
are 0, 1/4, 1/2, 1/4.

The [kernel](kernel.qli) uses `feature, target` in order of
increasing weight. The [driver](main.qli) prepares `(0, 0)`
in this order and measures every output in Z.

Fix the loader angles to (π/2, −π/4, π/4, −π/2, π/2). Combine each pair of
controlled rotations into its branch action. The layer uses a single nonzero
Euler angle. Data loading from a file, fitting and the classical bias are
excluded.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/classifier_missing_scalar/kernel.qli)

Replace the physical Z rotation by S alone. All probabilities agree but its
scalar is lost.
