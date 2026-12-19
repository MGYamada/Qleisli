# Two rounds of a one-edge MaxCut circuit

Adapted from [`circuit, U_C, U_B`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_qaoa_maxcut/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Apply Hadamards once, then repeat the one-edge cost and two-wire mixer twice at γ = π/2 and β = π/4. Keep all scalar phases.

The [kernel](kernel.qli) takes and returns `left, right` in that order.
The [driver](main.qli) prepares `00` and measures all outputs in Z.
The first wire is on the left and has weight one.

Reduce the four-vertex graph to edge (0,1). Fix both layers and measure in Z without sampled training or parameter updates.

The [full-entry checks](../../authoring/returned-wires/README.md) cover every
basis input and both quadratures of each coefficient.
[Paired fault](../../semantic_faults/maxcut_missing_round/kernel.qli) — Apply the shared layer only once.
