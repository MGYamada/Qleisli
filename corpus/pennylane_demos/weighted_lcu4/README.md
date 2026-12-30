# A 1:3 block encoding without rounded rotations

Adapted from [`lcu_circuit (first block encoding)`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_lcu_blockencoding/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

The zero-selector block is (Z on b + 3 X on both data wires)/4. For every
incoming selector the equal-selector block has the same value. Each
off-diagonal selector block is (Z on b − X on both)/4.

The [kernel](kernel.qli) uses `s0, s1, a, b` in order of
increasing weight. The [driver](main.qli) prepares `(0, 0, 0, 0)`
in this order and measures every output in Z.

The demo uses weights 0.25 and 0.75. Two uniform address bits select one sign
operation and three identical flips. This changes the selector completion
while retaining the specified block. Map the demo’s rightmost tensor factor to
b. No numerical state initializer is needed.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/lcu_shifted_address/kernel.qli)

Assign the sign operation to address 1. The zero block agrees, while
off-diagonal selector phases change.
