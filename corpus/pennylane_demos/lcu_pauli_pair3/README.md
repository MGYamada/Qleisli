# Block encoding with two Pauli products

Adapted from [`lcu_circuit (first block encoding)`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_lcu_blockencoding/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Block encode (I⊗Z + X⊗X)/2 with a Hadamard selector. Return both selector outcomes and both system wires.

The [kernel](kernel.qli) takes and returns `selector, first, second` in that order.
The [driver](main.qli) prepares `001` and measures all outputs in Z.
The first wire is on the left and has weight one.

Set a = b = 1/2 in the example matrix. Use H as the full preparation unitary. No numerical decomposition, postselection or guaranteed selector cleanup.

The [full-entry checks](../../authoring/returned-wires/README.md) cover every
basis input and both quadratures of each coefficient.
[Paired fault](../../semantic_faults/lcu_wrong_z_wire/kernel.qli) — Put the diagonal sign on the first system wire.
