# Block encoding of a complex rank-one projector

Adapted from [`lcu_circuit (projector application)`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_lcu_blockencoding/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Use equal weights on I and Y. The two diagonal selector blocks are (I + Y)/2 and the off-diagonal blocks are (I − Y)/2. The zero selector block projects onto (|0⟩ + i|1⟩)/√2.

The [kernel](kernel.qli) orders wires as selector, data, with the first wire
at weight one. The [driver](main.qli) prepares `00` in that order
and measures all outputs in Z.

Specialize the demo’s general projector construction to the positive Y eigenstate and use H for preparation. Return the selector, including the complementary block. No postselection or clean return is assumed.

The [finite checks](../../authoring/finite-controls/README.md) compare
every basis column and both quadratures of each matrix entry.
[Paired fault](../../semantic_faults/projector_conjugate_y/kernel.qli) — Conjugate the projector and exchange its two eigenspaces.
