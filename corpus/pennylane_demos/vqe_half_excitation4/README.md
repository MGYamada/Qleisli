# Double excitation at θ = π/2

Adapted from [`circuit / DoubleExcitation`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_vqe/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

At θ = π/2, map 1100 to (1100 − 0011)/√2 and 0011 to (1100 + 0011)/√2. Fix the other fourteen labels with coefficient +1.

The [kernel](kernel.qli) orders wires as a, b, c, d, with the first wire
at weight one. The [driver](main.qli) prepares `1100` in that order
and measures all outputs in Z.

The Hartree–Fock label is the driver input. The kernel specifies the entire real two-level rotation. It excludes molecular data, energy estimation and optimization.

The [finite checks](../../authoring/finite-controls/README.md) compare
every basis column and both quadratures of each matrix entry.
[Paired fault](../../semantic_faults/excitation_reversed_angle/kernel.qli) — Reverse the rotation angle while keeping the Z probabilities.
