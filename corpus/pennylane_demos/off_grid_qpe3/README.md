# Reading a phase between two Fourier bins

Adapted from [`U and circuit_qpe`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_qpe/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Use a two-bit estimate and PhaseShift(3π/4). For target one the phase 3/8
falls halfway between bins 1 and 2. The target survives. A zero estimate input
yields equal peaks (2 + √2)/8 and equal tails (2 − √2)/8.

The [kernel](kernel.qli) uses `low, high, target` in order of
increasing weight. The [driver](main.qli) prepares `(0, 0, 1)`
in this order and measures every output in Z.

Replace the demo’s fifth root by an exactly expressible eighth root. The
two-bit precision deliberately leaves the phase off the grid. The unitary
includes all initial estimation bits and both eigenvectors. The driver
measures all three outputs.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/qpe_swapped_exponents/kernel.qli)

Exchange the powers on the two estimate bits without changing the Fourier
readout.
