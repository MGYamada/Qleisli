# Out-of-place sum with carry

Adapted from [`OutOfPlaceAdder`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/arithmetic/addition.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

For one-bit addends XOR the ordinary two-bit sum into the low and high result wires. Return both inputs unchanged.

The [kernel](kernel.qli) takes and returns `a, b, sum, carry` in that order.
The [driver](main.qli) prepares `1100` and measures all outputs in Z.
The first wire is on the left and has weight one.

The upstream zero-output contract is extended reversibly to arbitrary targets by XOR. No allocation, measurement-based uncomputation or T-count claim.

The [full-entry checks](../../authoring/returned-wires/README.md) cover every
basis input and both quadratures of each coefficient.
[Paired fault](../../semantic_faults/adder_dirty_carry/kernel.qli) — Use the updated sum as a carry control instead of the second addend.
