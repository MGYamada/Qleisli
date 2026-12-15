# Two-feature conditional preparation

Adapted from [`state_preparation`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_variational_classifier/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Specialize the two-wire RY loader to angles (π/2, −π/2, π/2, 0, 0). After RY(π/2) on the first wire the second sees identity on branch zero and RY(π) on branch one.

The axes in order are `a, b`, starting at bit zero.
The [driver](main.qli) uses `(0, 0)` in that order and returns
all wires measured in Z. The [kernel](kernel.qli) retains every owner.

The last two rotations are zero, so their conjugated block cancels. Fixed angles only, without training or a data set.

The [numerical oracle](../../../scripts/check_input_corpus.py) checks all
basis columns and both quadratures of every entry with `--exhaustive`.
[Paired fault](../../semantic_faults/loader_reversed_rotation/kernel.qli) — Use a positive rotation in place of the negative middle rotation.
