# Overlap of features on opposite axes

Adapted from [`kernel`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_kernel_based_training/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Compose the X-angle embedding of (π/2, 0) with the adjoint embedding of (0, π/2). The first wire rotates by +π/2 and the second by −π/2. The all-zero input has return probability 1/4.

The axes in order are `a, b`, starting at bit zero.
The [driver](main.qli) uses `(0, 0)` in that order and returns
all wires measured in Z. The [kernel](kernel.qli) retains every owner.

Retain the full unitary before projector measurement. Two angles per vector, with no kernel matrix or training.

The [numerical oracle](../../../scripts/check_input_corpus.py) checks all
basis columns and both quadratures of every entry with `--exhaustive`.
[Paired fault](../../semantic_faults/overlap_missing_adjoint/kernel.qli) — Rotate both axes forward. The all-zero return probability cannot expose this sign error.
