# Two-bit word lookup

Adapted from [`QROM`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/data_loading/qrom.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Load word 1 for address zero and word 2 for address one by XOR into a two-bit target, low bit first.

The [kernel](kernel.qli) takes and returns `address, low, high` in that order.
The [driver](main.qli) prepares `110` and measures all outputs in Z.
The first wire is on the left and has weight one.

One binary address, one two-bit dataset and no external controls. No general table compiler or resource estimate.

The [full-entry checks](../../authoring/returned-wires/README.md) cover every
basis input and both quadratures of each coefficient.
[Paired fault](../../semantic_faults/qrom_word_overwrite/kernel.qli) — Feed the updated low target bit into the high target.
