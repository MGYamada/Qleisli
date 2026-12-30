# One enable for two lookup outputs

Adapted from [`QROM`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/data_loading/qrom.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

On enable = 1, XOR the one-bit datasets [1, 0] and [0, 1] into low and high
respectively. On enable = 0, apply the identity. Every nonzero target value is
part of the contract.

The [kernel](kernel.qli) uses `enable, address, low, high` in order of
increasing weight. The [driver](main.qli) prepares `(1, 1, 0, 1)`
in this order and measures every output in Z.

Use one selection bit, one positive control and two one-bit targets. The two
Toffoli gates implement the data action directly. The unary iteration schedule
and resource estimates are excluded.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/qrom_partial_enable/kernel.qli)

Update the high output even when the lookup is disabled.
