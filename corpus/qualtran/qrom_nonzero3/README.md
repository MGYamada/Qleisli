# A one-bit read-only table with repeated words

Adapted from [`QROM`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/data_loading/qrom.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

At address lo + 2·hi, XOR the entry of [0, 1, 1, 1] into an arbitrary target. Read the low bit first and return both address axes.

The oracle keeps the two input bits in `Q<Bits<2>>` and returns the target separately. Only the test adapter packs the three-wire tuple.

The axes in order are `lo, hi, target`, starting at bit zero.
The [driver](main.qli) uses `(0, 1, 1)` in that order and returns
all wires measured in Z. The [kernel](kernel.qli) retains every owner.

The repeated words permit a Boolean implementation of the table. No general lookup synthesis or extra scratch register.

The [numerical oracle](../../../scripts/check_input_corpus.py) checks all
basis columns and both quadratures of every entry with `--exhaustive`.
[Paired fault](../../semantic_faults/qrom_complemented_table/kernel.qli) — Invert the table output for every address.
