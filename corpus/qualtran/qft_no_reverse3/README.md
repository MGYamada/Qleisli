# Fourier transform without final swaps

Adapted from [`QFTTextBook`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/qft/qft_text_book.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

With bitsize 3 and with_reverse false, row r of column c is exp(2πi · reverse3(r) · c / 8) / √8. The first returned axis carries the last Fourier bit.

The `unswapped[n]` register client undoes the output permutation of the public standard QFT with structural axis exchanges. The tuple harness specializes it at width three. The numerical result covers that width only.

The axes in order are `lo, mid, hi`, starting at bit zero.
The [driver](main.qli) uses `(1, 0, 0)` in that order and returns
all wires measured in Z. The [kernel](kernel.qli) retains every owner.

Little-endian integer encoding on the tuple axes. Three exact controlled phases and no final wire permutation.

The [numerical oracle](../../../scripts/check_input_corpus.py) checks all
basis columns and both quadratures of every entry with `--exhaustive`.
[Paired fault](../../semantic_faults/qft_reversed_readout/kernel.qli) — Include the final bit reversal even though the selected transform omits it.
