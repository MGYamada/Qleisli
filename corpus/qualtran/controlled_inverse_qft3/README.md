# An inverse Fourier transform under coherent control

Adapted from [`QFTTextBook`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/qft/qft_text_book.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Preserve the enable bit. For enable = 1 the two-bit transform has entry
exp(−2πi xy/4)/2 at row y, column x. For enable = 0 leave the two-bit word
unchanged.

The [kernel](kernel.qli) uses `enable, low, high` in order of
increasing weight. The [driver](main.qli) prepares `(1, 1, 0)`
in this order and measures every output in Z.

A controlled adjoint client of the two-bit textbook transform with final
reversal. The low wire has weight one inside the data word. The caller may
supply any input state. Larger transforms and approximations are excluded.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/fourier_wrong_direction/kernel.qli)

Use the forward Fourier transform on the active sector. Only phase-sensitive
probes distinguish the directions.
