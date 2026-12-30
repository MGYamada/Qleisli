# A mixed-polarity conjunction with a phase and cleanup

Adapted from [`MultiAnd.on_classical_vals`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/mcmt/and_bloq.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Compute the conjunction of (a, NOT b, c), apply S to its flag and uncompute.
Multiply only column 5 by i. All three controls and their correlations are
retained.

The [kernel](kernel.qli) uses `a, b, c` in order of
increasing weight. The [driver](main.qli) prepares `(1, 0, 1)`
in this order and measures every output in Z.

This phase client uses the three control values [1, 0, 1]. The scoped
computation restores its flag. It specifies the action after cleanup and
excludes the upstream decomposition, intermediate junk register layout and
cost.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/multiand_wrong_polarity/kernel.qli)

Treat the middle control as positive. A different column acquires the quarter
turn.
