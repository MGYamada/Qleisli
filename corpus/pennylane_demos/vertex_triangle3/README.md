# Triangle vertex-cover cost phase

Adapted from [`qaoa_layer`](https://github.com/PennyLaneAI/demos/blob/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd/demonstrations_v2/tutorial_qaoa_intro/demo.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Restrict the vertex-cover cost to the triangle (0,1), (1,2), (2,0). For spin signs z the selected cost is 3·Σedges zi·zj + 5·Σi zi. Apply exp(−iπ·cost/4) with the scalar intact.

The axes in order are `a, b, c`, starting at bit zero.
The [driver](main.qli) uses `(1, 0, 0)` in that order and returns
all wires measured in Z. The [kernel](kernel.qli) retains every owner.

This is the diagonal sublayer at γ = π/4. The fourth vertex, its edge, uniform preparation, mixer and optimization are excluded.

The [numerical oracle](../../../scripts/check_input_corpus.py) checks all
basis columns and both quadratures of every entry with `--exhaustive`.
[Paired fault](../../semantic_faults/triangle_wrong_degree/kernel.qli) — Count only one incident edge per vertex in the local field.
