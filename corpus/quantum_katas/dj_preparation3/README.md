# Deutsch–Jozsa preparation with a retained answer

Adapted from [`DJ_StatePrep_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/DeutschJozsaAlgorithm/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Apply H to both query wires and HX to the answer. The answer starts in the negative X eigenstate for a zero input. A set answer input prepares the positive eigenstate.

The [kernel](kernel.qli) orders wires as a, b, answer, with the first wire
at weight one. The [driver](main.qli) prepares `000` in that order
and measures all outputs in Z.

The static fold accepts a query width. Only width two is exercised here. The oracle and the final decision are excluded.

The [finite checks](../../authoring/finite-controls/README.md) compare
every basis column and both quadratures of each matrix entry.
[Paired fault](../../semantic_faults/dj_reversed_answer/kernel.qli) — Reverse the X and H gates on the answer.
