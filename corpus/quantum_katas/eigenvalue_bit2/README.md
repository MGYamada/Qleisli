# One-bit phase readout on X eigenstates

Adapted from [`SingleBitPE_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/PhaseEstimation/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Use H for eigenstate preparation and X for the involution. The prepared second bit selects the X eigenvalue sign, which toggles the control exactly for the minus state.

The axes in order are `control, label`, starting at bit zero.
The [driver](main.qli) uses `(0, 1)` in that order and returns
all wires measured in Z. The [kernel](kernel.qli) retains every owner.

Retain both outputs before readout or reset. The second input labels an eigenstate before H, and the first may be nonzero.

The [numerical oracle](../../../scripts/check_input_corpus.py) checks all
basis columns and both quadratures of every entry with `--exhaustive`.
[Paired fault](../../semantic_faults/eigenvalue_missing_readout/kernel.qli) — Omit the final change of basis on the control.
