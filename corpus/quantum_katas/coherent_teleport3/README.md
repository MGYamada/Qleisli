# Coherent teleportation with retained controls

Adapted from [`Entangle_Reference; MeasurementFreeTeleport_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/Teleportation/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Prepare the pair on Alice and Bob, then teleport the message with coherent Z followed by X. For initially zero Alice and Bob, Bob receives the input and the two controls retain a joint phase.

The axes in order are `message, alice, bob`, starting at bit zero.
The [driver](main.qli) uses `(1, 0, 0)` in that order and returns
all wires measured in Z. The [kernel](kernel.qli) retains every owner.

The oracle includes the preparation circuit on arbitrary initial pair bits. No readout, feed-forward or reset occurs inside the kernel.

The [numerical oracle](../../../scripts/check_input_corpus.py) checks all
basis columns and both quadratures of every entry with `--exhaustive`.
[Paired fault](../../semantic_faults/teleport_reversed_corrections/kernel.qli) — Reverse the two corrections, changing only the phase when both controls are set.
