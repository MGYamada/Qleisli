# Erasing the selector after loading four labels

Adapted from [`FourBitstringSuperposition_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/Superposition/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Prepare a Walsh superposition of addresses r, XOR the label P(r) into the data
and XOR the inverse label P⁻¹(data) into the address. The table in integer
order is [1, 3, 0, 2]. Clean data leave both selector bits zero for every
initial selector.

The [kernel](kernel.qli) uses `s0, s1, d0, d1` in order of
increasing weight. The [driver](main.qli) prepares `(0, 0, 0, 0)`
in this order and measures every output in Z.

Expose both selector wires instead of releasing them. Two data bits make the
map affine, so the two table lookups reduce to controlled bit flips. With
nonzero incoming data the selector can retain a residue.

The [interference tests](../../authoring/phase-and-workspace/README.md) compare
both quadratures of the full matrix, including its scalar phase.

[Paired fault](../../semantic_faults/labels_incomplete_erase/kernel.qli)

Leave the high selector bit untouched during the inverse lookup.
