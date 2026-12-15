# Alternating search predicate

Adapted from [`Oracle_AlternatingBits_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/GroversAlgorithm/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

XOR the target with the predicate that the two query axes are respectively one and zero. Restore the odd axis before returning.

The oracle keeps the two input bits in `Q<Bits<2>>` and returns the target separately. Only the test adapter packs the three-wire tuple.

The axes in order are `even, odd, target`, starting at bit zero.
The [driver](main.qli) uses `(1, 0, 0)` in that order and returns
all wires measured in Z. The [kernel](kernel.qli) retains every owner.

Two query bits and an arbitrary target. This is the marking oracle alone, without search iterations.

The [numerical oracle](../../../scripts/check_input_corpus.py) checks all
basis columns and both quadratures of every entry with `--exhaustive`.
[Paired fault](../../semantic_faults/alternating_dirty_query/kernel.qli) — Leave the odd query axis complemented after marking.
