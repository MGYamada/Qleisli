# Parity of agreement with a fixed mask

Adapted from [`Oracle_ProductWithNegationFunction_Reference`](https://github.com/microsoft/QuantumKatas/blob/1a4740ff70ceffebde73d1434b2dedbe27643300/DeutschJozsaAlgorithm/ReferenceImplementation.qs) under MIT.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

XOR the target with the parity of positions matching the mask (1, 0). Both query bits must return unchanged.

The oracle keeps the two input bits in `Q<Bits<2>>` and returns the target separately. Only the test adapter packs the three-wire tuple.

The axes in order are `a, b, target`, starting at bit zero.
The [driver](main.qli) uses `(0, 0, 1)` in that order and returns
all wires measured in Z. The [kernel](kernel.qli) retains every owner.

One two-bit mask. There is no promise test or Deutsch–Jozsa readout.

The [numerical oracle](../../../scripts/check_input_corpus.py) checks all
basis columns and both quadratures of every entry with `--exhaustive`.
[Paired fault](../../semantic_faults/agreement_missing_negation/kernel.qli) — Use ordinary parity instead of parity of agreement.
