# Deliberate semantic counterexamples

These local mutations are **expected to compile and verify** under the
language's type/resource rules, then disagree with the independently stated
algorithm contract. They are curated semantic tests, not external translations,
failed first attempts or a fourth input source. Upstream-derived source retains
its original license and attribution; the QuantumKatas variants are MIT.

The [phase and workspace study](../authoring/phase-and-workspace/README.md)
adds twelve faults. The representative run includes an
[incomplete selector erase](labels_incomplete_erase/kernel.qli), a
[missing conditional phase](bell_control_missing_scalar/kernel.qli) and a
[misplaced term](lcu_shifted_address/kernel.qli) in a block encoding.

The [finite control study](../authoring/finite-controls/README.md) adds six
faults. Two change classical flags. Four preserve every Z distribution on
basis inputs. One of those, [reversing the excitation angle](excitation_reversed_angle/kernel.qli),
requires testing a transition between two internal rows of the matrix.

The [original manifest](manifest.json) and the `additional_semantic_faults`
list in the [intake manifest](../manifest.json) state each mutation and its
reference case. The [coherent kernels](../authoring/coherent-kernels/README.md)
add ten cases. Reversing the coherent corrections, swapping Fourier outputs
and omitting an embedding adjoint are included in the representative run.
`check_input_corpus.py` requires successful checking, then a numerical semantic
mismatch. A parse, compiler or harness failure does not count as detection.
The phase-erasure case has the same ordinary outcome probabilities; controlled
X/Y interference must distinguish it. The swapped Bell labels leave the default
00 example unchanged, requiring the complete Bell-label/reference probes.

The six simple 0.2.2 mutations omit SWAP's final CNOT, ignore Fredkin's control,
flip the wrong constant-XOR bit, complement only one bit, erase RX's scalar,
and mark the wrong phase-kickback key. Each names its finite reference contract
in the manifest. Missing RX scalar leaves ordinary Z probabilities unchanged,
so its phase-sensitive detection is required separately from the quickstart.

The six 0.2.3 mutations prepare even parity instead of odd, exchange singlet Z/X
order, invert threshold polarity, reverse constant bit order, replace RY by H,
and erase the ZZ scalar. Singlet and ZZ probability distributions remain
unchanged for all basis inputs; RY/H and the equality fault also agree on the
zero-input quickstart. Nonzero columns and complex interference are required.

The six 0.2.4 mutations change negative control to positive, reverse Bell ZX,
propagate the wrong borrow, reverse QROM target bits, erase negative RX scalar,
and use positive RY. Bell order, erased RX phase and RY sign preserve every
basis-input Z probability; full complex-entry interference must distinguish them.

The six 0.2.5 mutations erase CZ, ignore Toffoli's second control, change inclusive
comparison to strict, omit input restoration, reverse noncommuting rotations
and erase the QAOA mixer's scalar phase. The CZ and mixer changes retain every
basis-input Z probability; complete complex-entry interference detects them.
[0.2.5 replay](../validation-v0.2.5.json) checks all thirty valid-source faults.

The six 0.2.6 mutations conjugate a preparation phase, erase a graph edge,
omit the signed reflection completion (also inside a zero-control block),
reverse rotation order, and erase negative ZZ's scalar. Every mutation preserves
all basis-input Z probabilities; X/Y interference must detect their different
complex operators. [0.2.6 replay](../validation-v0.2.6.json) covers all thirty-six.

The nine 0.2.7 faults cover controlled H, selected-bit/even-label axes, carry,
comparison thresholds, constant XOR, scalar phases and QAOA operation order.
The nine 0.2.8 faults additionally exercise bit-string offsets, retained W
ancilla correlations, parity, controlled carry, restored comparator inputs,
reflection target, rotation order/sign and a missing shared-vertex QAOA edge.
[Current replay](../validation-v0.2.8.json) detects all 54 after successful
source checking. The W mutation preserves data probabilities but leaves the
explicit auxiliary correlated; no clean-release theorem is inferred.
