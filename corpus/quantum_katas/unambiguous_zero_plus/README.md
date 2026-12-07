# Unambiguous discrimination of zero and plus

Source symbol `IsQubitPlusZeroOrInconclusiveSimpleUSD_Reference` in the
[frozen QuantumKatas Measurements file](../../upstream/quantum_katas/Measurements__ReferenceImplementation.qs). The translation is distributed under the [MIT license](../../upstream/quantum_katas/LICENSE).

The kernel consumes one input qubit. A fair coin from a fresh measured `|+⟩`
selects one of two bases. X measurement identifies `|0⟩` on the minus outcome.
Z measurement identifies `|+⟩` on the one outcome. Either other result is
inconclusive. Each promised input is identified with probability `1/4` and
has zero probability of the wrong identification.

Output bits are `(conclusive, guess_plus)`. The strings `10`, `11`, and `00`
encode the upstream results `0`, `1`, and `-1`. The outcome probabilities for
arbitrary inputs are `(1 - ⟨X⟩)/4` for `10` and `(1 - ⟨Z⟩)/4` for `11`, with
the remainder assigned to `00`. The six Pauli eigenstates exercise this oracle,
including both promised inputs. The shipped entry identifies `|+⟩`.

See the [first source and observations](../../authoring/v031-measurements/session.json).
