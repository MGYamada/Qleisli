# Measurement in a rotated basis

Source symbol `IsQubitA_Reference` in the [frozen QuantumKatas Measurements file](../../upstream/quantum_katas/Measurements__ReferenceImplementation.qs). The translation is distributed under the [MIT license](../../upstream/quantum_katas/LICENSE).

At `alpha = π/8`, input `A = Ry(π/4)|0⟩` returns `1` and input
`B = Ry(π/4)|1⟩` returns `0`. The kernel applies `S H T† H S†`,
which differs from `Ry(-π/4)` by a common phase. It flips the readout before
destructive Z measurement to retain the upstream Boolean polarity.

The independent oracle uses the input's Pauli expectations. The probability of
returning `1` is `(1 + (⟨X⟩ + ⟨Z⟩)/√2)/2`. Eight probes cover both promised
inputs and the six Pauli eigenstates. The shipped entry measures `|+⟩`.
The QLI specialization consumes the input and fixes the angle. The finite
simulation checks the probabilities of the two outcomes.

See the [first source and observations](../../authoring/v031-measurements/session.json).
