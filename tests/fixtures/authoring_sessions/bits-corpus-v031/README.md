# Bits register corpus authoring

This informed translation started from the pinned QuantumKatas product oracle
and Bernstein–Vazirani reference, the current source Reference, and the existing
bounded sized corpus. The requested shape was one `Q<Bits<n>>` query owner across
the coherent calls and one ordered `Bits<n>` value after observation. The first
experiment specializes the hidden mask to a half-open interval. The independent
expectations are parity XOR, parity phase and recovery of the interval mask,
including an empty interval and a non-low-bit mask.

[First sources](attempt-01/) were frozen before the first CLI calls on checkout
`0f2fb6839b7176de641d3b078e9d2686d91b316a`. The command records retain their
original `first/` paths and raw streams. The recording times identify the
completion of each capture batch. The active corpus copies have the same bytes.

The [session](session.json) retains successful checks of all four entry points
at width three, a coherent run, and the measured result. Separate boundary
observations retain both invalid interval refusals, the width-eight structural
check, the width-32 and width-64 owner-limit refusals, and the width-zero Raw
success and forced-hierarchy refusal. The sampled width-three mask yields
ordinal six in all four seeded shots. This is informed authoring evidence.
