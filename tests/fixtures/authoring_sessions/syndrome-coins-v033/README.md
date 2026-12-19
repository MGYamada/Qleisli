# A variable error in a round with six helpers

This informed experiment extends the [fixed-error round](../syndrome-round-v033/README.md)
to the gate counts in [#1290](https://github.com/MGYamada/Qleisli/issues/1290).
The reporter's original Steane modules were unavailable. Both projects
ran successfully on the working branch before the recorded replay on
the baseline. They are passing controls for the budget change.

Prepare a logical one or plus and use three measured coins to choose
one of seven data qubits or no target. Two other coins select X and Z
independently. Reuse the meter position across six syndrome helpers.
Apply the indicated corrections, decode, undo the initial preparation
and test all seven bits for zero. Success has probability one for
each input in the simulation. This aggregate check covers 46 CNOTs
and 42 single-qubit register calls per source, excluding coin preparation.
It does not certify arbitrary inputs or fault tolerance.
