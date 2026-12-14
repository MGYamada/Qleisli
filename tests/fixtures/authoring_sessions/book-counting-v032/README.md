# Counting and amplitude readout in the Intermediate lessons

Codex (GPT-6) used the agreed lesson sequence, the Beginner search,
the phase-estimation and Grover examples, the Shor readout and the
finite amplitude fixtures. This is an informed local authoring record.
The recorded source build uses the matching Lean 4.35.0 checker.
The transcripts use `$REPO` for the absolute checkout path.

## First circuits

- [Count two marked pairs](attempt-01/count/main.qli) with a controlled
  Grover step and its square. The [check](count-check-01.json) passed.
  The [simulation](count-run-01.json) gave the expected two readings
  `10` and `11`, with probability one half each.
- [Read an eighth-turn preparation](attempt-01/estimate/main.qli)
  with three controls. The [check](estimate-check-01.json) passed.
  The [simulation](estimate-run-01.json) gave the expected peaks at
  `100` and `111`. The transcript retains the numerical roundoff.

## Intermediate project and repair

Copying the meter before defining the step in the first direct experiment
caused a [missing import](direct-check-02.json). Attempt 02 reproduces
that first refusal with the same three files, including the unused meter.
Attempt 03 delays copying the meter until its import exists.
The [direct check](direct-check-03.json) then passed and the
[measurement](direct-run-03.json) gave the predicted probability
of about 0.1464 for 1.

The [live tests](../../../qft_hierarchy/counting.rs) assemble the book
listings separately. They compare bounded simulations, including a
complemented predicate and a selected one-step branch. These observations
do not prove source preservation or general algorithm correctness.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
