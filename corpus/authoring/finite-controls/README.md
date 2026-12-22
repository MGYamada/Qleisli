# Six finite kernels and a missed sign

A double excitation at θ = π/2 maps `1100` to an equal superposition of
`1100` and `0011` with a minus sign on the second term. Reversing the
angle changes that sign. Both circuits return either label with probability
one half. Interference with a known reference distinguishes them.

## Translation scope

Each link gives the exact upstream symbol, finite contract, order of
the wires and paired fault. The first printed wire has weight one.
The inputs and licenses are the [frozen files](../../manifest.json)
covered by the [existing notices](../../NOTICE).

| Source | Kernel | What the fault tests |
| --- | --- | --- |
| QuantumKatas (MIT) | [Deutsch–Jozsa preparation](../../quantum_katas/dj_preparation3/README.md) | HX versus XH on the answer beside a two-bit query register |
| QuantumKatas (MIT) | [Grover iteration](../../quantum_katas/grover_iteration2/README.md) | Order of the supplied marking operation and reflection |
| Qualtran (Apache-2.0) | [Three comparison flags](../../qualtran/comparison_flags4/README.md) | Independence of the two incoming target bits |
| Qualtran (Apache-2.0) | [Signed comparison](../../qualtran/signed_control4/README.md) | A zero control and one-bit values in {0, −1} |
| PennyLane Demos (Apache-2.0) | [Complex projector](../../pennylane_demos/lcu_y_projector2/README.md) | Opposite signs of the imaginary amplitudes of the two Y eigenspaces |
| PennyLane Demos (Apache-2.0) | [Double excitation](../../pennylane_demos/vqe_half_excitation4/README.md) | The orientation of a two-level rotation inside a sixteen-dimensional space |

The Grover iteration takes an operation with `Applicable` access.
The projector needs `Controllable` access to its reflection. The
excitation uses an eight-arm `qmatch` on a three-bit register. It
unpacks the register, consumes the empty owner and restores all three
parities after the rotation.

## Reproducing the sign check

With the matching native checker selected, run the focused case from
the repository root.

```sh
python3 scripts/check_input_corpus.py target/debug/qleisli --exhaustive \
  --case pennylane_demos/vqe_half_excitation4
```

The [first run](initial-validation.json) checked every entry of the six
intended matrices. The harness uses a smaller set of interference probes
for mutations even in exhaustive mode. Its original rows for column
`x` were 0, `x` and the last row. For columns 3 and 12 this missed
both transitions between 3 and 12. The wrong angle passed all 108
probes, so the fault check failed.

The [runner](../../../scripts/check_input_corpus.py) now also tests every
occupied row when at most two amplitudes exceed the numerical tolerance.
This adds four probes to the sampled excitation test, one X and one Y
for each transition. The separate `--quick` profile keeps its fixed
selection of representative entries.

The [session](session.json) records two attempts. The
[first check](check-attempt-01.json) rejected generic `id` without
a basis argument in the inactive arms. The [second check](check-attempt-02.json)
uses a local identity on `Q<Bit>`. The checkout prefix in the diagnostics
is written as `<checkout>`.

The [focused report](validation.json) compares 1,792 numerical probes
across the six intended kernels and checks the six mutations separately.
The four standard rejection cases run separately in the representative
suite. The comparisons use tolerance `1e-11`. These are informed
translations with analytic references. They do not execute the upstream
frameworks or establish a general proof of equivalence.
