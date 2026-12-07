# Shor order-finding probabilities in an ordered cyclotomic ring

This project uses only Lean 4.35.0 and its bundled libraries. The algebraic
argument and its application to the real part of `R∞` are given in the
[accompanying proof](Shor-Order-Proof.pdf).

## Verification

Run the following from this directory.

```sh
lake build
bash replay.sh
```

The replay checks all source modules in an empty temporary directory, prints
their axiom dependencies, and runs a small numerical example.
[results.txt](results.txt) contains the verification log. The main theorem uses
`propext`, `Classical.choice`, and `Quot.sound`. The development uses elementary
algebra and kernel-checked proofs throughout, without real analysis, additional
axiom declarations, `sorry`, or `native_decide`.

## Results

The main theorem is `Shor.Cyclo.shor_probability` in
[Shor/Probability.lean](Shor/Probability.lean). The paper writes `Q = 2^M`.
Lean represents the positive width as `M = m + 1`. Given `N > 1`,
`gcd(a, N) = 1`, and `N² ≤ Q`, the theorem constructs the least order `r` and
the real and imaginary parts of a phase of order `2Q`. It proves that the Born
probabilities of individual measurement words are nonnegative and sum to 1.
For the probability `P` that continued-fraction postprocessing returns `r`, it
proves

- `4 r P ≥ φ(r) (1 − r/Q)²`
- `16 r P ≥ φ(r)`

The inequalities clear the denominator since `1/r` need not belong to the
dyadic cyclotomic ring.

In [Shor/FactorProbability.lean](Shor/FactorProbability.lean),
`shor_split_probability` proves that the first bound also applies to the
probability that `factorFromMeasurement` returns a factor pair when `r` is even
and `a^(r/2) mod N ≠ N − 1`. The theorem `splitBins_sound` ensures that both
returned factors are nontrivial and have product `N`. The success event is
defined solely in terms of the postprocessor's output.

The result covers one ideal trial with a fixed base. The fraction of successful
random bases, termination across repeated trials, and the probability of
complete prime factorization are separate questions.

## Assumptions and representation

- `R` is a linearly ordered commutative ring in Lean. `Tower R` requires only
  `2h = 1`, `t₀ = 0`, `tₙ₊₁² = 2 + tₙ`, and `tₙ₊₁ > 0`. The development
  derives the chord and probability bounds algebraically, without trigonometric
  assumptions.
- `fromRoots` constructs a tower from an ambient ring that supplies square roots
  of positive elements and from `1/2`. Page 2 of the proof uses the existence of
  a real closure to identify the resulting ring with the concrete subring of
  `R∞` fixed by conjugation. Existence of a real closed field is used only in
  the paper argument.
- `RealWord.lessEq` is an executable comparison on nested pairs of integers with
  power-of-two denominators. Representations may differ for the same value.
  Two words represent the same value when each is less than or equal to the
  other. `lessEq_spec` proves that the comparison agrees with the order in any
  tower.
- `probabilityWord_spec` proves that the value computed in this representation
  equals the success probability. `checkBound_ok` shows that the integer
  comparison that checks the lower bound succeeds. The reference
  implementation is expensive at large widths. The general proof proceeds
  algebraically and does not enumerate individual circuits or measurement words.

## Source guide

| Modules | What they verify |
|---|---|
| PhaseOrder, Dyadic, Radicals | Construct phases from successive positive square roots and bound chords using a midpoint identity. |
| Compare, RealOrder | Multiply recursively and determine signs in quadratic extensions. Compare values with different precisions and power-of-two denominators. |
| PhaseSum, BlockBound | Bound phase rotations and squared norms for each arithmetic progression. |
| Mass, Normalize | Sum good measurement words, establish character orthogonality by a half-turn, and prove that total mass is `Q²`. |
| Probability | Characterize equal work-register outputs, derive Born probabilities, and prove two success probability bounds. |
| FactorProbability | Define the event of returning a factor pair and prove its soundness and probability bound. |
| Certificate, OrderTests | Implement the Chebyshev recurrence in integer coordinates, connect it to the comparison function, and test it. |
| GoodBins, Legendre, Recovery, OrderBounds | Prove exact recovery of the order from good measurement words in the earlier discrete development. |

[CheckExample.lean](CheckExample.lean) runs a separate regression case and
checks `P = 1/2` for `N = 3`, `a = 2`, `r = 2`, and `Q = 16`.

[upstream.csv](upstream.csv) maps declarations in the original GitHub project.
[Discrete-notes.md](Discrete-notes.md) records the scope of the earlier discrete
development. The main theorem resolves the probability bound and normalization
questions left open in those notes. Verification covers this standalone model.
Correspondence with Qleisli's native `RInfScalar` and `.qli` implementations
remains outside its scope.
