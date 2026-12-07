# Standalone Lean development of the discrete part of Shor's algorithm

This earlier development is based on
[MGYamada/Shor at f8be950](https://github.com/MGYamada/Shor/tree/f8be950fda55c47666432085967b95a02145c6e8).
[upstream.csv](upstream.csv) lists every theorem and lemma declaration in the
13 upstream modules by source line, including private declarations. The 173
entries measure the scope of the survey. This development reorganizes the
definitions and lemmas, so the number of ported theorems is a separate count.

The standalone project reuses postprocessing and certified results from the
earlier Shor-Factorization project. The amplitude and Fourier files that
depended on Qleisli were outside the scope of this package. A full port of the
upstream proofs remains open. See the [project README](README.md) for the
subsequent probability and normalization results.

## Verification

The project uses Lean 4.35.0 with zero external Lake dependencies. From this
directory, use either of the following commands.

```sh
lake build
bash replay.sh
```

The replay compiles all modules in a fresh temporary directory and treats
warnings as errors. [results.txt](results.txt) contains the axiom check and
replay log. The central theorem depends on `propext` and `Quot.sound`. The
numerical examples are checked by kernel reduction with `decide` or by
applying proved theorems.

## Central theorem

Under the assumptions `1 < N`, `gcd(a, N) = 1`, `N ≤ 2^n`, and
`N² ≤ Q = 2^m`, `discrete_shor` in [Shor/Discrete.lean](Shor/Discrete.lean)
proves the following jointly.

1. The least positive order `r < N` and an inverse of `a` modulo `N` exist.
2. For every `m`-bit exponent `k`, the reversible modular exponentiation
   circuit maps `(k, 1, 0, false)` to `(k, a^k mod N, 0, false)`.
3. For each `d` with `0 ≤ d < r` and `gcd(d, r) = 1`,
   `y = floor(dQ/r + 1/2)` is a valid measurement word. These words are
   pairwise distinct, and the executable continued-fraction postprocessor
   recovers `r` from each of the `φ(r)` words.
4. When `r` is even and `a^(r/2) mod N ≠ N − 1`, the existing factor extraction
   function succeeds on every good word. Both returned factors are nontrivial
   and their product is `N`.

Item 3 counts measurement words. The distribution can be nonuniform, so a
probability lower bound of `φ(r)/(16r)` requires a separate argument about
their weights. Item 4 concerns a pair of factors. Complete prime factorization
uses the separate theorem `run_sound` in
[Shor/Factorization.lean](Shor/Factorization.lean).

### Continued fractions

[Shor/Legendre.lean](Shor/Legendre.lean) works over the natural numbers. For a
reduced fraction `d/r`, it proves that the Euclidean recurrence produces
`(d, r)` if `|yr − Qd| ≤ E` and `2Er < Q`. The proof tracks the target as
an integer combination of two successive convergents. Write `s, q` for their
denominators and `n, b` for the Euclidean state. The identities are
`Q = bs + nq` and `r = us + vq`. The error bound gives `E < b`, which is
used to prove that the next coefficient `v − ⌊n/b⌋u` is nonnegative. When
that coefficient reaches zero, coprimality gives `u = 1`. The sequence of
denominators obtained by projection agrees with the existing `cfDenominators`
function.

The `postprocess` function in [Shor/Recovery.lean](Shor/Recovery.lean) can
include `0/1` as a candidate, as in the upstream GitHub version. The earlier
`measuredCandidates` used for factoring rejects `y = 0` and imposes an
upper bound. The proof handles `r = 1` separately. On the even-order factoring
path, `1 < r` and `r ≤ bound` suffice to include the required candidate.

### Gates and superpositions

`Rev` in [Shor/GateArith.lean](Shor/GateArith.lean) and
[Shor/GatePowers.lean](Shor/GatePowers.lean) has total forward and inverse
functions with both inverse laws. Each control bit is read from a register
that the current step preserves. As in the original D3 construction,
constant addition is reversible on an `n + 1`-bit register. `modAdd` uses
nine operations. The development also contains `modAdd_flag_dirty` and
`inPlaceG_dirty` for out-of-range inputs.

For arbitrary coefficients and input amplitudes, `gateProfile_eq` in
[Shor/GateShor.lean](Shor/GateShor.lean) proves that the superposition starting
with work-register state `(1, 0, false)` agrees with the exact modular
exponentiation specification. `gateFinal_eq` preserves that equality after
applying a common exponent-register transformation `F` to both sides.
`gateFinal_clean` explicitly assumes that `F` preserves the zero vector.
At this stage `F` is abstract. The concrete QFT, its unitarity, and
normalization of the Born distribution are outside this result.

## Correspondence with the upstream GitHub version

| Upstream module | Scope of this earlier standalone development |
|---|---|
| Basic | Proves permutation reversibility using `Rev` and `push`. General lemmas about complex matrices, tensor products, and norms remain to be ported. |
| ModArith | Constructs the D3 finite registers directly. The full D1/D2 API, including guarded homomorphisms and counterexamples, remains to be ported. |
| ModExp | Proves that D3 controlled modular exponentiation agrees with the orbit. The D1 identity action on out-of-range inputs is a separate specification. |
| QFT | Abstracts the QFT as a common transformation of the exponent register. Concrete proofs about the complex QFT and Hadamard matrices remain to be ported. |
| Circuit | Proves the input and output supports of the arithmetic stage. Norm preservation and the sum of probabilities for the full circuit remain to be ported. |
| Analysis | Uses `Center` to bound the sum of distances from the center over the integers. Jordan's inequality over the reals and bounds for complex exponential sums remain to be ported. |
| Probability | Counts good words separately from their actual weights. The per-word lower bound `prob_ge` remains to be ported. |
| Order | Proves rounding, Legendre's condition, least-candidate selection, and recovery over the natural numbers. |
| Reduction | Uses `raw_factor_of_order` to prove the upstream conclusion, including equality of the gcds computed from the reduced base and from the original power. |
| Main | Proves order existence and its upper bound, injectivity and cardinality of good words, and factor extraction. At this stage the success probability and the full-circuit main theorem remained open. |
| RandomBase | Establishes the reduction for a fixed base. The result that at least half the units are suitable when `N` is odd and is not a prime power remains to be ported. |
| GateArith | Reconstructs nine-operation modular addition, CMULT, in-place multiplication, modular exponentiation, and two out-of-range counterexamples. Some supporting lemmas and types differ from upstream. |
| GateShor | Proves refinement through a common exponent-register transformation and restoration of ancillary registers. The concrete probabilities and `gate_shor_order_finding` remain to be ported. |

## Requirements for a full port

- Preserving the same mathematical claims requires inner products and
  unitarity over finite complex vectors, real and complex exponential
  functions and order bounds, and a proof library for finite groups and
  number theory. The upstream statements use Mathlib types and would need
  adaptation.
- For the main theorem with `Q = 2^m`, it is possible to focus on roots of
  unity of power-of-two order and bounds on their real parts. The upstream
  `Analysis` theorems for arbitrary real angles have a wider scope.
- Proving a lower bound for a fixed base and establishing the fraction of
  successful random bases are independent tasks. Both call for separate
  proofs, without introducing external axioms.
