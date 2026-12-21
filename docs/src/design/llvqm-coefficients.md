# Exact coefficients at the LLVQM boundary

**Coefficient descent** asks whether an operator over a larger ring has a
matrix over the chosen Qleisli ring with exactly the same entries. This
chapter proposes a test for that question at the boundary between QIRF and
LLVQM. It covers finite unitary circuits and their ordered terminal readout.
It gives no additional authority to accept a program.

The [current exporter](../reference/realization.md#experimental-llq-1-export)
writes LLQ 1 Lean source. The mathematical proposal below uses the
[original IR 1 model][ir] and its historical theorem names. The angle
examples use LLQ 1 syntax to illustrate gates beyond the exporter's vocabulary.

Consider `phase[1,3]`. The LLVQM call `applyGate .p [q] ["pi/4"]` has
the same matrix as T. The half-angle character at π/4 takes a primitive
sixteenth root of unity as its value. T needs only an eighth root.
The call `applyGate .crz [c, q] ["pi/4"]` retains the sixteenth root in its
matrix. A test on the written angle alone cannot distinguish these cases.

## The two systems of rings

Fix complex conjugation as the involution. Write D for the rationals with
power-of-two denominators. Choose the positive orientation of every root.

\\[
 \begin{aligned}
   D &= \mathbb Z[1/2], & \zeta_n &= \exp(2\pi i/n), \\
   A_n &= D[\zeta_n], & R_k &= A_{2^k}.
 \end{aligned}
\\]

For positive n dividing m, the inclusion from the n-th to the m-th stage
fixes D and sends the chosen root to the power m/n of the m-th root.
LLVQM takes the directed union over divisibility. Qleisli takes the
subsystem indexed by powers of two.

\\[
 \begin{aligned}
   R_3=A_8 &\hookrightarrow R_\infty=\varinjlim_{k\geq 3} R_k \\
   &\xrightarrow{\ \iota\ } A=\varinjlim_{(\mathbb{N}_{>0},\mid)} A_n
     \hookrightarrow \mathbb C .
 \end{aligned}
\\]

The inclusions of the dyadic stages into A agree on overlaps. The universal
property of their colimit gives a unique map ι with those restrictions.
Its composite with the inclusion into the complex numbers is the original
complex evaluation, so ι is injective. Conjugation preserves each stage,
so ι commutes with conjugation.

| Qleisli ring | QPTL model under complex evaluation | LLVQM subring |
|---|---|---|
| R₃ | `Level 2` | `Coeff.stage Coeff.eighth` |
| Rₖ for k ≥ 1 | `Level (k-1)` | `Coeff.stage` at index 2ᵏ |
| R∞ | `DyadicCyclotomic.rInfinity` | Union of the power-of-two stages in `Coeff.A` |

The index shift comes from the polynomial for `Level l`, which is
`X^(2^l) + 1`. Its chosen root has order `2^(l+1)`.
QPTL starts over D. LLVQM adjoins both 1/2 and the root over the integers.
These constructions have the same image in the complex numbers.
The legacy scalar `a + b√2 + i(c + d√2)` has coordinates
`(a, b+d, c, d-b)` in the basis of the first four powers of ζ₈.

There is no unital ring map from A to R∞. Such a map would send ζ₃ to a
root of `X² + X + 1`. Both roots have order three, whereas each element
of R∞ with absolute value one has power-of-two order. The same obstruction
at index three rules out LLVQM's full `Phase.Cyclotomic` law over R∞.
Even the named `t` gate requests that law in IR 1. The coefficient model for
the file and the smallest ring containing its matrix serve different roles.

## Choosing a model

The Lawvere theory of a program p has a morphism from n to m for each
m-tuple of terms in n variables modulo its equations. Composition substitutes
terms. A model evaluates the terms by a functor that preserves finite products.
Each closed coefficient is an arrow from 0 to 1. LLVQM constructs the gate
entries in the ring `Closed p` before choosing an assignment.

For the proposed export profile, choose the default H binding and no extra
equations. Use `baseAssignment` with `formal` and `formal_supports`.
On import, a custom binding or extra equations require an assignment for
that presentation and evidence that it agrees with the chosen coefficients.
For instance, the equations `h* = h` and `2h² = 1` allow either sign.
Qleisli needs the particular value

\\[
 h=(\zeta_8+\zeta_8^{-1})/2=1/\sqrt{2}.
\\]

LLVQM uses the group ring S = A[E]. An exponent in E is a finitely
supported rational vector indexed by strings. The empty string stands
for one radian. The other coordinates stand for named parameters.
Write [e] for the basis element at exponent e. For a rational q, the
half-angle character u and the involution satisfy

\\[
 \begin{aligned}
   u(q\pi+e) &= \exp(2\pi i q/4)[e], \\
   (c[e])^\ast &= \overline c[-e], \\
   u(a+b) &= u(a)u(b).
 \end{aligned}
\\]

The exponential here is a root of unity in A. The inclusion
`j_R : R → S` for either Qleisli ring sends x to the constant term
`ι(x)[0]`, restricting ι to R₃ when necessary. Every real parameter
assignment θ satisfies `specialize θ (j_R x) = x` under complex evaluation.

### Maps to other models

Let B be a commutative ring with involution, an inverse of two fixed by
the involution, and a half-angle character satisfying all cyclotomic laws.
The map on each stage sends ζₙ to the character at 4π/n. The cyclotomic
law makes this map well defined on the quotient by the n-th cyclotomic
polynomial. The character laws give compatibility under divisibility and
preservation of conjugation.

`Coeff.colimit` combines these maps into a unique integer-algebra map
from A to B. To prove it preserves the involution, choose a stage
containing the argument and apply the result for that stage.
The character on the other exponents extends this map to S by the
universal property of the group ring. Preservation of the selected H
coefficient requires agreement with the displayed value of h.

For the Qleisli inclusion, restrict the theory to the operations shared
by both models. These include the ring operations, the involution, 1/2,
the chosen dyadic roots up to the available level, and the specified h.
Applying `j_R` to each coordinate commutes with every term in this theory.
These component maps form a natural transformation of the restricted
models. `Exact.map_gate` and `Exact.map_circuit` require agreement on
spin for every affine angle. The restricted transformation alone does
not supply that hypothesis.

## Preserving the QIRF operator

For a matrix M with output rows and input columns, let J apply `j_R` to
every entry. This is extension of scalars on finite free modules with
chosen bases. Finite sums, products, zero, one and conjugation commute
with `j_R`. It follows that

\\[
 \begin{aligned}
   J(VU) &= J(V)J(U), \\
   J(U\otimes V) &= J(U)\otimes J(V), \\
   J(\adj{U}) &= \adj{J(U)}, \\
   J(I\oplus U) &= I\oplus J(U).
 \end{aligned}
\\]

The last identity preserves coherent control whenever the source has
controlled access. For a finite path sum, move `j_R` through the sum
over paths and the product along each path. This reduces the proof to
local gate identities and induction over the circuit. In LLVQM the
tail of a call list multiplies the first gate on the left.

Let q be an admitted QIRF operation with matrix M. Decode the exact bytes
emitted for q and evaluate the resulting program p in the selected model.
Call its matrix U. With input and output basis permutations B, the
proposed assembly obligation is

\\[
 U=B_{\mathrm{out}}J(M)B_{\mathrm{in}}^{-1}.
\\]

With clean workspace, use embeddings that include the required initial
and final workspace states and the axis order. The obligation becomes

\\[
 U E_{\mathrm{in}}=E_{\mathrm{out}} J(M).
\\]

This equation covers all input columns and excludes leakage out of the
specified output space. For dirty workspace, include the identity on
the borrowed state and preserve its correlations with external references.
Tensoring the equation with an identity preserves it. Equal widths do
not determine the [source interface](../reference/type-model.md).

For IR 1's zero input, the weight of an ordered readout r is the sum of
`conj(U[y,0]) · U[y,0]` over all basis outputs y projecting to r.
The same map preserves these weights. Equality of these weights alone
cannot detect a global phase or establish the operator equation.

For a width-indexed generator, prove the equation for every width and
prove that assembly commutes with specialization. The finite coefficient
stage may depend on the width. Emit a concrete file after specialization
subject to the representation limits. A family proof can use structural
induction without enumerating inputs or constructing dense matrices.

## Deciding descent

For a fixed interface and chosen R, a matrix U over S **descends** if
there is a matrix V over R with J(V) = U. Equivalently, every entry is in
the image of `j_R`. Choosing each preimage gives existence. Injectivity
gives uniqueness of the matrix. If U is unitary, applying injectivity to
both unitary identities proves that V is unitary too.

First apply any exact parameter bindings and collect equal exponents in
each entry. A constant matrix requires every nonzero exponent to have
zero coefficient. For example, `p theta` followed by `p -theta` passes
this test for every θ. Equality at one sampled θ cannot establish that
cancellation for an open parameter.

### A finite test for the constant terms

Choose a common cyclotomic stage for the finitely many constant entries
using `Coeff.exists_common_stage`. Enlarge its index to a multiple of
eight. Write its index as N = 2ˢm with s ≥ 3 and m odd. Then

\\[
 \boxed{A_{2^s m}\cap R_\infty=R_s.}
\\]

Set `X = ζ_(2^s)` and `Y = ζ_m`. Choose integers a and b
with `am + b·2^s = 1`. Then `ζ_N = X^a Y^b`. Reduce powers modulo their
orders and use the two monic relations `X^(2^(s-1)) = -1` and `Φ_m(Y) = 0`.
This gives the following coordinates over D.

\\[
 c=\sum_{r=0}^{2^{s-1}-1}\sum_{t=0}^{\varphi(m)-1} c_{rt}X^rY^t,
 \qquad c_{rt}\in D .
\\]

The monomials span the ring by the identity for ζ_N. Their number is
`2^(s-1) φ(m) = φ(N)`, the degree of the cyclotomic field over the
rationals. They therefore form a basis over the rationals and are
linearly independent over D. Monic reduction keeps coefficients in D.
A field membership test alone would let 1/3 pass.

If c also belongs to R∞, choose a level ℓ ≥ s with c in `R_ℓ`. At the
larger stage of index `2^ℓ m`, each basis pair `(r,t)` maps to
`(2^(ℓ-s) r,t)`. Distinct pairs stay distinct. Membership in `R_ℓ` forces
all terms with t positive to vanish at that stage, hence also at the
original stage. Conversely, terms with t = 0 belong to `R_s`.
This proves the intersection formula and gives the smaller-stage test.

| Target | Required for every nonzero coordinate |
|---|---|
| R∞ | t = 0 |
| Rₖ for 3 ≤ k ≤ s | t = 0 and `2^(s-k)` divides r |
| R₃ | t = 0 and `2^(s-3)` divides r |

For entries already in the common stage, an independent test uses
the automorphisms `ζ_N ↦ ζ_N^d` for units d modulo N. Fixing every
entry under all d congruent to 1 modulo 2ˢ tests descent to R∞.
Their fixed field is the field generated by X. The basis argument
identifies its intersection with the stage ring. Use modulus 8 in
the congruence for R₃.

### From a matrix to a candidate

Apply the test to the operator the interface exposes. A gate exposed
separately needs its own proof. Internal gates may use a larger ring if
the complete block descends. For a logical operation with workspace,
prove the embedding equation on its specified input space. Descent of
the full physical matrix would impose an extra condition on unused inputs.

The inverse on the image determines one matrix. Many QIRF programs may
realize it. A practical importer can propose a decomposition and check
the operator equation compositionally. The finite test supplies a reference
for small examples. Qleisli must independently check the candidate's
types, ownership, effects, capabilities, workspace, ordered outputs and
resource contract. Distinguish a coefficient outside the ring from a
missing proof, an unresolved model or a capacity limit.

## Phase-sensitive examples

For `phase[j,k]`, let the angle α be `2πj/2^k`. Emit the reduced rational
multiple of π. Write v for `exp(iα/2)` and w for its square.
With the control first, use the ordered basis 00, 01, 10, 11.

| Operation | Matrix |
|---|---|
| H | `h · [[1, 1], [1, −1]]` |
| T or `p pi/4` | `diag(1, ζ₈)` |
| `global_phase_eighth` or `gphase pi/4` | `ζ₈ I` |
| P(α) | `diag(1, w)` |
| Rz(α) | `diag(v⁻¹, v)` |
| CP(α) | `diag(1, 1, 1, w)` |
| CRz(α) | `diag(1, 1, v⁻¹, v)` |

For a reduced fraction j/2ᵏ with k ≥ 1, w has order 2ᵏ and v has order
2ᵏ⁺¹. P and CP use level k. Rz and CRz use level k+1.
The LLVQM definition `Exact.turn` evaluates `spin d (a+a)` directly.
It need not construct v to obtain w. At π/4 the two values are ζ₁₆
and ζ₈ respectively. The second diagonal entry of P uses only ζ₈.
`Exact.rz` uses both signs of the half angle. The global phase relating
the two one-qubit gates becomes a phase on the control under coherent
control.

\\[
 \begin{aligned}
   P(\alpha) &= vR_z(\alpha), \\
   CR_z(\alpha) &= (P(-\alpha/2)\otimes I)\cdot CP(\alpha).
 \end{aligned}
\\]

With the requisite access, the correction uses numerator −j modulo
`2^(k+1)` at level k+1 on the control. Reducing α modulo 2π before
forming its half angle can change the sign. For example, CRz(2π)
equals `Z ⊗ I`, and CRz(4π) equals the identity.

| Operator | R₃ | R∞ | Reason |
|---|---|---|---|
| H, T, CP(π/4), HTH | Yes | Yes | All entries use eighth roots and dyadic coefficients. |
| P(3π/8) | No | Yes | The second diagonal entry is a primitive sixteenth root. |
| CRz(π/4), CRx(π/4) | No | Yes | Conjugating the target by H interchanges these rotations. |
| CRz(π/4) squared | Yes | Yes | The last two entries become ζ₈⁻¹ and ζ₈. |
| P(2π/3), global phase 2π/3 | No | No | The primitive third root survives. |
| P(2π/3) P(−5π/12) | Yes | Yes | The sum of the angles is π/4. Neither factor descends to R∞. |
| `applyGate .p [q] ["1"]` | No | No | One radian has a nonzero formal exponent. If exp(i) had finite order, π would be rational. |

For an interference check, HTH has diagonal entries `(1 + ζ₈)/2`
and off-diagonal entries `(1 − ζ₈)/2`. This checks both sums and
relative signs across the two paths.

## Status and limits

This design describes a proposed correspondence. It changes no
[production acceptance rule](../reference/production-boundary.md).
The table separates available Lean results from the proofs needed for
this correspondence.

| Available results | Additional proof needed |
|---|---|
| QPTL `complexEvaluation_injective`, `complexEvaluation_range`, `scalarEvaluation_atLevel` | Identify each evaluation image with the corresponding LLVQM stage and identify their dyadic unions. |
| QPTL `fitsLevel_iff_mem`, `rInfinity_unit_iff_dyadic_turn` | Prove the mixed basis and intersection test and verify extraction of canonical sparse coordinates. |
| `LegacyR3.inclusion_evaluation` and the wide scalar evaluation lemmas | Relate successful decoding to the same stage, including sign, conjugation and representation bounds. |
| LLVQM `Coeff.colimit`, `Coeff.star_mem_stage`, `Coeff.zeta_map` | Lift preservation of the involution and prove that the constant embedding reflects equality. |
| `Closed.gate_entry`, `Module.evaluate_matrix`, `Exact.map_wire`, `pi_quarter` | Bind the assignment, H sign, dyadic phases and controlled rotations to the QIRF axes. |
| `PathSum.compile_sound`, `Exact.gate_eval_symbolic`, `Exact.specialize_circuit`, `Exact.specialize_readout` | Sum all paths, prove symbolic assembly for every input, and commute with family specialization. |
| `Module.parse_render`, `Module.parse_sound` | Connect accepted QIRF to the emitted bytes and prove the reverse check against the imported bytes. |

`PathSum.compile_sound` covers fixed path choices in the 256th-root phase
profile. A symbolic gate equality after complex specialization need not
imply equality in S. The assembly proof needs the latter before
specialization. The example matrices are algebraic test cases. They
supply no end-to-end evidence for either compiler.

Qleisli owns assembly and emission through the versioned `.llq` bytes.
LLVQM owns subsequent parsing, target lowering and hardware qualification.
The file boundary keeps LLVQM and Mathlib outside the Qleisli
constitutional verifier and preserves the projects' separate Lean
toolchains. The [LLQ 1 DSL](https://github.com/llvqm/llvqm-project/blob/ff6697d79368da4124a6c801933013730a3b4b58/docs/Guide.md)
supports reset and measurement-dependent continuations. The Qleisli
exporter requires a terminal circuit. Extending the correspondence
to feedback would require accounting for every branch and its outcomes.

`gate_reducePi` proves periodicity of the gate matrix before rounding.
`Module.lower` then substitutes a binary64 approximation of π and rounds
the angle. `Call.ofMachine_matrix` preserves the meaning of a machine
value on import. It cannot recover a symbolic π lost to rounding.
An exact target claim needs a proved encoding or decomposition.
[Exactness obligations](../reference/authority.md#exact-constitutional-obligations)
and device safety each require their own evidence.

## History

[Qleisli #1116](https://github.com/MGYamada/Qleisli/issues/1116) selects
the file boundary for v0.5.0. [LLVQM #2](https://github.com/llvqm/llvqm/pull/2)
introduces the [IR 1 presentation][ir]. This proposal uses the following
sources to identify the mathematical definitions on each side.

- Qleisli [dyadic stages][stages], [canonical membership][membership],
  [unit phases][units], [legacy coordinates][legacy], [wide arithmetic][wide]
  and [path compilation][paths].
- LLVQM [coefficient stages][coeff], [Lawvere evaluation][lawvere],
  [symbolic phases][symbolic], [gate matrices][gates], [transport][transport]
  and [numerical lowering][lowering].

[stages]: https://github.com/MGYamada/Qleisli/blob/66846f4c8c2d0b6b4c5f98b824fe58fbc8041be7/qptl/QPTL/DyadicCyclotomic.lean
[membership]: https://github.com/MGYamada/Qleisli/blob/66846f4c8c2d0b6b4c5f98b824fe58fbc8041be7/qptl/QPTL/RInfCanonical.lean
[units]: https://github.com/MGYamada/Qleisli/blob/66846f4c8c2d0b6b4c5f98b824fe58fbc8041be7/qptl/QPTL/DyadicUnitPhase.lean
[legacy]: https://github.com/MGYamada/Qleisli/blob/66846f4c8c2d0b6b4c5f98b824fe58fbc8041be7/research/rinf-scalar-denotation/LegacyR3.lean
[wide]: https://github.com/MGYamada/Qleisli/blob/66846f4c8c2d0b6b4c5f98b824fe58fbc8041be7/research/rinf-scalar-denotation/WideRuntime.lean
[paths]: https://github.com/MGYamada/Qleisli/blob/66846f4c8c2d0b6b4c5f98b824fe58fbc8041be7/lean-kernel/QleisliKernel/PathSum.lean
[ir]: https://github.com/llvqm/llvqm/blob/ee2701d0ae54494348401df8d46aa34ecf53283f4e5d865165d34e679f44c12b/docs/IR.md
[coeff]: https://github.com/llvqm/llvqm/blob/ee2701d0ae54494348401df8d46aa34ecf53283f4e5d865165d34e679f44c12b/LLVQM/IR/Coefficients.lean
[lawvere]: https://github.com/llvqm/llvqm/blob/ee2701d0ae54494348401df8d46aa34ecf53283f4e5d865165d34e679f44c12b/LLVQM/IR/Lawvere.lean
[symbolic]: https://github.com/llvqm/llvqm/blob/ee2701d0ae54494348401df8d46aa34ecf53283f4e5d865165d34e679f44c12b/LLVQM/IR/Symbolic.lean
[gates]: https://github.com/llvqm/llvqm/blob/ee2701d0ae54494348401df8d46aa34ecf53283f4e5d865165d34e679f44c12b/LLVQM/IR/Gates.lean
[transport]: https://github.com/llvqm/llvqm/blob/ee2701d0ae54494348401df8d46aa34ecf53283f4e5d865165d34e679f44c12b/LLVQM/IR/Map.lean
[lowering]: https://github.com/llvqm/llvqm/blob/ee2701d0ae54494348401df8d46aa34ecf53283f4e5d865165d34e679f44c12b/LLVQM/Lowering.lean
