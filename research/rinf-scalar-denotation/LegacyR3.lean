/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import CanonicalRuntime

/-! The legacy four-dyadic representation of R₃ and its exact finite-level inclusion. -/
namespace RInfScalarDenotation.LegacyR3

set_option autoImplicit false
noncomputable section

open QPTL.DyadicCyclotomic
open QleisliKernel.RInfScalar (Scalar LegacyCoordinates checkedFromLegacy checkedFromLegacy_canonical checkedToLegacy checkedAdd checkedMul checkedConj)

local notation "D" => dyadicRationals

/-- The legacy coordinates in `a, b, c, d` order for `a + b√2 + i(c + d√2)`. -/
abbrev Coordinates := Fin 4 → D

private def half : D := coefficient 1 1

private theorem half_double (value : D) : half * (value + value) = value := by
  have halfTwo : (2 : D) * half = 1 := by
    apply Subtype.ext
    change (2 : ℚ) * (1 / 2 ^ (1 : Nat)) = 1
    norm_num
  calc
    half * (value + value) = (2 * half) * value := by ring
    _ = value := by rw [halfTwo, one_mul]

private def toBasisCoordinates (legacy : Coordinates) : Fin 4 → D :=
  ![legacy 0, legacy 1 + legacy 3, legacy 2, legacy 3 - legacy 1]

private def fromBasisCoordinates (basis : Fin 4 → D) : Coordinates :=
  ![basis 0, half * (basis 1 - basis 3), basis 2, half * (basis 1 + basis 3)]

/-- The exact change from legacy coordinates to powers `1, ζ₈, ζ₈², ζ₈³`. -/
def coordinateEquiv : Coordinates ≃ₗ[D] (Fin 4 → D) where
  toFun := toBasisCoordinates
  invFun := fromBasisCoordinates
  left_inv := by
    intro legacy
    funext index
    fin_cases index <;> simp [toBasisCoordinates, fromBasisCoordinates]
    · rw [show legacy 1 + legacy 3 - (legacy 3 - legacy 1) = legacy 1 + legacy 1 by ring, half_double]
    · rw [show legacy 1 + legacy 3 + (legacy 3 - legacy 1) = legacy 3 + legacy 3 by ring, half_double]
  right_inv := by
    intro basis
    funext index
    fin_cases index <;> simp [toBasisCoordinates, fromBasisCoordinates]
    · rw [← mul_add, show basis 1 - basis 3 + (basis 1 + basis 3) = basis 1 + basis 1 by ring, half_double]
    · rw [← mul_sub, show basis 1 + basis 3 - (basis 1 - basis 3) = basis 3 + basis 3 by ring, half_double]
  map_add' := by
    intro left right
    funext index
    fin_cases index <;> simp [toBasisCoordinates] <;> ring
  map_smul' := by
    intro scalar legacy
    funext index
    fin_cases index <;> simp [toBasisCoordinates, smul_eq_mul, mul_add, mul_sub]

/-- Interpret the four changed coordinates in the quotient with polynomial `X⁴ + 1`. -/
def bridge : Coordinates ≃ₗ[D] Level 2 :=
  coordinateEquiv.trans (levelBasis 2).equivFun.symm

/-- The exact legacy evaluator of `a + b√2 + i(c + d√2)`. -/
def evaluation (legacy : Coordinates) : ℂ :=
  coefficientToComplex (legacy 0) + coefficientToComplex (legacy 1) * Real.sqrt 2 +
    Complex.I * (coefficientToComplex (legacy 2) + coefficientToComplex (legacy 3) * Real.sqrt 2)

private theorem levelCoefficient_evaluation (value : D) :
    complexEvaluation 2 (algebraMap D (Level 2) value) = coefficientToComplex value := by
  rw [AdjoinRoot.algebraMap_eq]
  simp [complexEvaluation]

private theorem basisCoordinates_evaluation (values : Fin 4 → D) :
    complexEvaluation 2 ((levelBasis 2).equivFun.symm values) =
      ∑ index : Fin 4, coefficientToComplex (values index) * complexRoot 2 ^ index.val := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [Algebra.smul_def, map_mul, levelCoefficient_evaluation, complexEvaluation_basis]

private theorem eighthRoot_angle : complexRoot 2 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  unfold complexRoot
  congr 1
  norm_num
  ring

private theorem eighthRoot_evaluation :
    complexRoot 2 = ((Real.sqrt 2 : ℝ) : ℂ) / 2 * (1 + Complex.I) := by
  rw [eighthRoot_angle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.ofReal_div]
  norm_num
  ring

private theorem eighthRoot_squared : complexRoot 2 ^ 2 = Complex.I := by
  rw [eighthRoot_angle, ← Complex.exp_nat_mul]
  rw [show (2 : ℕ) * ((Real.pi / 4 : ℝ) * Complex.I) =
    (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

private theorem eighthRoot_difference :
    complexRoot 2 - complexRoot 2 ^ 3 = (Real.sqrt 2 : ℝ) := by
  rw [pow_succ, eighthRoot_squared, eighthRoot_evaluation]
  linear_combination -(↑(Real.sqrt 2) / 2) * Complex.I_sq

private theorem eighthRoot_sum :
    complexRoot 2 + complexRoot 2 ^ 3 = Complex.I * (Real.sqrt 2 : ℝ) := by
  rw [← eighthRoot_difference, pow_succ, eighthRoot_squared]
  linear_combination (complexRoot 2) * Complex.I_sq

/-- Evaluation after the change of basis equals the original legacy complex value. -/
theorem bridge_evaluation (legacy : Coordinates) :
    complexEvaluation 2 (bridge legacy) = evaluation legacy := by
  change complexEvaluation 2 ((levelBasis 2).equivFun.symm (toBasisCoordinates legacy)) = _
  rw [basisCoordinates_evaluation]
  simp [Fin.sum_univ_four, toBasisCoordinates, evaluation, eighthRoot_squared]
  have rootSum := eighthRoot_sum
  rw [← eighthRoot_difference] at rootSum ⊢
  linear_combination (coefficientToComplex (legacy 3)) * rootSum

/-- Embed the four executable dyadics in the unbounded legacy model. -/
def ofExecutableCoordinates (value : LegacyCoordinates) : Coordinates :=
  ![coefficient value.a.numerator value.a.exponent, coefficient value.b.numerator value.b.exponent,
    coefficient value.c.numerator value.c.exponent, coefficient value.d.numerator value.d.exponent]

private theorem legacyBasisEvaluation_agrees (legacy : LegacyCoordinates) :
    legacyBasisEvaluation legacy = evaluation (ofExecutableCoordinates legacy) := by
  rw [← bridge_evaluation]
  change _ = complexEvaluation 2 ((levelBasis 2).equivFun.symm
    (toBasisCoordinates (ofExecutableCoordinates legacy)))
  rw [basisCoordinates_evaluation]
  simp [Fin.sum_univ_four, toBasisCoordinates, ofExecutableCoordinates, legacyBasisEvaluation,
    coefficientEvaluation]

/-- The executable forward conversion commutes with the proved legacy evaluator. -/
theorem checkedFromLegacy_evaluation (legacy : LegacyCoordinates) (result : Scalar)
    (computed : checkedFromLegacy legacy = .ok result) :
    RInfScalarDenotation.evaluation result = evaluation (ofExecutableCoordinates legacy) :=
  (checkedFromLegacy_basis_evaluation legacy result computed).trans (legacyBasisEvaluation_agrees legacy)

/-- The executable inverse conversion commutes with the proved legacy evaluator. -/
theorem checkedToLegacy_evaluation (scalar : Scalar) (result : LegacyCoordinates)
    (canonical : scalar.Canonical) (computed : checkedToLegacy scalar = .ok (some result)) :
    RInfScalarDenotation.evaluation scalar = evaluation (ofExecutableCoordinates result) :=
  (checkedToLegacy_basis_evaluation scalar result canonical computed).trans (legacyBasisEvaluation_agrees result)

theorem evaluation_injective : Function.Injective evaluation := by
  intro left right equal
  apply bridge.injective
  apply complexEvaluation_injective 2
  simpa only [bridge_evaluation] using equal

/-- Both successful executable conversions recover all four original dyadic values. -/
theorem checkedLegacy_roundtrip (legacy recovered : LegacyCoordinates) (scalar : Scalar)
    (forward : checkedFromLegacy legacy = .ok scalar)
    (backward : checkedToLegacy scalar = .ok (some recovered)) :
    ofExecutableCoordinates recovered = ofExecutableCoordinates legacy := by
  apply evaluation_injective
  rw [← checkedToLegacy_evaluation scalar recovered (checkedFromLegacy_canonical legacy scalar forward).1 backward,
    checkedFromLegacy_evaluation legacy scalar forward]

/-- The successful reverse round trip restores the original canonical sparse coordinates. -/
theorem checkedLegacy_sparse_roundtrip (input output : Scalar) (legacy : LegacyCoordinates)
    (canonical : input.Canonical) (backward : checkedToLegacy input = .ok (some legacy))
    (forward : checkedFromLegacy legacy = .ok output) : output.terms = input.terms := by
  apply (evaluation_eq_iff_terms output input (checkedFromLegacy_canonical legacy output forward).1 canonical).mp
  rw [checkedFromLegacy_evaluation legacy output forward, ← checkedToLegacy_evaluation input legacy canonical backward]

private theorem levelTwo_mem_rInfinity (value : Level 2) : complexEvaluation 2 value ∈ rInfinity := by
  have inRange := RingHom.mem_range_self (complexEvaluation 2) value
  rw [complexEvaluation_range] at inRange
  have included : Subring.closure (Set.range coefficientToComplex ∪ {complexRoot 2}) ≤
      rInfinity.toSubring := by
    apply Subring.closure_le.mpr
    intro generator member
    rcases member with ⟨scalar, rfl⟩ | root
    · exact rInfinity.algebraMap_mem scalar
    · obtain rfl := Set.mem_singleton_iff.mp root
      exact Algebra.subset_adjoin (Set.mem_range_self 2)
  exact included inRange

/-- Include the finite level in R∞ through the fixed complex embedding. -/
def includeB3 : Level 2 →+* rInfinity :=
  (complexEvaluation 2).codRestrict rInfinity.toSubring levelTwo_mem_rInfinity

theorem includeB3_injective : Function.Injective includeB3 := by
  intro left right equal
  apply complexEvaluation_injective 2
  exact congrArg Subtype.val equal

/-- The composite inclusion preserves the same exact legacy value in R∞. -/
theorem inclusion_evaluation (legacy : Coordinates) :
    (includeB3 (bridge legacy) : ℂ) = evaluation legacy :=
  bridge_evaluation legacy

/-- Read a canonical production scalar whose phases all belong to the four-element basis. -/
def sparseToLegacy (scalar : Scalar) (canonical : scalar.Canonical)
    (within : ∀ term ∈ scalar.terms, term.phase.exponent ≤ 3) : Coordinates :=
  bridge.symm (RInfScalarDenotation.atLevel scalar 2 canonical within)

/-- The legacy coordinates recovered from a production term list denote the same complex number. -/
theorem sparseToLegacy_evaluation (scalar : Scalar) (canonical : scalar.Canonical)
    (within : ∀ term ∈ scalar.terms, term.phase.exponent ≤ 3) :
    evaluation (sparseToLegacy scalar canonical within) = RInfScalarDenotation.evaluation scalar := by
  rw [← bridge_evaluation, sparseToLegacy, LinearEquiv.apply_symm_apply,
    RInfScalarDenotation.atLevel_evaluation]

/-- The canonical mathematical inverse recovers the original four dyadic values. -/
theorem checkedFromLegacy_coordinates (legacy : LegacyCoordinates) (result : Scalar)
    (computed : checkedFromLegacy legacy = .ok result) :
    let admissible := checkedFromLegacy_canonical legacy result computed
    sparseToLegacy result admissible.1 admissible.2 = ofExecutableCoordinates legacy := by
  dsimp only
  apply evaluation_injective
  rw [sparseToLegacy_evaluation]
  exact checkedFromLegacy_evaluation legacy result computed

/-- The multiplicative identity in the legacy coordinate layout. -/
def legacyOne : Coordinates := ![1, 0, 0, 0]

/-- On the legacy basis, bit zero represents √2 and bit one represents i. -/
private def legacyProductTerm (left right : D) (commonBits : Nat) : D :=
  let product := left * right
  let scaled := if Nat.land commonBits 1 ≠ 0 then product * 2 else product
  if Nat.land commonBits 2 ≠ 0 then -scaled else scaled

/-- Exact coordinate multiplication with the index and sign rules of Rust `Exact::mul`. -/
def legacyMul (left right : Coordinates) : Coordinates := fun output =>
  ∑ i : Fin 4, ∑ j : Fin 4,
    if Nat.xor i.val j.val = output.val then
      legacyProductTerm (left i) (right j) (Nat.land i.val j.val)
    else 0

/-- Conjugation negates the two imaginary legacy coordinates. -/
def legacyConj (legacy : Coordinates) : Coordinates :=
  ![legacy 0, legacy 1, -legacy 2, -legacy 3]

theorem evaluation_zero : evaluation 0 = 0 := by
  simp [evaluation]

theorem evaluation_one : evaluation legacyOne = 1 := by
  simp [evaluation, legacyOne]

theorem evaluation_add (left right : Coordinates) : evaluation (left + right) =
    evaluation left + evaluation right := by
  simp [evaluation]
  ring

/-- Legacy coordinate multiplication evaluates as the ordinary complex product. -/
theorem evaluation_mul (left right : Coordinates) :
    evaluation (legacyMul left right) = evaluation left * evaluation right := by
  have radicalSquared : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp (config := { decide := true }) [evaluation, legacyMul, legacyProductTerm, Fin.sum_univ_four, map_ofNat]
  ring_nf
  simp only [radicalSquared, Complex.I_sq]
  ring

private theorem conjugate_coefficient (value : D) :
    (starRingEnd ℂ) (coefficientToComplex value) = coefficientToComplex value := by
  change (starRingEnd ℂ) ((value.val : ℚ) : ℂ) = ((value.val : ℚ) : ℂ)
  exact map_ratCast _ _

/-- Legacy coordinate conjugation evaluates as ordinary complex conjugation. -/
theorem evaluation_conj (legacy : Coordinates) :
    evaluation (legacyConj legacy) = (starRingEnd ℂ) (evaluation legacy) := by
  simp [evaluation, legacyConj, conjugate_coefficient]
  ring

theorem bridge_zero : bridge 0 = 0 :=
  map_zero bridge

theorem bridge_add (left right : Coordinates) : bridge (left + right) = bridge left + bridge right :=
  map_add bridge left right

/-- The finite-level encoding preserves the multiplicative identity. -/
theorem bridge_one : bridge legacyOne = 1 := by
  apply complexEvaluation_injective 2
  rw [bridge_evaluation, evaluation_one, map_one]

/-- The finite-level encoding preserves multiplication by exact evaluation injectivity. -/
theorem bridge_mul (left right : Coordinates) :
    bridge (legacyMul left right) = bridge left * bridge right := by
  apply complexEvaluation_injective 2
  rw [bridge_evaluation, evaluation_mul, map_mul, bridge_evaluation, bridge_evaluation]

private theorem conjugate_eighthRoot :
    (starRingEnd ℂ) (complexRoot 2) = -(complexRoot 2 ^ 3) := by
  rw [pow_succ, eighthRoot_squared, eighthRoot_evaluation]
  simp [map_div₀, map_ofNat]
  linear_combination (↑(Real.sqrt 2) / 2) * Complex.I_sq

private theorem conjugate_eighthRoot_cube :
    (starRingEnd ℂ) (complexRoot 2 ^ 3) = -(complexRoot 2) := by
  rw [pow_succ, eighthRoot_squared, map_mul, Complex.conj_I, conjugate_eighthRoot, pow_succ, eighthRoot_squared]
  linear_combination (complexRoot 2) * Complex.I_sq

/-- Conjugation uses the same four powers, negating the nonconstant coordinates. -/
def conjugateB3 (value : Level 2) : Level 2 :=
  let coordinates := (levelBasis 2).equivFun value
  (levelBasis 2).equivFun.symm ![coordinates 0, -coordinates 3, -coordinates 2, -coordinates 1]

theorem conjugateB3_evaluation (value : Level 2) :
    complexEvaluation 2 (conjugateB3 value) = (starRingEnd ℂ) (complexEvaluation 2 value) := by
  let coordinates := (levelBasis 2).equivFun value
  have original : complexEvaluation 2 value =
      ∑ index : Fin 4, coefficientToComplex (coordinates index) * complexRoot 2 ^ index.val := by
    rw [← basisCoordinates_evaluation, LinearEquiv.symm_apply_apply]
  change complexEvaluation 2 ((levelBasis 2).equivFun.symm
    ![coordinates 0, -coordinates 3, -coordinates 2, -coordinates 1]) = _
  rw [basisCoordinates_evaluation, original]
  simp [Fin.sum_univ_four, conjugate_coefficient, eighthRoot_squared, conjugate_eighthRoot, conjugate_eighthRoot_cube]
  ring

/-- Exact finite-level conjugation commutes with the legacy change of basis. -/
theorem bridge_conj (legacy : Coordinates) :
    bridge (legacyConj legacy) = conjugateB3 (bridge legacy) := by
  apply complexEvaluation_injective 2
  rw [bridge_evaluation, conjugateB3_evaluation, bridge_evaluation, evaluation_conj]

/-- The inclusion of the conjugated legacy coordinates is the complex conjugate in R∞. -/
theorem inclusion_conj (legacy : Coordinates) :
    (includeB3 (bridge (legacyConj legacy)) : ℂ) =
      (starRingEnd ℂ) (includeB3 (bridge legacy) : ℂ) := by
  rw [inclusion_evaluation, inclusion_evaluation, evaluation_conj]

theorem sparseToLegacy_zero :
    sparseToLegacy QleisliKernel.RInfScalar.zero QleisliKernel.RInfScalar.zero_canonical
      (by simp [QleisliKernel.RInfScalar.zero]) = 0 := by
  apply evaluation_injective
  exact (sparseToLegacy_evaluation QleisliKernel.RInfScalar.zero QleisliKernel.RInfScalar.zero_canonical
    (by simp [QleisliKernel.RInfScalar.zero])).trans
    (RInfScalarDenotation.evaluation_zero.trans evaluation_zero.symm)

theorem sparseToLegacy_one :
    sparseToLegacy QleisliKernel.RInfScalar.one QleisliKernel.RInfScalar.one_canonical
      (by simp [QleisliKernel.RInfScalar.one_terms]) = legacyOne := by
  apply evaluation_injective
  exact (sparseToLegacy_evaluation QleisliKernel.RInfScalar.one QleisliKernel.RInfScalar.one_canonical
    (by simp [QleisliKernel.RInfScalar.one_terms])).trans
    (RInfScalarDenotation.evaluation_one.trans evaluation_one.symm)

/-- Addition commutes at every successful production output in the legacy basis. -/
theorem sparseToLegacy_add (left right result : Scalar)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical) (resultCanonical : result.Canonical)
    (leftWithin : ∀ term ∈ left.terms, term.phase.exponent ≤ 3)
    (rightWithin : ∀ term ∈ right.terms, term.phase.exponent ≤ 3)
    (resultWithin : ∀ term ∈ result.terms, term.phase.exponent ≤ 3)
    (added : checkedAdd left right = .ok result) :
    sparseToLegacy result resultCanonical resultWithin =
      sparseToLegacy left leftCanonical leftWithin + sparseToLegacy right rightCanonical rightWithin := by
  apply evaluation_injective
  simp only [evaluation_add, sparseToLegacy_evaluation]
  exact RInfScalarDenotation.checkedAdd_evaluation left right result added

/-- Multiplication commutes at every successful production output in the legacy basis. -/
theorem sparseToLegacy_mul (left right result : Scalar)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical) (resultCanonical : result.Canonical)
    (leftWithin : ∀ term ∈ left.terms, term.phase.exponent ≤ 3)
    (rightWithin : ∀ term ∈ right.terms, term.phase.exponent ≤ 3)
    (resultWithin : ∀ term ∈ result.terms, term.phase.exponent ≤ 3)
    (multiplied : checkedMul left right = .ok result) :
    sparseToLegacy result resultCanonical resultWithin =
      legacyMul (sparseToLegacy left leftCanonical leftWithin) (sparseToLegacy right rightCanonical rightWithin) := by
  apply evaluation_injective
  simp only [evaluation_mul, sparseToLegacy_evaluation]
  exact RInfScalarDenotation.checkedMul_evaluation left right result multiplied

/-- Conjugation commutes at every successful production output in the legacy basis. -/
theorem sparseToLegacy_conj (scalar result : Scalar) (canonical : scalar.Canonical)
    (resultCanonical : result.Canonical) (within : ∀ term ∈ scalar.terms, term.phase.exponent ≤ 3)
    (resultWithin : ∀ term ∈ result.terms, term.phase.exponent ≤ 3)
    (conjugated : checkedConj scalar = .ok result) :
    sparseToLegacy result resultCanonical resultWithin = legacyConj (sparseToLegacy scalar canonical within) := by
  apply evaluation_injective
  simp only [evaluation_conj, sparseToLegacy_evaluation]
  exact RInfScalarDenotation.checkedConj_evaluation scalar result conjugated

#print axioms coordinateEquiv
#print axioms bridge_evaluation
#print axioms checkedFromLegacy_evaluation
#print axioms checkedToLegacy_evaluation
#print axioms checkedLegacy_roundtrip
#print axioms checkedLegacy_sparse_roundtrip
#print axioms checkedFromLegacy_coordinates
#print axioms includeB3_injective
#print axioms inclusion_evaluation
#print axioms sparseToLegacy_evaluation
#print axioms evaluation_mul
#print axioms evaluation_conj
#print axioms bridge_mul
#print axioms bridge_conj
#print axioms inclusion_conj
#print axioms sparseToLegacy_add
#print axioms sparseToLegacy_mul
#print axioms sparseToLegacy_conj

end
end RInfScalarDenotation.LegacyR3
