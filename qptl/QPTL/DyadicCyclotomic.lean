/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.CoefficientDomain
import QPTL.RInfScalar

/-! Finite dyadic cyclotomic normal forms and their fixed complex evaluation. -/
namespace QPTL.DyadicCyclotomic

open Polynomial

noncomputable section

/-- The subring `ℤ[1/2]` of the rationals. -/
def dyadicRationals : Subring ℚ :=
  Subring.closure {(1 / 2 : ℚ)}

/-- Embed an exact integer numerator over a power of two in the coefficient ring. -/
def coefficient (numerator : ℤ) (exponent : ℕ) : dyadicRationals :=
  ⟨(numerator : ℚ) / 2 ^ exponent, by
    have half : (1 / 2 : ℚ) ∈ dyadicRationals :=
      Subring.subset_closure (Set.mem_singleton _)
    simpa [div_eq_mul_inv, inv_pow] using
      dyadicRationals.mul_mem (intCast_mem dyadicRationals numerator) (dyadicRationals.pow_mem half exponent)⟩

/-- Level `n` uses a root of order `2 ^ (n + 1)`, with `2 ^ n` basis coordinates. -/
def levelPolynomial (level : ℕ) : dyadicRationals[X] :=
  X ^ (2 ^ level) + 1

abbrev Level (level : ℕ) := AdjoinRoot (levelPolynomial level)

private theorem levelPolynomial_monic (level : ℕ) : (levelPolynomial level).Monic := by
  rw [levelPolynomial, ← C_1]
  exact monic_X_pow_add_C 1 (pow_ne_zero level (show (2 : ℕ) ≠ 0 by decide))

private theorem levelPolynomial_degree (level : ℕ) : (levelPolynomial level).natDegree = 2 ^ level := by
  rw [levelPolynomial, ← C_1, natDegree_X_pow_add_C]

/-- The powers strictly below the half-turn exponent form the algebraic basis over the dyadics. -/
def levelBasis (level : ℕ) : Module.Basis (Fin (2 ^ level)) dyadicRationals (Level level) :=
  (AdjoinRoot.powerBasis' (levelPolynomial_monic level)).basis.reindex
    (finCongr (levelPolynomial_degree level))

/-- The fixed positive complex root used for a finite level. -/
def complexRoot (level : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((2 ^ (level + 1) : ℕ) : ℂ))

theorem complexRoot_primitive (level : ℕ) : IsPrimitiveRoot (complexRoot level) (2 ^ (level + 1)) :=
  Complex.isPrimitiveRoot_exp _ (by positivity)

/-- The fixed complex meaning of a sparse phase coordinate. -/
def phaseEvaluation (phase : RInfScalar.Phase) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((phase.numerator : ℂ) / 2 ^ phase.exponent))

/-- A rescaled sparse phase evaluates as a power of the selected finite-level root. -/
theorem phaseEvaluation_atLevel (phase : RInfScalar.Phase) (level : ℕ)
    (fits : phase.exponent ≤ level + 1) :
    phaseEvaluation phase = complexRoot level ^ phase.numeratorAtLevel level := by
  have nonzero (exponent : ℕ) : (2 : ℂ) ^ exponent ≠ 0 := pow_ne_zero _ (by norm_num)
  have aligned : (phase.numerator : ℂ) / 2 ^ phase.exponent =
      (phase.numeratorAtLevel level : ℂ) / 2 ^ (level + 1) :=
    (div_eq_div_iff (nonzero _) (nonzero _)).2 (by
      exact_mod_cast (phase.numeratorAtLevel_value level fits).symm)
  rw [phaseEvaluation, complexRoot, ← Complex.exp_nat_mul, aligned]
  push_cast
  congr 1
  ring

/-- The inclusion of the dyadics into the fixed complex field. -/
def coefficientToComplex : dyadicRationals →+* ℂ :=
  (algebraMap ℚ ℂ).comp dyadicRationals.subtype

private def termEvaluation (term : RInfScalar.Term) : ℂ :=
  coefficientToComplex (coefficient term.coefficient.numerator term.coefficient.exponent) *
    phaseEvaluation term.phase

/-- Evaluate a sparse scalar supplied as an exact QPTL coefficient. -/
def scalarEvaluation (scalar : RInfScalar.Scalar) : ℂ :=
  (scalar.terms.map termEvaluation).sum

theorem scalarEvaluation_zero : scalarEvaluation RInfScalar.zero = 0 := rfl

theorem scalarEvaluation_one : scalarEvaluation RInfScalar.one = 1 := by
  simp [scalarEvaluation, RInfScalar.one_terms, termEvaluation, coefficientToComplex,
    coefficient, phaseEvaluation]

private theorem levelPolynomial_vanishes (level : ℕ) :
    (levelPolynomial level).eval₂ coefficientToComplex (complexRoot level) = 0 := by
  have vanishes := minpoly.aeval ℚ (complexRoot level)
  rw [FiniteMatrix.primitivePowerTwo_minpoly (complexRoot_primitive level)] at vanishes
  simpa [levelPolynomial, aeval_def] using vanishes

/-- Evaluate the monic quotient at its fixed complex root. -/
def complexEvaluation (level : ℕ) : Level level →+* ℂ :=
  AdjoinRoot.lift coefficientToComplex (complexRoot level) (levelPolynomial_vanishes level)

/-- Each finite-level quotient embeds into the fixed complex field. -/
theorem complexEvaluation_injective (level : ℕ) : Function.Injective (complexEvaluation level) := by
  refine (injective_iff_map_eq_zero _).mpr fun value vanishes => ?_
  let monic := levelPolynomial_monic level
  let representative := AdjoinRoot.modByMonicHom monic value
  have restores : AdjoinRoot.mk (levelPolynomial level) representative = value :=
    AdjoinRoot.mk_leftInverse monic value
  have degreeBound : representative.natDegree < 2 ^ level := by
    have notOne : levelPolynomial level ≠ 1 := by
      intro equal
      have degree := levelPolynomial_degree level
      rw [equal, natDegree_one] at degree
      exact (pow_ne_zero _ (by decide)) degree.symm
    change (AdjoinRoot.modByMonicHom monic value).natDegree < 2 ^ level
    obtain ⟨source, rfl⟩ := AdjoinRoot.mk_surjective value
    rw [AdjoinRoot.modByMonicHom_mk, ← levelPolynomial_degree level]
    exact natDegree_modByMonic_lt source monic notOne
  have vanishesRepresentative :
      aeval (complexRoot level) (representative.map dyadicRationals.subtype) = 0 := by
    rw [← restores, complexEvaluation, AdjoinRoot.lift_mk] at vanishes
    rw [aeval_def, eval₂_map]
    exact vanishes
  have divides := minpoly.dvd ℚ (complexRoot level) vanishesRepresentative
  have zeroMapped : representative.map dyadicRationals.subtype = 0 := by
    by_contra nonzero
    have lower := natDegree_le_of_dvd divides nonzero
    rw [FiniteMatrix.primitivePowerTwo_minpoly (complexRoot_primitive level),
      ← C_1, natDegree_X_pow_add_C] at lower
    have upper := (natDegree_map_le : (representative.map dyadicRationals.subtype).natDegree ≤
      representative.natDegree)
    omega
  have representativeZero : representative = 0 :=
    map_injective dyadicRationals.subtype Subtype.val_injective (zeroMapped.trans (Polynomial.map_zero _).symm)
  rw [← restores, representativeZero, map_zero]

/-- The canonical basis coordinates evaluate to the indicated powers of the selected root. -/
theorem complexEvaluation_basis (level : ℕ) (index : Fin (2 ^ level)) :
    complexEvaluation level (levelBasis level index) = complexRoot level ^ index.val := by
  rw [levelBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, map_pow]
  simp [complexEvaluation, finCongr]
  rfl

/-- Interpret a sparse coefficient in the exact ring at a common level. -/
def scalarAtLevel (scalar : RInfScalar.Scalar) (level : ℕ)
    (admissible : ∀ term ∈ scalar.terms,
      term.phase.valid = true ∧ term.phase.exponent ≤ level + 1) : Level level :=
  (scalar.terms.attach.map fun term =>
    let valid := admissible term.val term.property
    coefficient term.val.coefficient.numerator term.val.coefficient.exponent •
      levelBasis level ⟨term.val.phase.numeratorAtLevel level,
        term.val.phase.numeratorAtLevel_lt level valid.1 valid.2⟩).sum

/-- Finite-level arithmetic uses the same complex value as direct sparse evaluation. -/
theorem scalarEvaluation_atLevel (scalar : RInfScalar.Scalar) (level : ℕ)
    (admissible : ∀ term ∈ scalar.terms,
      term.phase.valid = true ∧ term.phase.exponent ≤ level + 1) :
    complexEvaluation level (scalarAtLevel scalar level admissible) = scalarEvaluation scalar := by
  have scalarImage (value : dyadicRationals) :
      complexEvaluation level (algebraMap dyadicRationals (Level level) value) = coefficientToComplex value := by
    rw [AdjoinRoot.algebraMap_eq]
    simp [complexEvaluation]
  unfold scalarAtLevel scalarEvaluation
  rw [map_list_sum, List.map_map]
  apply congrArg List.sum
  rw [← List.attach_map_val (l := scalar.terms) (f := termEvaluation)]
  apply List.map_congr_left
  intro term _
  simp only [Function.comp_apply, Algebra.smul_def, map_mul, scalarImage, complexEvaluation_basis,
    termEvaluation, ← phaseEvaluation_atLevel term.val.phase level (admissible term.val term.property).2]

/-- The image is exactly the subring generated by the dyadics and the fixed root. -/
theorem complexEvaluation_range (level : ℕ) :
    (complexEvaluation level).range =
      Subring.closure (Set.range coefficientToComplex ∪ {complexRoot level}) := by
  let generated := Subring.closure (Set.range coefficientToComplex ∪ {complexRoot level})
  apply le_antisymm
  · intro image member
    obtain ⟨value, rfl⟩ := RingHom.mem_range.mp member
    clear member
    obtain ⟨polynomial, rfl⟩ := AdjoinRoot.mk_surjective value
    rw [complexEvaluation, AdjoinRoot.lift_mk]
    change polynomial.eval₂ coefficientToComplex (complexRoot level) ∈ generated
    have rootIn : complexRoot level ∈ generated :=
      Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))
    induction polynomial using Polynomial.induction_on' with
    | add left right leftIn rightIn =>
      rw [eval₂_add]
      exact generated.add_mem leftIn rightIn
    | monomial power scalar =>
      rw [eval₂_monomial]
      exact generated.mul_mem
        (Subring.subset_closure (Set.mem_union_left _ ⟨scalar, rfl⟩))
        (generated.pow_mem rootIn power)
  · apply Subring.closure_le.mpr
    intro image generators
    rcases generators with ⟨scalar, rfl⟩ | root
    · exact RingHom.mem_range.mpr ⟨AdjoinRoot.of (levelPolynomial level) scalar, by
        simp [complexEvaluation]⟩
    · have equal : image = complexRoot level := Set.mem_singleton_iff.mp root
      subst image
      exact RingHom.mem_range.mpr ⟨AdjoinRoot.root (levelPolynomial level), by simp [complexEvaluation]⟩

/-- Basis coordinates are reflected by the finite-level complex evaluation. -/
theorem complexEvaluation_eq_iff_coordinates (level : ℕ) (left right : Level level) :
    complexEvaluation level left = complexEvaluation level right ↔
      (levelBasis level).repr left = (levelBasis level).repr right := by
  constructor
  · exact fun equivalent => congrArg (levelBasis level).repr (complexEvaluation_injective level equivalent)
  · exact fun coordinates => congrArg (complexEvaluation level) ((levelBasis level).repr.injective coordinates)

#print axioms levelBasis
#print axioms phaseEvaluation_atLevel
#print axioms scalarEvaluation_one
#print axioms scalarEvaluation_atLevel
#print axioms complexEvaluation_injective
#print axioms complexEvaluation_basis
#print axioms complexEvaluation_range
#print axioms complexEvaluation_eq_iff_coordinates

end
end QPTL.DyadicCyclotomic
