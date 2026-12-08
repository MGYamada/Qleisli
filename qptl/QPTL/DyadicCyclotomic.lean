/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.CoefficientDomain
import QPTL.RInfScalar
import Mathlib.Data.Finsupp.Indicator

/-! Finite dyadic cyclotomic normal forms and their fixed complex evaluation. -/
namespace QPTL.DyadicCyclotomic

open Polynomial
open scoped Pointwise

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

/-- A reduced basis phase in the half-turn interval. -/
abbrev CanonicalPhase := {phase : RInfScalar.Phase // phase.valid = true}

private theorem align_common_numerator (left right : RInfScalar.Phase) (level : ℕ)
    (leftFits : left.exponent ≤ level + 1) (ordered : right.exponent ≤ left.exponent)
    (same : left.numeratorAtLevel level = right.numeratorAtLevel level) :
    left.numerator = right.numerator * 2 ^ (left.exponent - right.exponent) := by
  apply Nat.mul_right_cancel (Nat.two_pow_pos (level + 1 - left.exponent))
  change left.numerator * 2 ^ (level + 1 - left.exponent) =
    right.numerator * 2 ^ (left.exponent - right.exponent) * 2 ^ (level + 1 - left.exponent)
  rw [Nat.mul_assoc, ← Nat.pow_add]
  have exponents : left.exponent - right.exponent + (level + 1 - left.exponent) =
      level + 1 - right.exponent := by omega
  rw [exponents]
  exact same

private theorem phase_exponent_le (left right : RInfScalar.Phase) (level : ℕ)
    (leftValid : left.valid = true) (leftFits : left.exponent ≤ level + 1)
    (same : left.numeratorAtLevel level = right.numeratorAtLevel level) :
    left.exponent ≤ right.exponent := by
  by_contra notOrdered
  have greater : right.exponent < left.exponent := Nat.lt_of_not_ge notOrdered
  have aligned := align_common_numerator left right level leftFits greater.le same
  have nonzero : left.numerator ≠ 0 := by
    intro zero
    have exponent : left.exponent = 0 := by
      simpa [zero] using (RInfScalar.Phase.valid_iff left).mp leftValid
    omega
  have reduced := (RInfScalar.Phase.valid_iff left).mp leftValid
  simp only [nonzero, ite_false] at reduced
  obtain ⟨shift, difference⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt greater))
  have even : left.numerator % 2 = 0 := by
    rw [aligned, difference, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
  omega

private theorem phase_eq_atLevel (left right : CanonicalPhase) (level : ℕ)
    (leftFits : left.val.exponent ≤ level + 1) (rightFits : right.val.exponent ≤ level + 1)
    (same : left.val.numeratorAtLevel level = right.val.numeratorAtLevel level) : left = right := by
  have exponent := Nat.le_antisymm
    (phase_exponent_le left.val right.val level left.property leftFits same)
    (phase_exponent_le right.val left.val level right.property rightFits same.symm)
  have numerator : left.val.numerator = right.val.numerator := by
    simpa [exponent] using
      align_common_numerator left.val right.val level leftFits exponent.symm.le same
  apply Subtype.ext
  exact congrArg₂ RInfScalar.Phase.mk numerator exponent

/-- The full canonical phase family is independent in the fixed complex field. -/
theorem phaseEvaluation_linearIndependent :
    LinearIndependent ℚ (fun phase : CanonicalPhase => phaseEvaluation phase.val) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro support
  let phases := support.toList.map fun phase : CanonicalPhase => phase.val
  have canonical : ∀ phase ∈ phases, phase.valid = true := by
    intro phase member
    obtain ⟨phase, _, rfl⟩ := List.mem_map.mp member
    exact phase.property
  obtain ⟨level, bounded⟩ := RInfScalar.Phase.exists_common_level phases canonical
  have fits (phase : support) :
      phase.val.val.exponent ≤ level + 1 ∧ phase.val.val.numeratorAtLevel level < 2 ^ level :=
    bounded _ (List.mem_map_of_mem (Finset.mem_toList.mpr phase.property))
  let index (phase : support) : Fin (2 ^ level) :=
    ⟨phase.val.val.numeratorAtLevel level, (fits phase).2⟩
  have injective : Function.Injective index := by
    intro left right same
    apply Subtype.ext
    exact phase_eq_atLevel left.val right.val level (fits left).1 (fits right).1 (congrArg Fin.val same)
  have independent := (FiniteMatrix.primitivePowerTwo_linearIndependent (complexRoot_primitive level)).comp
    index injective
  have agrees :
      ((fun coordinate : Fin (2 ^ level) => complexRoot level ^ coordinate.val) ∘ index) =
        (fun phase : CanonicalPhase => phaseEvaluation phase.val) ∘ (Subtype.val : support → CanonicalPhase) := by
    funext phase
    exact (phaseEvaluation_atLevel phase.val.val level (fits phase).1).symm
  rwa [← agrees]

/-- Finite relations with dyadic coefficients are determined by their complex sum. -/
theorem phaseEvaluation_dyadic_linearIndependent :
    LinearIndependent dyadicRationals (fun phase : CanonicalPhase => phaseEvaluation phase.val) :=
  phaseEvaluation_linearIndependent.restrict_scalars' dyadicRationals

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

/-- The finitely supported dyadic coefficients indexed by canonical phase. -/
def scalarCoordinates (scalar : RInfScalar.Scalar)
    (valid : ∀ term ∈ scalar.terms, term.phase.valid = true) : CanonicalPhase →₀ dyadicRationals := by
  classical
  exact (scalar.terms.attach.map fun term =>
    Finsupp.single ⟨term.val.phase, valid term.val term.property⟩
      (coefficient term.val.coefficient.numerator term.val.coefficient.exponent)).sum

/-- Direct sparse evaluation is the linear combination of the indexed dyadic coefficients. -/
theorem scalarCoordinates_evaluate (scalar : RInfScalar.Scalar)
    (valid : ∀ term ∈ scalar.terms, term.phase.valid = true) :
    Finsupp.linearCombination dyadicRationals (fun phase : CanonicalPhase => phaseEvaluation phase.val)
      (scalarCoordinates scalar valid) = scalarEvaluation scalar := by
  classical
  unfold scalarCoordinates scalarEvaluation
  rw [map_list_sum, List.map_map]
  apply congrArg List.sum
  rw [← List.attach_map_val (l := scalar.terms) (f := termEvaluation)]
  apply List.map_congr_left
  intro term _
  simp only [Function.comp_apply, Finsupp.linearCombination_single, Algebra.smul_def, termEvaluation]
  rfl

/-- Complex equality reflects the complete sparse dyadic coordinate map, without a level bound. -/
theorem scalarEvaluation_eq_iff_sparseCoordinates (left right : RInfScalar.Scalar)
    (leftValid : ∀ term ∈ left.terms, term.phase.valid = true)
    (rightValid : ∀ term ∈ right.terms, term.phase.valid = true) :
    scalarEvaluation left = scalarEvaluation right ↔
      scalarCoordinates left leftValid = scalarCoordinates right rightValid := by
  rw [← scalarCoordinates_evaluate left leftValid, ← scalarCoordinates_evaluate right rightValid]
  exact phaseEvaluation_dyadic_linearIndependent.finsuppLinearCombination_injective.eq_iff

private theorem levelPolynomial_vanishes (level : ℕ) :
    (levelPolynomial level).eval₂ coefficientToComplex (complexRoot level) = 0 := by
  have vanishes := minpoly.aeval ℚ (complexRoot level)
  rw [FiniteMatrix.primitivePowerTwo_minpoly (complexRoot_primitive level)] at vanishes
  simpa [levelPolynomial, aeval_def] using vanishes

/-- A half turn at the selected level evaluates to minus one. -/
theorem complexRoot_pow_half (level : ℕ) : complexRoot level ^ (2 ^ level) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  simpa [levelPolynomial] using levelPolynomial_vanishes level

private theorem exists_phase_atLevel (level index : ℕ) (inside : index < 2 ^ level) :
    ∃ phase : CanonicalPhase,
      phase.val.exponent ≤ level + 1 ∧ phase.val.numeratorAtLevel level = index := by
  induction level generalizing index with
  | zero =>
    have zero : index = 0 := by simpa using inside
    subst index
    exact ⟨⟨⟨0, 0⟩, by decide⟩, by decide, rfl⟩
  | succ level ih =>
    by_cases odd : index % 2 = 1
    · let phase : RInfScalar.Phase := ⟨index, level + 1 + 1⟩
      have nonzero : index ≠ 0 := by omega
      have valid : phase.valid = true := by
        apply (RInfScalar.Phase.valid_iff phase).mpr
        simpa [phase, nonzero, odd] using inside
      refine ⟨⟨phase, valid⟩, Nat.le_refl _, ?_⟩
      simp [phase, RInfScalar.Phase.numeratorAtLevel]
    · have half : index / 2 < 2 ^ level :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using inside)
      obtain ⟨phase, within, scaled⟩ := ih _ half
      refine ⟨phase, by omega, ?_⟩
      have shift : level.succ + 1 - phase.val.exponent = (level + 1 - phase.val.exponent) + 1 := by omega
      calc
        phase.val.numeratorAtLevel level.succ = phase.val.numeratorAtLevel level * 2 := by
          simp only [RInfScalar.Phase.numeratorAtLevel, shift, Nat.pow_succ, Nat.mul_assoc]
        _ = index := by omega

private def phaseSpan : Submodule dyadicRationals ℂ :=
  Submodule.span dyadicRationals (Set.range fun phase : CanonicalPhase => phaseEvaluation phase.val)

private theorem complexRoot_power_mem_span (level index : ℕ) (inside : index < 2 ^ level) :
    complexRoot level ^ index ∈ phaseSpan := by
  obtain ⟨phase, within, scaled⟩ := exists_phase_atLevel level index inside
  rw [← scaled, ← phaseEvaluation_atLevel phase.val level within]
  exact Submodule.subset_span (Set.mem_range_self phase)

private theorem one_mem_phase_span : (1 : ℂ) ∈ phaseSpan := by
  simpa using complexRoot_power_mem_span 0 0 (by decide)

private theorem phase_mul_mem_span (left right : CanonicalPhase) :
    phaseEvaluation left.val * phaseEvaluation right.val ∈ phaseSpan := by
  let level := max left.val.exponent right.val.exponent
  have leftFits : left.val.exponent ≤ level + 1 :=
    Nat.le_succ_of_le (Nat.le_max_left _ _)
  have rightFits : right.val.exponent ≤ level + 1 :=
    Nat.le_succ_of_le (Nat.le_max_right _ _)
  have leftHalf := left.val.numeratorAtLevel_lt level left.property leftFits
  have rightHalf := right.val.numeratorAtLevel_lt level right.property rightFits
  rw [phaseEvaluation_atLevel left.val level leftFits, phaseEvaluation_atLevel right.val level rightFits,
    ← pow_add]
  let index := left.val.numeratorAtLevel level + right.val.numeratorAtLevel level
  change complexRoot level ^ index ∈ phaseSpan
  by_cases lower : index < 2 ^ level
  · exact complexRoot_power_mem_span level index lower
  · have split : index = 2 ^ level + (index - 2 ^ level) := by omega
    rw [split, pow_add, complexRoot_pow_half, neg_one_mul]
    apply phaseSpan.neg_mem
    exact complexRoot_power_mem_span level (index - 2 ^ level) (by dsimp [index]; omega)

private theorem phase_span_mul_closed : phaseSpan * phaseSpan ≤ phaseSpan := by
  unfold phaseSpan
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  intro value product
  obtain ⟨_, ⟨left, rfl⟩, _, ⟨right, rfl⟩, rfl⟩ := Set.mem_mul.mp product
  exact phase_mul_mem_span left right

/-- The subring of the fixed complex field generated by all dyadic roots and dyadic coefficients. -/
def rInfinity : Subalgebra dyadicRationals ℂ :=
  Algebra.adjoin dyadicRationals (Set.range complexRoot)

private theorem rInfinity_toSubmodule : rInfinity.toSubmodule = phaseSpan := by
  apply le_antisymm
  · let spanAlgebra : Subalgebra dyadicRationals ℂ :=
      { carrier := phaseSpan
        add_mem' := phaseSpan.add_mem
        mul_mem' := fun left right => phase_span_mul_closed (Submodule.mul_mem_mul left right)
        algebraMap_mem' := fun value => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact phaseSpan.smul_mem value one_mem_phase_span }
    have included : rInfinity ≤ spanAlgebra := by
      apply Algebra.adjoin_le
      rintro _ ⟨level, rfl⟩
      change complexRoot level ∈ phaseSpan
      cases level with
      | zero =>
        have singular : complexRoot 0 = -1 := by simpa using complexRoot_pow_half 0
        rw [singular]
        exact phaseSpan.neg_mem one_mem_phase_span
      | succ level =>
        simpa only [pow_one] using complexRoot_power_mem_span level.succ 1 (by
          rw [Nat.pow_succ]
          have positive := Nat.two_pow_pos level
          omega)
    exact included
  · apply Submodule.span_le.mpr
    rintro _ ⟨phase, rfl⟩
    change phaseEvaluation phase.val ∈ rInfinity
    have within : phase.val.exponent ≤ phase.val.exponent + 1 := Nat.le_succ _
    rw [phaseEvaluation_atLevel phase.val _ within]
    exact rInfinity.pow_mem (Algebra.subset_adjoin (Set.mem_range_self phase.val.exponent)) _

/-- Reduced phases form a dyadic basis of the unbounded cyclotomic subring. -/
def rInfinityBasis : Module.Basis CanonicalPhase dyadicRationals rInfinity :=
  (Module.Basis.span phaseEvaluation_dyadic_linearIndependent).map
    (LinearEquiv.ofEq phaseSpan rInfinity.toSubmodule rInfinity_toSubmodule.symm)

theorem rInfinityBasis_value (phase : CanonicalPhase) :
    (rInfinityBasis phase : ℂ) = phaseEvaluation phase.val := by
  let basis := Module.Basis.span phaseEvaluation_dyadic_linearIndependent
  let transport := LinearEquiv.ofEq phaseSpan rInfinity.toSubmodule rInfinity_toSubmodule.symm
  calc
    (rInfinityBasis phase : ℂ) = (transport (basis phase) : ℂ) :=
      congrArg (fun value : rInfinity.toSubmodule => (value : ℂ)) (Module.Basis.map_apply basis transport phase)
    _ = (basis phase : ℂ) := LinearEquiv.coe_ofEq_apply rInfinity_toSubmodule.symm (basis phase)
    _ = _ := Module.Basis.coe_span_apply phaseEvaluation_dyadic_linearIndependent phase

/-- Direct evaluation of sparse terms lies in the unbounded dyadic cyclotomic subring. -/
theorem scalarEvaluation_mem_rInfinity (scalar : RInfScalar.Scalar)
    (valid : ∀ term ∈ scalar.terms, term.phase.valid = true) : scalarEvaluation scalar ∈ rInfinity := by
  change scalarEvaluation scalar ∈ rInfinity.toSubmodule
  rw [rInfinity_toSubmodule, phaseSpan, ← Finsupp.range_linearCombination]
  exact ⟨scalarCoordinates scalar valid, scalarCoordinates_evaluate scalar valid⟩

/-- Use a sparse QPTL coefficient in the exact ring without choosing a finite level. -/
def scalarInRInfinity (scalar : RInfScalar.Scalar)
    (valid : ∀ term ∈ scalar.terms, term.phase.valid = true) : rInfinity :=
  ⟨scalarEvaluation scalar, scalarEvaluation_mem_rInfinity scalar valid⟩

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

/-- Finite ring values use only the canonical phases that fit that level. -/
theorem complexEvaluation_mem_span_levelPhases (level : ℕ) (value : Level level) :
    complexEvaluation level value ∈ Submodule.span dyadicRationals
      ((fun phase : CanonicalPhase => phaseEvaluation phase.val) ''
        {phase | phase.val.exponent ≤ level + 1}) := by
  classical
  let basis := levelBasis level
  have scalarImage (scalar : dyadicRationals) :
      complexEvaluation level (algebraMap dyadicRationals (Level level) scalar) =
        coefficientToComplex scalar := by
    rw [AdjoinRoot.algebraMap_eq]
    simp [complexEvaluation]
  rw [← basis.sum_repr value, map_sum]
  apply Submodule.sum_mem
  intro index _
  obtain ⟨phase, within, scaled⟩ := exists_phase_atLevel level index.val index.isLt
  change complexEvaluation level (basis.repr value index • levelBasis level index) ∈ _
  rw [Algebra.smul_def, map_mul, scalarImage, complexEvaluation_basis, ← scaled,
    ← phaseEvaluation_atLevel phase.val level within]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨phase, within, rfl⟩)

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

private theorem binaryPhaseProduct_eq_sum {R : Type*} [CommSemiring R] (root : R) (count : ℕ) :
    (∏ index ∈ Finset.range count, (1 + root ^ (2 ^ index))) =
      ∑ index ∈ Finset.range (2 ^ count), root ^ index := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one]
    rw [pow_succ, Nat.mul_comm, two_mul, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro index _
    rw [← pow_add, Nat.add_comm]

/-- Embed the initial interval of a common denominator in the reduced phase keys. -/
def canonicalPhaseEmbedding (level count : ℕ) (fits : count ≤ level) :
    Fin (2 ^ count) ↪ CanonicalPhase where
  toFun index := (exists_phase_atLevel level index.val
    (index.isLt.trans_le (Nat.pow_le_pow_right (by decide) fits))).choose
  inj' left right equal := by
    apply Fin.ext
    have leftFits := left.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) fits)
    have rightFits := right.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) fits)
    have scaled := congrArg (fun phase : CanonicalPhase => phase.val.numeratorAtLevel level) equal
    exact (exists_phase_atLevel level left.val leftFits).choose_spec.2.symm.trans
      (scaled.trans (exists_phase_atLevel level right.val rightFits).choose_spec.2)

/-- Reducing the common-denominator coordinate preserves its exact phase. -/
theorem evaluate_canonicalPhaseEmbedding (level count : ℕ) (fits : count ≤ level)
    (index : Fin (2 ^ count)) :
    phaseEvaluation (canonicalPhaseEmbedding level count fits index).val = complexRoot level ^ index.val := by
  have within := index.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) fits)
  obtain ⟨exponent, scaled⟩ := (exists_phase_atLevel level index.val within).choose_spec
  change phaseEvaluation (exists_phase_atLevel level index.val within).choose.val = _
  rw [phaseEvaluation_atLevel _ level exponent, scaled]

private theorem canonicalPhaseEmbedding_at_numerator (level : ℕ) (phase : CanonicalPhase)
    (fits : phase.val.exponent ≤ level + 1) :
    canonicalPhaseEmbedding level level le_rfl
        ⟨phase.val.numeratorAtLevel level, phase.val.numeratorAtLevel_lt level phase.property fits⟩ =
      phase := by
  have within := phase.val.numeratorAtLevel_lt level phase.property fits
  obtain ⟨exponent, scaled⟩ := (exists_phase_atLevel level _ within).choose_spec
  exact phase_eq_atLevel _ _ level exponent fits scaled

/-- Each prefix of the factored QPE witness has one nonzero coefficient per
    exponent below `2 ^ count`. The induction adds the disjoint translated
    interval at the next factor. -/
theorem exists_qpeProduct_coordinates (level count : ℕ) (fits : count ≤ level) :
    ∃ coordinates : CanonicalPhase →₀ dyadicRationals,
      Finsupp.linearCombination dyadicRationals
        (fun phase : CanonicalPhase => phaseEvaluation phase.val) coordinates =
          (∏ index ∈ Finset.range count, (1 + complexRoot level ^ (2 ^ index))) ∧
      coordinates.support.card = 2 ^ count := by
  classical
  let phase := canonicalPhaseEmbedding level count fits
  let keys := Finset.univ.map phase
  let coordinates : CanonicalPhase →₀ dyadicRationals :=
    Finsupp.indicator keys (fun _ _ => 1)
  have support : coordinates.support = keys := by
    ext key
    by_cases member : key ∈ keys <;>
      simp [coordinates, Finsupp.mem_support_iff, Finsupp.indicator_apply, member]
  refine ⟨coordinates, ?_, by simp [support, keys]⟩
  rw [binaryPhaseProduct_eq_sum, Finsupp.linearCombination_apply]
  change (∑ key ∈ coordinates.support, coordinates key • phaseEvaluation key.val) = _
  rw [support]
  calc
    (∑ key ∈ keys, coordinates key • phaseEvaluation key.val) =
        ∑ key ∈ keys, phaseEvaluation key.val := by
      apply Finset.sum_congr rfl
      intro key member
      simp [coordinates, Finsupp.indicator_of_mem member]
    _ = ∑ index : Fin (2 ^ count), complexRoot level ^ index.val := by
      simp [keys, phase, Finset.sum_map, evaluate_canonicalPhaseEmbedding]
    _ = _ := Fin.sum_univ_eq_sum_range (fun index => complexRoot level ^ index) _

/-- Any canonical coefficient map of the factored prefix has exactly that
    support size by uniqueness of the dyadic basis coefficients. -/
theorem qpeProduct_support_card (level count : ℕ) (fits : count ≤ level)
    (coordinates : CanonicalPhase →₀ dyadicRationals)
    (denotes : Finsupp.linearCombination dyadicRationals
      (fun phase : CanonicalPhase => phaseEvaluation phase.val) coordinates =
        ∏ index ∈ Finset.range count, (1 + complexRoot level ^ (2 ^ index))) :
    coordinates.support.card = 2 ^ count := by
  obtain ⟨expected, value, size⟩ := exists_qpeProduct_coordinates level count fits
  have equal := phaseEvaluation_dyadic_linearIndependent.finsuppLinearCombination_injective
    (denotes.trans value.symm)
  simpa only [equal] using size

/-- The quotient parity of adding two representatives in the half-turn interval. -/
def halfTurnSign (level : ℕ) (offset index : Fin (2 ^ level)) : dyadicRationals :=
  if offset.val + index.val < 2 ^ level then 1 else -1

private theorem halfTurnSign_ne_zero (level : ℕ) (offset index : Fin (2 ^ level)) :
    halfTurnSign level offset index ≠ 0 := by
  unfold halfTurnSign
  split <;> simp

/-- A phase product translates the common-denominator coordinate modulo a
    half turn, negating its coefficient precisely when the sum crosses it. -/
theorem phaseEvaluation_mul_shift (level : ℕ) (offset index : Fin (2 ^ level)) :
    phaseEvaluation (canonicalPhaseEmbedding level level le_rfl offset).val *
      phaseEvaluation (canonicalPhaseEmbedding level level le_rfl index).val =
        halfTurnSign level offset index •
          phaseEvaluation (canonicalPhaseEmbedding level level le_rfl (offset + index)).val := by
  simp only [evaluate_canonicalPhaseEmbedding, ← pow_add, Fin.val_add, halfTurnSign]
  by_cases within : offset.val + index.val < 2 ^ level
  · simp [within, Nat.mod_eq_of_lt within]
  · have offsetBound := offset.isLt
    have indexBound := index.isLt
    have rest : offset.val + index.val - 2 ^ level < 2 ^ level := by omega
    have value : offset.val + index.val = 2 ^ level + (offset.val + index.val - 2 ^ level) := by
      omega
    rw [ite_eq_right within, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt rest]
    calc
      complexRoot level ^ (offset.val + index.val) =
          complexRoot level ^ (2 ^ level + (offset.val + index.val - 2 ^ level)) :=
        congrArg (complexRoot level ^ ·) value
      _ = _ := by rw [pow_add, complexRoot_pow_half, neg_one_mul]; simp

/-- Phase multiplication translates the support by addition in the half-turn
    interval. The resulting canonical coefficients are the signed source
    coefficients and the support bijection is induced by that addition. -/
theorem exists_phaseShift_coordinates (level : ℕ) (offset : Fin (2 ^ level))
    (coordinates : Fin (2 ^ level) →₀ dyadicRationals) :
    let phase := canonicalPhaseEmbedding level level le_rfl
    let shift := (Equiv.addLeft offset).toEmbedding.trans phase
    ∃ shifted : CanonicalPhase →₀ dyadicRationals,
      (∀ index, shifted (shift index) = halfTurnSign level offset index * coordinates index) ∧
      shifted.support = coordinates.support.map shift ∧
      Finsupp.linearCombination dyadicRationals
        (fun key : CanonicalPhase => phaseEvaluation key.val) shifted =
          phaseEvaluation (phase offset).val *
            Finsupp.linearCombination dyadicRationals
              (fun key : CanonicalPhase => phaseEvaluation key.val) (coordinates.embDomain phase) := by
  classical
  intro phase shift
  let signed : Fin (2 ^ level) →₀ dyadicRationals :=
    Finsupp.indicator coordinates.support (fun index _ => halfTurnSign level offset index * coordinates index)
  have signedValue (index : Fin (2 ^ level)) :
      signed index = halfTurnSign level offset index * coordinates index := by
    by_cases member : index ∈ coordinates.support
    · exact Finsupp.indicator_of_mem member _
    · simp [signed, Finsupp.indicator_of_notMem member, Finsupp.notMem_support_iff.mp member]
  have signedSupport : signed.support = coordinates.support := by
    ext index
    simp [Finsupp.mem_support_iff, signedValue, halfTurnSign_ne_zero]
  refine ⟨signed.embDomain shift, ?_, ?_, ?_⟩
  · intro index
    rw [Finsupp.embDomain_apply_self, signedValue]
  · rw [Finsupp.support_embDomain, signedSupport]
  · simp only [Finsupp.linearCombination_apply]
    rw [Finsupp.sum_embDomain, Finsupp.sum_embDomain]
    simp only [Finsupp.sum, signedSupport, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro index _
    rw [signedValue]
    change (halfTurnSign level offset index * coordinates index) •
        phaseEvaluation (phase (offset + index)).val =
      phaseEvaluation (phase offset).val * (coordinates index • phaseEvaluation (phase index).val)
    rw [mul_comm (halfTurnSign level offset index), mul_smul,
      Algebra.mul_smul_comm, phaseEvaluation_mul_shift]

/-- Multiplication by any reduced dyadic phase preserves the support size of
    an unbounded canonical map. The common level is chosen from the finite
    support and the phase of the multiplier. -/
theorem exists_phaseProduct_coordinates (offset : CanonicalPhase)
    (coordinates : CanonicalPhase →₀ dyadicRationals) :
    ∃ shifted : CanonicalPhase →₀ dyadicRationals,
      Finsupp.linearCombination dyadicRationals
        (fun key : CanonicalPhase => phaseEvaluation key.val) shifted =
          phaseEvaluation offset.val *
            Finsupp.linearCombination dyadicRationals
              (fun key : CanonicalPhase => phaseEvaluation key.val) coordinates ∧
      shifted.support.card = coordinates.support.card := by
  classical
  let phases : List RInfScalar.Phase := offset.val :: coordinates.support.toList.map Subtype.val
  have valid (key : RInfScalar.Phase) (member : key ∈ phases) : key.valid = true := by
    rcases List.mem_cons.mp member with first | rest
    · simpa only [first] using offset.property
    · obtain ⟨phase, _, rfl⟩ := List.mem_map.mp rest
      exact phase.property
  obtain ⟨level, fits⟩ := RInfScalar.Phase.exists_common_level phases valid
  let phase := canonicalPhaseEmbedding level level le_rfl
  have within : ↑coordinates.support ⊆ Set.range phase := by
    intro key member
    have exponent := (fits key.val (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨key, Finset.mem_toList.mpr member, rfl⟩))).1
    exact ⟨⟨key.val.numeratorAtLevel level, key.val.numeratorAtLevel_lt level key.property exponent⟩,
      canonicalPhaseEmbedding_at_numerator level key exponent⟩
  let finite := Finsupp.comapDomain phase coordinates phase.injective.injOn
  have embedded : finite.embDomain phase = coordinates := Finsupp.embDomain_comapDomain within
  have offsetFits := (fits offset.val (List.mem_cons_self)).1
  let index : Fin (2 ^ level) :=
    ⟨offset.val.numeratorAtLevel level, offset.val.numeratorAtLevel_lt level offset.property offsetFits⟩
  have offsetEq : phase index = offset := canonicalPhaseEmbedding_at_numerator level offset offsetFits
  obtain ⟨shifted, _, support, evaluates⟩ := exists_phaseShift_coordinates level index finite
  refine ⟨shifted, by simpa only [phase, ← offsetEq, ← embedded] using evaluates, ?_⟩
  rw [support, Finset.card_map, ← embedded, Finsupp.support_embDomain, Finset.card_map]

/-- The same support law holds for arbitrary signed dyadic phase numerators.
    A whole turn has no effect and a half-turn quotient negates the coefficients. -/
theorem exists_dyadicPhaseProduct_coordinates (level : ℕ) (numerator : ℤ)
    (coordinates : CanonicalPhase →₀ dyadicRationals) :
    ∃ shifted : CanonicalPhase →₀ dyadicRationals,
      Finsupp.linearCombination dyadicRationals
        (fun key : CanonicalPhase => phaseEvaluation key.val) shifted =
          complexRoot level ^ numerator *
            Finsupp.linearCombination dyadicRationals
              (fun key : CanonicalPhase => phaseEvaluation key.val) coordinates ∧
      shifted.support.card = coordinates.support.card := by
  let order : ℕ := 2 ^ (level + 1)
  let remainder : ℕ := (numerator % (order : ℤ)).toNat
  have orderPositive : (0 : ℤ) < order := by exact_mod_cast Nat.two_pow_pos (level + 1)
  have castRemainder : (remainder : ℤ) = numerator % (order : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt orderPositive))
  have small : remainder < order := by
    have bound := Int.emod_lt_of_pos numerator orderPositive
    rw [← castRemainder] at bound
    exact_mod_cast bound
  have reduced : complexRoot level ^ remainder = complexRoot level ^ numerator := by
    have rootNonzero := (complexRoot_primitive level).ne_zero (by positivity)
    have full : complexRoot level ^ (order : ℤ) = 1 := (complexRoot_primitive level).zpow_eq_one
    rw [← zpow_natCast, castRemainder]
    conv_rhs => rw [← Int.emod_add_mul_ediv numerator (order : ℤ)]
    rw [zpow_add₀ rootNonzero, zpow_mul, full, one_zpow, mul_one]
  by_cases within : remainder < 2 ^ level
  · let phase := canonicalPhaseEmbedding level level le_rfl ⟨remainder, within⟩
    have value := evaluate_canonicalPhaseEmbedding level level le_rfl ⟨remainder, within⟩
    obtain ⟨shifted, evaluation, size⟩ := exists_phaseProduct_coordinates phase coordinates
    exact ⟨shifted, by simpa only [phase, value, reduced] using evaluation, size⟩
  · have smallHalf : remainder - 2 ^ level < 2 ^ level := by
      have full : order = 2 ^ level * 2 := Nat.pow_succ 2 level
      omega
    let phase := canonicalPhaseEmbedding level level le_rfl ⟨remainder - 2 ^ level, smallHalf⟩
    have value := evaluate_canonicalPhaseEmbedding level level le_rfl ⟨remainder - 2 ^ level, smallHalf⟩
    have negative : complexRoot level ^ numerator = -phaseEvaluation phase.val := by
      have split : remainder = 2 ^ level + (remainder - 2 ^ level) := by omega
      rw [← reduced]
      nth_rewrite 1 [split]
      rw [pow_add, complexRoot_pow_half, neg_one_mul, value]
    obtain ⟨shifted, evaluation, size⟩ := exists_phaseProduct_coordinates phase coordinates
    refine ⟨-shifted, ?_, by simpa only [Finsupp.support_neg] using size⟩
    rw [map_neg, evaluation, negative, neg_mul]

#print axioms levelBasis
#print axioms phaseEvaluation_atLevel
#print axioms phaseEvaluation_linearIndependent
#print axioms phaseEvaluation_dyadic_linearIndependent
#print axioms rInfinityBasis
#print axioms rInfinityBasis_value
#print axioms scalarEvaluation_mem_rInfinity
#print axioms scalarEvaluation_one
#print axioms scalarCoordinates_evaluate
#print axioms scalarEvaluation_eq_iff_sparseCoordinates
#print axioms scalarEvaluation_atLevel
#print axioms complexEvaluation_injective
#print axioms complexEvaluation_basis
#print axioms complexEvaluation_range
#print axioms complexEvaluation_eq_iff_coordinates
#print axioms qpeProduct_support_card
#print axioms exists_phaseShift_coordinates
#print axioms exists_phaseProduct_coordinates
#print axioms exists_dyadicPhaseProduct_coordinates

end
end QPTL.DyadicCyclotomic
