/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.CoefficientDomain
import QPTL.RInfScalar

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

private theorem complexRoot_pow_half (level : ℕ) : complexRoot level ^ (2 ^ level) = -1 := by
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

end
end QPTL.DyadicCyclotomic
