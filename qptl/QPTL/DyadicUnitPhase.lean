/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.RInfCanonical
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-! Classification of unit-modulus values in the dyadic cyclotomic ring. -/
namespace QPTL.DyadicCyclotomic

open NumberField RInfScalar
open scoped ComplexConjugate

/-- Test the complete canonical sparse list for a single coefficient of
    absolute value one. -/
def unitPhaseTest (scalar : Scalar) : Bool :=
  match scalar.terms with
  | [term] => term.coefficient.exponent == 0 &&
    (term.coefficient.numerator == 1 || term.coefficient.numerator == -1)
  | _ => false

noncomputable section

/-- For a prime fixed up to a unit, divisibility of an element times its
image by the prime to power `2 * exponent` implies divisibility of the
element by the prime to power `exponent`. -/
private theorem pow_dvd_of_pow_dvd_mul_equiv {R : Type*} [CommRing R] [IsDomain R]
    (equiv : R ≃+* R) {prime : R} (primeWitness : Prime prime)
    (fixed : Associated prime (equiv prime)) (exponent : ℕ) (value : R)
    (divides : prime ^ (2 * exponent) ∣ value * equiv value) : prime ^ exponent ∣ value := by
  induction exponent generalizing value with
  | zero => simp
  | succ exponent inductionHypothesis =>
    have oneDivides : prime ∣ prime ^ (2 * (exponent + 1)) := dvd_pow_self _ (by omega)
    have step : prime ∣ value := by
      rcases primeWitness.dvd_mul.mp (oneDivides.trans divides) with found | image
      · exact found
      · exact (map_dvd_iff equiv).mp (fixed.dvd_iff_dvd_left.mp image)
    obtain ⟨cofactor, rfl⟩ := step
    obtain ⟨unit, moved⟩ := fixed
    have factored : Associated (prime ^ 2 * (cofactor * equiv cofactor))
        ((prime * cofactor) * equiv (prime * cofactor)) := by
      refine ⟨unit, ?_⟩
      rw [map_mul, ← moved, pow_two]
      ac_rfl
    have splitExponent : 2 * (exponent + 1) = 2 + 2 * exponent := by omega
    rw [← factored.dvd_iff_dvd_right, splitExponent, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ primeWitness.ne_zero)] at divides
    have reduced := inductionHypothesis cofactor divides
    simpa only [pow_succ', mul_assoc] using mul_dvd_mul_left prime reduced

/-- Clearing a denominator supported at a conjugation-stable prime shows
that a norm-one fraction lies in the original ring. -/
private theorem exists_ring_value_of_norm_one {R K : Type*} [CommRing R] [IsDomain R] [CommRing K] [IsDomain K]
    (embed : R →+* K) (injective : Function.Injective embed)
    (conjR : R ≃+* R) (conjK : K ≃+* K)
    (commutes : ∀ a : R, embed (conjR a) = conjK (embed a))
    {prime : R} (primeWitness : Prime prime) (fixed : Associated prime (conjR prime))
    (exponent : ℕ) (denominator : R) (supports : Associated denominator (prime ^ exponent))
    (rationalDenominator : conjR denominator = denominator)
    (numerator : R) (value : K)
    (cleared : embed numerator = embed denominator * value)
    (norm : value * conjK value = 1) : ∃ result : R, embed result = value := by
  have conjCleared : embed (conjR numerator) = embed denominator * conjK value := by
    rw [commutes, cleared, map_mul, ← commutes, rationalDenominator]
  have normNumerator : numerator * conjR numerator = denominator ^ 2 := by
    apply injective
    rw [map_mul, cleared, conjCleared, mul_mul_mul_comm, norm, mul_one, map_pow, pow_two]
  have factor := pow_dvd_pow_of_dvd supports.dvd' 2
  rw [← pow_mul, Nat.mul_comm, ← normNumerator] at factor
  have divides := pow_dvd_of_pow_dvd_mul_equiv conjR primeWitness fixed exponent numerator factor
  obtain ⟨result, rfl⟩ := supports.dvd_iff_dvd_left.mpr divides
  have nonzero : embed denominator ≠ 0 := by
    intro zero
    have impossible : denominator = 0 := injective (zero.trans (map_zero embed).symm)
    exact (supports.ne_zero_iff.mpr (pow_ne_zero exponent primeWitness.ne_zero)) impossible
  exact ⟨result, mul_left_cancel₀ nonzero ((map_mul embed denominator result).symm.trans cleared)⟩

/-- In a cyclotomic field of 2-power conductor greater than two, a norm-one
element whose denominator is a power of two is an actual power of the root. -/
private theorem exists_pow_of_norm_one_dyadic {K : Type*} [Field K] [NumberField K] (level : ℕ)
    [IsCyclotomicExtension {2 ^ (level + 2)} ℚ K] {root : K}
    (primitive : IsPrimitiveRoot root (2 ^ (level + 2)))
    (value : K) (denomExponent : ℕ) (numerator : 𝓞 K)
    (cleared : (numerator : K) = (2 : K) ^ denomExponent * value)
    (φ : K →+* ℂ) (norm : φ value * conj (φ value) = 1) :
    ∃ index < 2 ^ (level + 2), root ^ index = value := by
  let _ : NeZero (2 ^ (level + 2) : ℕ) := ⟨by positivity⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : IsCMField K := IsCyclotomicExtension.Rat.isCMField K
    (S := ({2 ^ (level + 2)} : Set ℕ)) ⟨2 ^ (level + 2), rfl, by
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ level + 2 by omega)
      exact Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) bound⟩
  let conjugation := (IsCMField.complexConj K).toRingEquiv
  let conjugationInteger := IsCMField.ringOfIntegersComplexConj K
  let π : 𝓞 K := primitive.toInteger - 1
  have prime : Prime π := primitive.zeta_sub_one_prime
  have primeFixed : Associated π (conjugationInteger π) :=
    primitive.toInteger_isPrimitiveRoot.associated_sub_one_map_sub_one conjugationInteger
  have ramified : Associated (2 : 𝓞 K) (π ^ Module.finrank ℚ K) := by
    apply Ideal.span_singleton_eq_span_singleton.mp
    have factors := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow 2 (level + 1) primitive
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow] at factors
    simpa [π] using factors
  have normK : value * conjugation value = 1 := by
    apply φ.injective
    rw [map_mul, map_one, AlgEquiv.coe_toRingEquiv, IsCMField.complexEmbedding_complexConj]
    exact norm
  have denominator : Associated ((2 : 𝓞 K) ^ denomExponent)
      (π ^ (Module.finrank ℚ K * denomExponent)) := by
    rw [pow_mul]
    exact ramified.pow_pow
  have clearedK : (algebraMap (𝓞 K) K) numerator =
      (algebraMap (𝓞 K) K) ((2 : 𝓞 K) ^ denomExponent) * value := by
    rw [map_pow, map_ofNat]
    exact cleared
  obtain ⟨integer, original⟩ := exists_ring_value_of_norm_one (algebraMap (𝓞 K) K)
    RingOfIntegers.coe_injective conjugationInteger.toRingEquiv conjugation (fun _ => rfl)
    prime primeFixed _ _ denominator (by rw [map_pow, map_ofNat]) numerator value clearedK normK
  have unitEquation : integer * conjugationInteger integer = 1 := by
    apply RingOfIntegers.coe_injective (K := K)
    rw [map_mul, map_one]
    change (integer : K) * conjugation (integer : K) = 1
    rw [show (integer : K) = value from original]
    exact normK
  let asUnit : (𝓞 K)ˣ :=
    ⟨integer, conjugationInteger integer, unitEquation, by rw [mul_comm, unitEquation]⟩
  have torsion : asUnit ∈ NumberField.Units.torsion K := by
    apply (NumberField.Units.mem_torsion K).mpr
    intro w
    change w (integer : K) = 1
    rw [show (integer : K) = value from original, ← InfinitePlace.norm_embedding_eq]
    let embedding := w.embedding
    have square := congrArg embedding normK
    rw [map_mul, map_one, AlgEquiv.coe_toRingEquiv, IsCMField.complexEmbedding_complexConj] at square
    rw [Complex.mul_conj'] at square
    have realSquare : ‖embedding value‖ ^ 2 = 1 := by exact_mod_cast square
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using realSquare)
  have order : NumberField.Units.torsionOrder K = 2 ^ (level + 2) := by
    have even : Even (2 ^ (level + 2) : ℕ) := even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 2 ^ (level + 2)) (K := K), ite_eq_left even]
  have power := NumberField.Units.pow_torsionOrder_eq_one K torsion
  rw [order] at power
  apply primitive.eq_pow_of_pow_eq_one
  have evaluated := congrArg (fun u : (𝓞 K)ˣ => (u : K)) power
  simpa [asUnit, show (integer : K) = value from original] using evaluated

private def rootField (level : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {complexRoot (level + 1)}

private theorem rootField_cyclotomic (level : ℕ) :
    IsCyclotomicExtension {2 ^ (level + 2)} ℚ (rootField level) := by
  let _ : NeZero (2 ^ (level + 2) : ℕ) := ⟨by positivity⟩
  have ζ := complexRoot_primitive (level + 1)
  have algebraic : IsAlgebraic ℚ (complexRoot (level + 1)) :=
    ((ζ.isIntegral (Nat.two_pow_pos _)).tower_top (A := ℚ)).isAlgebraic
  change IsCyclotomicExtension {2 ^ (level + 2)} ℚ (rootField level).toSubalgebra
  unfold rootField
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic algebraic]
  exact ζ.adjoin_isCyclotomicExtension ℚ

private def fieldRoot (level : ℕ) : rootField level :=
  ⟨complexRoot (level + 1), IntermediateField.subset_adjoin ℚ _ rfl⟩

private theorem fieldRoot_primitive (level : ℕ) :
    IsPrimitiveRoot (fieldRoot level) (2 ^ (level + 2)) :=
  (IsPrimitiveRoot.map_iff_of_injective (rootField level).subtype.injective).mp
    (complexRoot_primitive (level + 1))

private def integersToComplex (level : ℕ) : (𝓞 (rootField level)) →+* ℂ :=
  (rootField level).subtype.comp (algebraMap (𝓞 (rootField level)) (rootField level))

private theorem coefficientToComplex_value (num : ℤ) (exponent : ℕ) :
    coefficientToComplex (coefficient num exponent) = (num : ℂ) / 2 ^ exponent := by
  simp [coefficientToComplex, coefficient]

private def evaluateTerm (term : Term) : ℂ :=
  coefficientToComplex (coefficient term.coefficient.numerator term.coefficient.exponent) *
    phaseEvaluation term.phase

private theorem clear_dyadic_terms (level : ℕ) (terms : List Term)
    (fits : ∀ term ∈ terms, term.phase.exponent ≤ level + 2) :
    ∃ exponent : ℕ, ∃ cleared : 𝓞 (rootField level),
      integersToComplex level cleared = (2 : ℂ) ^ exponent * (terms.map evaluateTerm).sum := by
  induction terms with
  | nil => exact ⟨0, 0, by simp⟩
  | cons term terms ih =>
    obtain ⟨exponent, cleared, tailValue⟩ := ih
      (fun next member => fits next (List.mem_cons_of_mem _ member))
    let ζ := (fieldRoot_primitive level).toInteger
    let numerator : 𝓞 (rootField level) :=
      (term.coefficient.numerator : 𝓞 (rootField level)) *
        ζ ^ term.phase.numeratorAtLevel (level + 1)
    have termValue : integersToComplex level numerator =
        (term.coefficient.numerator : ℂ) * phaseEvaluation term.phase := by
      dsimp only [numerator]
      rw [map_mul, map_intCast, map_pow, phaseEvaluation_atLevel term.phase (level + 1)
        (fits term List.mem_cons_self)]
      rfl
    refine ⟨term.coefficient.exponent + exponent,
        2 ^ exponent * numerator + 2 ^ term.coefficient.exponent * cleared, ?_⟩
    simp only [map_add, map_mul, map_pow, map_ofNat, termValue, tailValue,
      List.map_cons, List.sum_cons, evaluateTerm, coefficientToComplex_value, pow_add]
    field_simp

private theorem termList_eq_root_pow (terms : List Term)
    (valid : ∀ term ∈ terms, term.phase.valid = true) (value : ℂ)
    (evaluation : (terms.map evaluateTerm).sum = value) (norm : value * conj value = 1) :
    ∃ level index : ℕ, index < 2 ^ (level + 1) ∧
      value = complexRoot level ^ index := by
  have allValid : ∀ phase ∈ terms.map Term.phase, phase.valid = true := by
    intro phase member
    obtain ⟨term, found, rfl⟩ := List.mem_map.mp member
    exact valid term found
  obtain ⟨level, fits⟩ := Phase.exists_common_level (terms.map Term.phase) allValid
  let _ := rootField_cyclotomic level
  let _ : NumberField (rootField level) :=
    IsCyclotomicExtension.numberField {2 ^ (level + 2)} ℚ (rootField level)
  let φ : rootField level →+* ℂ := (rootField level).subtype
  obtain ⟨exponent, numerator, cleared⟩ := clear_dyadic_terms level terms
    (fun term member => Nat.le_succ_of_le (fits term.phase (List.mem_map_of_mem member)).1)
  rw [evaluation] at cleared
  let x : rootField level := (numerator : rootField level) / (2 : rootField level) ^ exponent
  have evaluates : φ x = value := by
    dsimp only [x]
    rw [map_div₀ φ, map_pow, map_ofNat]
    apply (div_eq_iff (pow_ne_zero _ (by norm_num))).mpr
    rw [mul_comm]
    exact cleared
  have clearedX : (numerator : rootField level) = (2 : rootField level) ^ exponent * x := by
    apply φ.injective
    rw [map_mul, map_pow, map_ofNat, evaluates]
    exact cleared
  obtain ⟨index, within, power⟩ := exists_pow_of_norm_one_dyadic level
    (fieldRoot_primitive level) x exponent numerator clearedX φ (by simpa only [evaluates] using norm)
  refine ⟨level + 1, index, within, ?_⟩
  have evaluated := congrArg φ power
  rw [map_pow, evaluates] at evaluated
  exact evaluated.symm

private theorem rootPow_mul_conj_eq_one (level index : ℕ) :
    complexRoot level ^ index * conj (complexRoot level ^ index) = 1 := by
  rw [Complex.mul_conj', norm_pow, (complexRoot_primitive level).norm'_eq_one (by positivity)]
  simp

private theorem exists_coefficient (value : dyadicRationals) :
    ∃ numerator : ℤ, ∃ exponent : ℕ, coefficient numerator exponent = value := by
  obtain ⟨rational, belongs⟩ := value
  have representation : ∃ n : ℤ, ∃ e : ℕ, rational = (n : ℚ) / 2 ^ e := by
    refine Subring.closure_induction (s := {(1 / 2 : ℚ)})
      (p := fun q _ => ∃ n : ℤ, ∃ e : ℕ, q = (n : ℚ) / 2 ^ e) ?_ ?_ ?_ ?_ ?_ ?_ belongs
    · intro x member
      have equal : x = (1 / 2 : ℚ) := Set.mem_singleton_iff.mp member
      subst x
      exact ⟨1, 1, by norm_num⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · intro x y _ _ hx hy
      obtain ⟨n, e, rfl⟩ := hx
      obtain ⟨m, f, rfl⟩ := hy
      refine ⟨n * 2 ^ f + m * 2 ^ e, e + f, ?_⟩
      push_cast
      rw [pow_add]
      field_simp
    · intro x _ hx
      obtain ⟨n, e, rfl⟩ := hx
      exact ⟨-n, e, by simp [neg_div]⟩
    · intro x y _ _ hx hy
      obtain ⟨n, e, rfl⟩ := hx
      obtain ⟨m, f, rfl⟩ := hy
      refine ⟨n * m, e + f, ?_⟩
      rw [Int.cast_mul, pow_add, div_mul_div_comm]
  obtain ⟨n, e, equation⟩ := representation
  exact ⟨n, e, Subtype.ext equation.symm⟩

private theorem exists_termList (value : rInfinity) :
    ∃ terms : List Term, (∀ term ∈ terms, term.phase.valid = true) ∧
      (terms.map evaluateTerm).sum = (value : ℂ) := by
  classical
  let coordinates := rInfinityBasis.repr value
  let numerator (key : CanonicalPhase) := (exists_coefficient (coordinates key)).choose
  let exponent (key : CanonicalPhase) := (exists_coefficient (coordinates key)).choose_spec.choose
  let entry (key : CanonicalPhase) : Term := ⟨key.val, ⟨numerator key, exponent key⟩⟩
  let terms := coordinates.support.toList.map entry
  have coefficientEq (key : CanonicalPhase) :
      coefficient (numerator key) (exponent key) = coordinates key :=
    (exists_coefficient (coordinates key)).choose_spec.choose_spec
  refine ⟨terms, ?_, ?_⟩
  · intro term member
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
    exact key.property
  · change ((coordinates.support.toList.map entry).map evaluateTerm).sum = (value : ℂ)
    rw [List.map_map, Finset.sum_map_toList]
    have valueEq := congrArg rInfinity.val (rInfinityBasis.linearCombination_repr value)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at valueEq
    change coordinates.support.sum (evaluateTerm ∘ entry) = rInfinity.val value
    rw [← valueEq]
    apply Finset.sum_congr rfl
    intro key _
    change coefficientToComplex (coefficient (numerator key) (exponent key)) *
      phaseEvaluation key.val = _
    rw [coefficientEq key, map_smul]
    change coefficientToComplex (coordinates key) * phaseEvaluation key.val =
      coordinates key • (rInfinityBasis key : ℂ)
    rw [rInfinityBasis_value, Algebra.smul_def]
    rfl

/-- A value in the dyadic cyclotomic ring has unit modulus exactly when it
    is a dyadic phase. The exponent range covers a whole turn. -/
theorem rInfinity_mul_conj_eq_one_iff (value : rInfinity) :
    (value : ℂ) * conj (value : ℂ) = 1 ↔
      ∃ level index : ℕ, index < 2 ^ (level + 1) ∧
        (value : ℂ) = complexRoot level ^ index := by
  constructor
  · intro norm
    obtain ⟨terms, valid, evaluation⟩ := exists_termList value
    exact termList_eq_root_pow terms valid value evaluation norm
  · rintro ⟨level, index, _, evaluation⟩
    rw [evaluation]
    exact rootPow_mul_conj_eq_one level index

/-- The unit-modulus elements are precisely the exponentials of dyadic turns. -/
theorem rInfinity_unit_iff_dyadic_turn (value : rInfinity) :
    (value : ℂ) * conj (value : ℂ) = 1 ↔
      ∃ numerator : ℤ, ∃ exponent : ℕ, (value : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * ((numerator : ℂ) / 2 ^ exponent)) := by
  constructor
  · intro unit
    obtain ⟨level, index, _, evaluation⟩ := (rInfinity_mul_conj_eq_one_iff value).mp unit
    refine ⟨index, level + 1, evaluation.trans ?_⟩
    simpa [phaseEvaluation, Phase.numeratorAtLevel] using
      (phaseEvaluation_atLevel ⟨index, level + 1⟩ level (Nat.le_refl _)).symm
  · rintro ⟨numerator, exponent, evaluation⟩
    let angle : ℝ := 2 * Real.pi * ((numerator : ℝ) / 2 ^ exponent)
    have argument : 2 * (Real.pi : ℂ) * Complex.I * ((numerator : ℂ) / 2 ^ exponent) =
        (angle : ℂ) * Complex.I := by
      unfold angle
      push_cast
      ring
    rw [evaluation, argument, Complex.mul_conj', Complex.norm_exp]
    simp [Complex.mul_re]

private def signedCoefficient (negative : Bool) : Coefficient :=
  ⟨if negative then -1 else 1, 0⟩

private def signedPhase (key : CanonicalPhase) (negative : Bool) : Scalar :=
  ofTerms [⟨key.val, signedCoefficient negative⟩]
    (by cases negative <;> simp [key.property, signedCoefficient, Coefficient.valid]) (by simp)

private theorem signedPhase_canonical (key : CanonicalPhase) (negative : Bool) :
    (signedPhase key negative).Canonical := by
  unfold signedPhase
  exact ofTerms_canonical _ _ _

private theorem signedPhase_evaluation (key : CanonicalPhase) (negative : Bool) :
    scalarEvaluation (signedPhase key negative) =
      if negative then -phaseEvaluation key.val else phaseEvaluation key.val := by
  change coefficientToComplex (coefficient (signedCoefficient negative).numerator 0) *
      phaseEvaluation key.val + 0 = _
  cases negative <;> simp [signedCoefficient, coefficientToComplex_value]

private theorem unitPhaseTest_signedPhase (scalar : Scalar) (canonical : scalar.Canonical)
    (key : CanonicalPhase) (negative : Bool)
    (evaluation : scalarEvaluation scalar = scalarEvaluation (signedPhase key negative)) :
    unitPhaseTest scalar = true := by
  have terms := (scalarEvaluation_eq_iff_terms scalar (signedPhase key negative)
    canonical (signedPhase_canonical key negative)).mp evaluation
  rw [unitPhaseTest, terms]
  cases negative <;> rfl

/-- A canonical list passes the unit-phase test exactly when its complex
    value has unit modulus. No multiplication of the sparse list is needed
    to run the test. -/
theorem unitPhaseTest_iff (scalar : Scalar) (canonical : scalar.Canonical) :
    unitPhaseTest scalar = true ↔
      scalarEvaluation scalar * conj (scalarEvaluation scalar) = 1 := by
  constructor
  · intro pass
    cases terms : scalar.terms with
    | nil => simp [unitPhaseTest, terms] at pass
    | cons term tail =>
      cases tail with
      | cons next rest => simp [unitPhaseTest, terms] at pass
      | nil =>
        have unitCoeff : term.coefficient.exponent = 0 ∧
            (term.coefficient.numerator = 1 ∨ term.coefficient.numerator = -1) := by
          simpa [unitPhaseTest, terms] using pass
        have value : scalarEvaluation scalar =
            coefficientToComplex (coefficient term.coefficient.numerator term.coefficient.exponent) *
              phaseEvaluation term.phase := by
          unfold scalarEvaluation
          rw [terms]
          change _ + 0 = _
          rw [add_zero]
          rfl
        have phaseNorm : phaseEvaluation term.phase * conj (phaseEvaluation term.phase) = 1 := by
          rw [phaseEvaluation_atLevel term.phase term.phase.exponent (Nat.le_succ _)]
          exact rootPow_mul_conj_eq_one _ _
        rw [value, coefficientToComplex_value, unitCoeff.1]
        rcases unitCoeff.2 with positive | negative <;> simp [*, map_neg]
  · intro norm
    obtain ⟨level, index, upper, value⟩ := termList_eq_root_pow scalar.terms
      (fun term member => (canonical.validTerms term member).1) (scalarEvaluation scalar) rfl norm
    by_cases lower : index < 2 ^ level
    · let key := canonicalPhaseEmbedding level level le_rfl ⟨index, lower⟩
      apply unitPhaseTest_signedPhase scalar canonical key false
      rw [signedPhase_evaluation, value]
      change complexRoot level ^ index = phaseEvaluation key.val
      exact (evaluate_canonicalPhaseEmbedding level level le_rfl ⟨index, lower⟩).symm
    · have reduced : index - 2 ^ level < 2 ^ level := by rw [pow_succ] at upper; omega
      let key := canonicalPhaseEmbedding level level le_rfl ⟨index - 2 ^ level, reduced⟩
      apply unitPhaseTest_signedPhase scalar canonical key true
      rw [signedPhase_evaluation, value]
      change complexRoot level ^ index = -phaseEvaluation key.val
      have split : index = 2 ^ level + (index - 2 ^ level) := by omega
      nth_rewrite 1 [split]
      rw [pow_add, complexRoot_pow_half, neg_one_mul]
      exact congrArg Neg.neg
        (evaluate_canonicalPhaseEmbedding level level le_rfl ⟨index - 2 ^ level, reduced⟩).symm

#print axioms unitPhaseTest_iff
#print axioms rInfinity_unit_iff_dyadic_turn

end
end QPTL.DyadicCyclotomic
