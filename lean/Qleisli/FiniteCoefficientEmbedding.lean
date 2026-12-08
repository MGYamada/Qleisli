import Qleisli.HierarchicalOperators
import Qleisli.Exact
import Qleisli.Semantics.Exact
import QleisliKernel.CoefficientParadigm
import Protocol.FiniteCodec
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exact denotation of the legacy finite coordinate bridge before sparse wire limits.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace Qleisli.FiniteCoefficientEmbedding
open QleisliKernel
open HierarchicalOperators (phase)

noncomputable def termValue (term : RInfScalar.Term) : ℂ :=
  (term.coefficient.numerator : ℂ) / (2 : ℂ) ^ term.coefficient.exponent *
    phase term.phase.numerator term.phase.exponent

private theorem phase_eighth : phase 1 3 = (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) := by
  have angle : (2 : ℂ) * Real.pi * Complex.I * 1 / (2 : ℂ)^3 =
      (↑(Real.pi / 4) : ℂ) * Complex.I := by push_cast; ring
  unfold phase
  push_cast
  rw [angle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

private theorem phase_quarter : phase 1 2 = Complex.I := by
  have angle : (2 : ℂ) * Real.pi * Complex.I * 1 / (2 : ℂ)^2 =
      (↑(Real.pi / 2) : ℂ) * Complex.I := by push_cast; ring
  unfold phase
  push_cast
  rw [angle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private theorem phase_three_eighths : phase 3 3 = (Real.sqrt 2 : ℂ) / 2 * (-1 + Complex.I) := by
  have angle : (2 : ℂ) * Real.pi * Complex.I * 3 / (2 : ℂ)^3 =
      (↑(Real.pi - Real.pi / 4) : ℂ) * Complex.I := by push_cast; ring
  unfold phase
  push_cast
  rw [angle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

private theorem rational_eq (c : QleisliKernel.Semantics.Exact.Coefficient) :
    (Qleisli.Semantics.Exact.rational c : ℂ) = (c.numerator : ℂ) / (2 : ℂ)^c.exponent := by
  unfold Qleisli.Semantics.Exact.rational
  push_cast
  rfl

private theorem aligned_value (c : QleisliKernel.Semantics.Exact.Coefficient) (k : Nat)
    (bound : c.exponent ≤ k) :
    (↑(c.numerator * (2 : Int)^(k-c.exponent)) : ℂ) / (2 : ℂ)^k =
      (Qleisli.Semantics.Exact.rational c : ℂ) := by
  have power : (2 : ℂ)^k = 2^c.exponent * 2^(k-c.exponent) := by
    rw [← pow_add, Nat.add_sub_of_le bound]
  rw [rational_eq, power]
  push_cast
  field_simp

/-- The existing finite carrier and its four sparse-basis terms have the same
complex denotation for every coordinate tuple. This is independent of the
executable sparse wire capacity and preserves the entire complex value. -/
theorem legacy_basis_denotation (s : QleisliKernel.Semantics.Exact.Scalar) :
    ((RInfScalar.legacyBasisTerms (CoefficientParadigm.finiteCoordinates s)).map termValue).sum =
      Qleisli.Semantics.Exact.scalar s := by
  let k := max s.b.exponent s.d.exponent
  let b := s.b.numerator * (2 : Int)^(k-s.b.exponent)
  let d := s.d.numerator * (2 : Int)^(k-s.d.exponent)
  change (s.a.numerator : ℂ) / (2 : ℂ)^s.a.exponent * phase 0 0 +
    ((↑(b+d) : ℂ) / (2 : ℂ)^k * phase 1 3 +
    ((s.c.numerator : ℂ) / (2 : ℂ)^s.c.exponent * phase 1 2 +
    ((↑(d-b) : ℂ) / (2 : ℂ)^k * phase 3 3 + 0))) = _
  have hb : (b : ℂ) / (2 : ℂ)^k = (Qleisli.Semantics.Exact.rational s.b : ℂ) :=
    aligned_value s.b k (Nat.le_max_left _ _)
  have hd : (d : ℂ) / (2 : ℂ)^k = (Qleisli.Semantics.Exact.rational s.d : ℂ) :=
    aligned_value s.d k (Nat.le_max_right _ _)
  have hp : phase 0 0 = 1 := by simp [phase]
  push_cast
  rw [hp, phase_eighth, phase_quarter, phase_three_eighths, add_div, sub_div, hb, hd,
    ← rational_eq, ← rational_eq]
  unfold Qleisli.Semantics.Exact.scalar
  ring

private theorem dyadicValue_eq {left right : RInfScalar.Coefficient}
    (same : left.SameValue right) :
    (left.numerator : ℂ) / (2 : ℂ)^left.exponent =
      (right.numerator : ℂ) / (2 : ℂ)^right.exponent := by
  have ne (exponent : Nat) : (2 : ℂ)^exponent ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  apply (div_eq_div_iff (ne _) (ne _)).mpr
  exact_mod_cast same

private def asFinite (value : RInfScalar.LegacyCoordinates) : QleisliKernel.Semantics.Exact.Scalar :=
  ⟨⟨value.a.numerator, value.a.exponent⟩, ⟨value.b.numerator, value.b.exponent⟩,
    ⟨value.c.numerator, value.c.exponent⟩, ⟨value.d.numerator, value.d.exponent⟩⟩

private theorem coordinate_denotation_eq {left right : RInfScalar.LegacyCoordinates}
    (same : left.SameValue right) :
    Qleisli.Semantics.Exact.scalar (asFinite left) = Qleisli.Semantics.Exact.scalar (asFinite right) := by
  simp only [Qleisli.Semantics.Exact.scalar, asFinite, rational_eq]
  rw [dyadicValue_eq same.a, dyadicValue_eq same.b, dyadicValue_eq same.c, dyadicValue_eq same.d]

private def narrowTerm (term : RInfScalar.Term) : Except RInfScalar.Error (Option RInfScalar.Term) :=
  (RInfScalar.normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent).map
    (Option.map (RInfScalar.Term.mk term.phase))

private theorem narrowTerm_denotation (term : RInfScalar.Term) (result : Option RInfScalar.Term)
    (narrowed : narrowTerm term = .ok result) :
    (result.map termValue).getD 0 = termValue term := by
  unfold narrowTerm at narrowed
  cases computed : RInfScalar.normalizedCoefficientReference
      term.coefficient.numerator term.coefficient.exponent with
  | error error => simp [computed, Except.map] at narrowed
  | ok output =>
    have value := RInfScalar.normalizedCoefficientReference_value _ _ output computed
    cases output with
    | none =>
      simp [computed, Except.map] at narrowed
      subst result
      simp [termValue, value]
    | some coefficient =>
      simp [computed, Except.map] at narrowed
      subst result
      obtain ⟨shift, exponent, numerator⟩ := value
      have same : coefficient.SameValue term.coefficient := by
        change coefficient.numerator * (2 : Int)^term.coefficient.exponent =
          term.coefficient.numerator * (2 : Int)^coefficient.exponent
        rw [← exponent, pow_add, ← numerator]
        ring
      simp [termValue, dyadicValue_eq same]

private theorem narrowed_sum (terms : List RInfScalar.Term) (result : List (Option RInfScalar.Term))
    (narrowed : terms.mapM narrowTerm = .ok result) :
    ((result.filterMap id).map termValue).sum = (terms.map termValue).sum := by
  induction terms generalizing result with
  | nil =>
    change Except.ok [] = .ok result at narrowed
    cases narrowed
    rfl
  | cons term rest ih =>
    rw [List.mapM_cons] at narrowed
    cases first : narrowTerm term with
    | error error => simp [first, bind, Except.bind] at narrowed
    | ok value =>
      cases tail : rest.mapM narrowTerm with
      | error error => simp [first, tail, bind, Except.bind] at narrowed
      | ok values =>
        simp [first, tail, bind, Except.bind, pure, Except.pure] at narrowed
        subst result
        have head := narrowTerm_denotation term value first
        have restValue := ih values tail
        cases value <;> simp_all

noncomputable def sparseDenotation (value : RInfScalar.Scalar) : ℂ :=
  (value.terms.map termValue).sum

open CoefficientParadigm (finiteCoordinates)
open RInfScalar (checkedFromLegacy)
open QleisliKernel.Semantics.Exact (Scalar)

/-- The executable conversion preserves the full complex value after
coefficient normalization, signed storage checks and removal of zero terms. -/
theorem checked_finite_denotation (value : Scalar) (result : RInfScalar.Scalar)
    (computed : checkedFromLegacy (finiteCoordinates value) = .ok result) :
    sparseDenotation result = Qleisli.Semantics.Exact.scalar value := by
  obtain ⟨normalized, same, narrowed, computedTerms, terms⟩ :=
    RInfScalar.checkedFromLegacy_terms _ _ computed
  change (RInfScalar.legacyBasisTerms normalized).mapM narrowTerm = .ok narrowed at computedTerms
  have embedded := legacy_basis_denotation (asFinite normalized)
  change ((RInfScalar.legacyBasisTerms normalized).map termValue).sum =
    Qleisli.Semantics.Exact.scalar (asFinite normalized) at embedded
  unfold sparseDenotation
  rw [terms, narrowed_sum _ _ computedTerms, embedded, coordinate_denotation_eq same]
  rfl

theorem checked_finite_zero :
    checkedFromLegacy (finiteCoordinates Scalar.zero) = .ok RInfScalar.zero := rfl

theorem checked_finite_one :
    checkedFromLegacy (finiteCoordinates Scalar.one) = .ok RInfScalar.one := rfl

theorem checked_finite_add (left right result : Scalar) (a b c : RInfScalar.Scalar)
    (added : QleisliKernel.Exact.Scalar.add left right = .ok result)
    (ha : checkedFromLegacy (finiteCoordinates left) = .ok a)
    (hb : checkedFromLegacy (finiteCoordinates right) = .ok b)
    (hc : checkedFromLegacy (finiteCoordinates result) = .ok c) :
    sparseDenotation c = sparseDenotation a + sparseDenotation b := by
  rw [checked_finite_denotation _ _ ha, checked_finite_denotation _ _ hb,
    checked_finite_denotation _ _ hc]
  exact Qleisli.Exact.scalar_add_preserves _ _ _ added

theorem checked_finite_mul (left right result : Scalar) (a b c : RInfScalar.Scalar)
    (multiplied : QleisliKernel.Exact.Scalar.mul left right = .ok result)
    (ha : checkedFromLegacy (finiteCoordinates left) = .ok a)
    (hb : checkedFromLegacy (finiteCoordinates right) = .ok b)
    (hc : checkedFromLegacy (finiteCoordinates result) = .ok c) :
    sparseDenotation c = sparseDenotation a * sparseDenotation b := by
  rw [checked_finite_denotation _ _ ha, checked_finite_denotation _ _ hb,
    checked_finite_denotation _ _ hc]
  exact Qleisli.Exact.scalar_mul_preserves _ _ _ multiplied

theorem checked_finite_conjugate (input result : Scalar) (a b : RInfScalar.Scalar)
    (conjugated : QleisliKernel.Exact.Scalar.conjugate input = .ok result)
    (ha : checkedFromLegacy (finiteCoordinates input) = .ok a)
    (hb : checkedFromLegacy (finiteCoordinates result) = .ok b) :
    sparseDenotation b = star (sparseDenotation a) := by
  rw [checked_finite_denotation _ _ ha, checked_finite_denotation _ _ hb]
  exact Qleisli.Exact.scalar_conjugate_preserves _ _ conjugated

theorem checked_finite_equality_iff (left right : Scalar) (a b : RInfScalar.Scalar)
    (leftValid : QleisliKernel.Exact.Scalar.valid left = true)
    (rightValid : QleisliKernel.Exact.Scalar.valid right = true)
    (ha : checkedFromLegacy (finiteCoordinates left) = .ok a)
    (hb : checkedFromLegacy (finiteCoordinates right) = .ok b) :
    (left == right) = true ↔ sparseDenotation a = sparseDenotation b := by
  rw [checked_finite_denotation _ _ ha, checked_finite_denotation _ _ hb]
  exact Qleisli.Exact.scalar_equality_iff _ _ leftValid rightValid

private def legacyCapacityWitness : Scalar :=
  ⟨⟨0, 0⟩, ⟨2 ^ 62, 0⟩, ⟨0, 0⟩, ⟨2 ^ 62, 0⟩⟩

/-- Two in-range legacy coefficients can produce an exact eighth-root
coefficient outside the signed sparse wire cap during the basis change. -/
theorem legacy_level_three_does_not_imply_sparse_capacity :
    ∃ value : Scalar, QleisliKernel.Exact.Scalar.valid value = true ∧
      CoefficientParadigm.finiteAdmitted .r3 value ∧
      checkedFromLegacy (finiteCoordinates value) = .error .capacity :=
  ⟨legacyCapacityWitness, rfl, CoefficientParadigm.finite_admitted _ _, rfl⟩

private def legacyCapacityMatrixWire : String :=
  r#"{"format":"qleisli.finite-matrix","version":1,"domain":"zeta8-dyadic-v1","rows":1,"cols":1,
      "entries":[[{"numerator":"0","denominator_bits":0},{"numerator":"4611686018427387904","denominator_bits":0},
                  {"numerator":"0","denominator_bits":0},{"numerator":"4611686018427387904","denominator_bits":0}]]}"#

#guard match ((Protocol.FiniteCodec.readMatrix legacyCapacityMatrixWire).run 4).1 with
  | .ok matrix => matrix.rows == 1 && matrix.cols == 1 && matrix.entries == [legacyCapacityWitness]
  | .error _ => false

#print axioms legacy_basis_denotation
#print axioms checked_finite_denotation
#print axioms checked_finite_add
#print axioms checked_finite_mul
#print axioms checked_finite_conjugate
#print axioms checked_finite_equality_iff
#print axioms legacy_level_three_does_not_imply_sparse_capacity

end Qleisli.FiniteCoefficientEmbedding
