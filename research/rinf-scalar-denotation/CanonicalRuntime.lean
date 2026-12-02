/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QleisliKernel.RInfScalar
import QPTL.RInfCanonical

/-! Compare the actual production scalar with the QPTL exact coefficient model. -/
namespace RInfScalarDenotation

set_option autoImplicit false

open QleisliKernel.RInfScalar QPTL.DyadicCyclotomic

private def asPhase (phase : Phase) : QPTL.RInfScalar.Phase :=
  ⟨phase.numerator, phase.exponent⟩

private def asCoefficient (coefficient : Coefficient) : QPTL.RInfScalar.Coefficient :=
  ⟨coefficient.numerator, coefficient.exponent⟩

private def asTerm (term : Term) : QPTL.RInfScalar.Term :=
  ⟨asPhase term.phase, asCoefficient term.coefficient⟩

private theorem asTerm_injective : Function.Injective asTerm := by
  intro left right equal
  obtain ⟨⟨leftPhase, leftPhaseExponent⟩, ⟨leftNumerator, leftExponent⟩⟩ := left
  obtain ⟨⟨rightPhase, rightPhaseExponent⟩, ⟨rightNumerator, rightExponent⟩⟩ := right
  simpa [asTerm, asPhase, asCoefficient] using equal

private def asScalar (scalar : Scalar) (canonical : scalar.Canonical) : QPTL.RInfScalar.Scalar := by
  refine QPTL.RInfScalar.ofTerms (scalar.terms.map asTerm) ?_ ?_
  · apply List.all_eq_true.mpr
    intro term member
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp member
    simpa only [Bool.and_eq_true] using canonical.validTerms original found
  · rw [List.pairwise_map]
    exact canonical.increasing

private theorem asScalar_terms (scalar : Scalar) (canonical : scalar.Canonical) :
    (asScalar scalar canonical).terms = scalar.terms.map asTerm := rfl

private theorem asScalar_canonical (scalar : Scalar) (canonical : scalar.Canonical) :
    (asScalar scalar canonical).Canonical := by
  unfold asScalar
  apply QPTL.RInfScalar.ofTerms_canonical

/-- The fixed complex evaluation of the terms stored by the production Lean scalar. -/
noncomputable def evaluation (scalar : Scalar) : ℂ :=
  (scalar.terms.map fun term =>
    coefficientToComplex (coefficient term.coefficient.numerator term.coefficient.exponent) *
      phaseEvaluation (asPhase term.phase)).sum

theorem evaluation_zero : evaluation zero = 0 := rfl

theorem evaluation_one : evaluation one = 1 := by
  simp [evaluation, one_terms, asPhase, phaseEvaluation, coefficientToComplex, coefficient]

private theorem evaluation_asScalar (scalar : Scalar) (canonical : scalar.Canonical) :
    scalarEvaluation (asScalar scalar canonical) = evaluation scalar := by
  unfold scalarEvaluation evaluation
  rw [asScalar_terms, List.map_map]
  rfl

/-- On canonical inputs, complex evaluation reflects the actual production term list. -/
theorem evaluation_eq_iff_terms (left right : Scalar)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical) :
    evaluation left = evaluation right ↔ left.terms = right.terms := by
  rw [← evaluation_asScalar left leftCanonical, ← evaluation_asScalar right rightCanonical,
    scalarEvaluation_eq_iff_terms _ _ (asScalar_canonical left leftCanonical) (asScalar_canonical right rightCanonical),
    asScalar_terms, asScalar_terms]
  exact (List.map_injective_iff.mpr asTerm_injective).eq_iff

/-- Successful wire reads inherit exact complex equality of their stored terms. -/
theorem decoded_evaluation_eq_iff_terms (leftWire rightWire : String) (left right : Scalar)
    (leftDecoded : decode leftWire = .ok left) (rightDecoded : decode rightWire = .ok right) :
    evaluation left = evaluation right ↔ left.terms = right.terms :=
  evaluation_eq_iff_terms left right
    (decode_canonical leftWire left leftDecoded) (decode_canonical rightWire right rightDecoded)

#print axioms evaluation_eq_iff_terms
#print axioms decoded_evaluation_eq_iff_terms
#print axioms evaluation_one

end RInfScalarDenotation
