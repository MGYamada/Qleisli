import Merge
import QleisliKernel.RInfScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

private abbrev KernelCoefficient := QleisliKernel.RInfScalar.Coefficient
private abbrev KernelPhase := QleisliKernel.RInfScalar.Phase
private abbrev KernelTerm := QleisliKernel.RInfScalar.Term
private abbrev KernelScalar := QleisliKernel.RInfScalar.Scalar
private abbrev KernelError := QleisliKernel.RInfScalar.Error

def toKernelCoefficient (value : Coefficient) : KernelCoefficient :=
  ⟨value.numerator.val, value.exponent.val⟩

def toKernelError : ScalarError → KernelError
  | .Capacity => .capacity
  | .InvalidWire => .invalidWire

private def toKernelTerms (phase : KernelPhase) :
    CoefficientAnswer → Except KernelError (List KernelTerm)
  | .Ok none => .ok []
  | .Ok (some coefficient) => .ok [⟨phase, toKernelCoefficient coefficient⟩]
  | .Err error => .error (toKernelError error)

def toKernelCoefficientResult : CoefficientAnswer → Except KernelError (Option KernelCoefficient)
  | .Ok coefficient => .ok (coefficient.map toKernelCoefficient)
  | .Err error => .error (toKernelError error)

/-- Use the shared dyadic reduction specification to compare the two normalization results. -/
theorem normalized_coefficients_agree (numerator : Int) (exponent : Nat)
    {result : CoefficientAnswer} {observed : Except KernelError (Option KernelCoefficient)}
    (rustResult : CoefficientReductionMatches numerator exponent result)
    (leanResult : QleisliKernel.RInfScalar.NormalizedCoefficientSpec numerator exponent observed) :
    observed = toKernelCoefficientResult result := by
  unfold CoefficientReductionMatches at rustResult
  unfold QleisliKernel.RInfScalar.NormalizedCoefficientSpec at leanResult
  by_cases zero : numerator = 0
  · simp only [zero, ite_true] at rustResult leanResult
    rw [rustResult]
    exact leanResult
  · simp only [zero, ite_false] at rustResult leanResult
    obtain ⟨reducedNumerator, denominator, ⟨reduced, canonical⟩, narrowed⟩ := rustResult
    have expected := leanResult ⟨reducedNumerator, denominator⟩ reduced canonical
    by_cases fits : FitsCoefficient reducedNumerator
    · rw [ite_eq_left fits] at narrowed expected
      obtain ⟨coefficient, resultEq, numeratorEq, exponentEq⟩ := narrowed
      rw [resultEq]
      simpa only [toKernelCoefficientResult, Option.map_some, toKernelCoefficient, numeratorEq, exponentEq] using expected
    · rw [ite_eq_right fits] at narrowed expected
      rw [narrowed]
      exact expected

private theorem coefficient_operation_agrees (op : Int → Int → Int) (a b : Coefficient)
    {result : CoefficientAnswer} {observed : Except KernelError (Option KernelCoefficient)}
    (rustResult : CoefficientOperation op a b result)
    (leanResult : QleisliKernel.RInfScalar.CoefficientOperationSpec op
      (toKernelCoefficient a) (toKernelCoefficient b) observed) :
    observed = toKernelCoefficientResult result := by
  simp only [QleisliKernel.RInfScalar.CoefficientOperationSpec, toKernelCoefficient] at leanResult
  unfold CoefficientOperation at rustResult
  dsimp only at rustResult leanResult
  by_cases gap : 63 < max a.exponent.val b.exponent.val - a.exponent.val ∨
      63 < max a.exponent.val b.exponent.val - b.exponent.val
  · simp only [gap, ite_true] at rustResult leanResult
    rw [rustResult]
    exact leanResult
  · simp only [gap, ite_false] at rustResult leanResult
    exact normalized_coefficients_agree _ _ rustResult leanResult

/-- The extracted Rust coefficient adder and production Lean operation agree
on the exact normalized result and typed refusal. -/
theorem extracted_coefficients_agree (a b : Coefficient) :
    add_coefficients a b ⦃ outcome =>
      QleisliKernel.RInfScalar.coefficientAddReference (toKernelCoefficient a) (toKernelCoefficient b) =
        toKernelCoefficientResult outcome ⦄ := by
  apply spec_mono (extracted_coefficient_addition a b)
  intro result rustResult
  exact coefficient_operation_agrees (· + ·) a b rustResult
    (QleisliKernel.RInfScalar.coefficientAddReference_spec _ _ a.numerator.hBounds b.numerator.hBounds)

/-- The extracted Rust coefficient subtractor and production Lean operation agree
on the exact normalized result and typed refusal. -/
theorem extracted_subtracted_coefficients_agree (a b : Coefficient) :
    subtract_coefficients a b ⦃ outcome =>
      QleisliKernel.RInfScalar.coefficientSubReference (toKernelCoefficient a) (toKernelCoefficient b) =
        toKernelCoefficientResult outcome ⦄ := by
  apply spec_mono (extracted_coefficient_subtraction a b)
  intro result rustResult
  exact coefficient_operation_agrees (· - ·) a b rustResult
    (QleisliKernel.RInfScalar.coefficientSubReference_spec _ _ a.numerator.hBounds b.numerator.hBounds)

/-- The extracted Rust coefficient operation and the public Lean operation on
equal-phase singleton supports return the same terms or the same typed error. -/
theorem extracted_and_kernel_single_phase (phase : KernelPhase) (a b : Coefficient)
    (left right : KernelScalar)
    (leftTerms : left.terms = [⟨phase, toKernelCoefficient a⟩])
    (rightTerms : right.terms = [⟨phase, toKernelCoefficient b⟩]) :
    add_coefficients a b ⦃ outcome =>
      (QleisliKernel.RInfScalar.checkedAdd left right).map QleisliKernel.RInfScalar.Scalar.terms =
        toKernelTerms phase outcome ⦄ := by
  apply spec_mono (extracted_coefficients_agree a b)
  intro outcome shared
  rw [QleisliKernel.RInfScalar.checkedAdd_single_phase_result left right phase
    (toKernelCoefficient a) (toKernelCoefficient b) leftTerms rightTerms, shared]
  cases outcome with
  | Ok coefficient => cases coefficient <;> rfl
  | Err error => cases error <;> rfl

def toKernelPhase (phase : Phase) : KernelPhase :=
  ⟨phase.numerator.val, phase.exponent.val⟩

def toKernelTerm (term : Term) : KernelTerm :=
  ⟨toKernelPhase term.phase, toKernelCoefficient term.coefficient⟩

def toKernelResult :
    core.result.Result SparseScalar ScalarError → Except KernelError (List KernelTerm)
  | .Ok terms => .ok (terms.val.map toKernelTerm)
  | .Err error => .error (toKernelError error)

/-- Public Rust and Lean sparse addition agree on mapped singleton operands
with the same phase, including cancellation and the typed capacity refusal. -/
theorem extracted_and_kernel_checked_add_single_phase (phase : Phase) (a b : Coefficient)
    (rustLeft rustRight : SparseScalar) (leanLeft leanRight : KernelScalar)
    (rustLeftTerms : rustLeft.val = [⟨phase, a⟩])
    (rustRightTerms : rustRight.val = [⟨phase, b⟩])
    (leanLeftTerms : leanLeft.terms = [toKernelTerm ⟨phase, a⟩])
    (leanRightTerms : leanRight.terms = [toKernelTerm ⟨phase, b⟩]) :
    SparseScalar.checked_add rustLeft rustRight ⦃ output =>
      (QleisliKernel.RInfScalar.checkedAdd leanLeft leanRight).map QleisliKernel.RInfScalar.Scalar.terms =
        toKernelResult output ⦄ := by
  have kernel := extracted_and_kernel_single_phase (toKernelPhase phase) a b leanLeft leanRight
    leanLeftTerms leanRightTerms
  generalize ran : add_coefficients a b = operation at kernel
  cases operation using Result.cases with
  | ret outcome =>
    have leanResult := (spec_ok _).1 kernel
    apply spec_mono (extracted_checked_add_single_phase rustLeft rustRight phase a b
      rustLeftTerms rustRightTerms outcome ran)
    intro actual observed
    cases outcome with
    | Ok coeff =>
      cases actual with
      | Err error => exact observed.elim
      | Ok value =>
        change value.val = coeff.toList.map (Term.mk phase) at observed
        rw [leanResult]
        cases coeff <;> simp [toKernelTerms, toKernelResult, observed, toKernelTerm]
    | Err expected =>
      cases actual with
      | Ok value => exact observed.elim
      | Err error =>
        change error = expected at observed
        subst error
        cases expected <;> exact leanResult
  | vis event continuation => exact ((spec_vis _ _).1 kernel).elim
  | div => exact (spec_div.1 kernel).elim

#print axioms extracted_coefficients_agree
#print axioms extracted_subtracted_coefficients_agree
#print axioms extracted_and_kernel_single_phase
#print axioms extracted_and_kernel_checked_add_single_phase

end RInfScalarResearch
