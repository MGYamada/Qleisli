import SingletonAddition

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

open QleisliKernel

private abbrev KernelAnswer := Except RInfScalar.Error (List RInfScalar.Term)

private def mapReferenceAnswer : ReferenceAnswer → KernelAnswer
  | .Ok terms => .ok (terms.map toKernelTerm)
  | .Err error => .error (toKernelError error)

private def finishKernelReference (accumulator : List RInfScalar.Term)
    (answer : KernelAnswer) : KernelAnswer := do
  let tail ← answer
  let terms := accumulator ++ tail
  if 4096 < terms.length then .error .capacity else .ok terms

private theorem reference_finish_agrees (terms : List Term) :
    mapReferenceAnswer (referenceFinish terms) = finishKernelReference [] (.ok (terms.map toKernelTerm)) := by
  have cap : MAX_TERMS.val = 4096 := by
    unfold MAX_TERMS
    scalar_tac
  simp only [referenceFinish, finishKernelReference, List.nil_append, List.length_map,
    Bind.bind, Except.bind, cap]
  split <;> rfl

private theorem reference_finish_appended (accumulator left right : List Term) :
    mapReferenceAnswer (referenceFinish (accumulator ++ left ++ right)) =
      finishKernelReference (accumulator.map toKernelTerm)
        (.ok (left.map toKernelTerm ++ right.map toKernelTerm)) := by
  rw [reference_finish_agrees, List.map_append, List.map_append]
  simp only [finishKernelReference, Bind.bind, Except.bind, List.nil_append, List.append_assoc]

private theorem prepend_before_finish (accumulator front : List RInfScalar.Term) (tail : KernelAnswer) :
    finishKernelReference (accumulator ++ front) tail =
      finishKernelReference accumulator (tail.map (front ++ ·)) := by
  cases tail <;> simp [finishKernelReference, Except.map, Bind.bind, Except.bind, List.append_assoc]

private theorem list_references_agree (fuel : Nat) (left right accumulator : List Term) :
    Std.bind (referenceMerge fuel left right accumulator) (fun answer => .ok (mapReferenceAnswer answer)) =
      .ok (finishKernelReference (accumulator.map toKernelTerm)
        (RInfScalar.mergeReference fuel (left.map toKernelTerm) (right.map toKernelTerm))) := by
  induction fuel generalizing left right accumulator with
  | zero =>
    simp only [referenceMerge, RInfScalar.mergeReference, Std.bind_ok]
    exact congrArg Result.ok (reference_finish_appended accumulator left right)
  | succ fuel ih =>
    cases left with
    | nil =>
      simpa only [referenceMerge, RInfScalar.mergeReference, Std.bind_ok, List.map_nil, List.nil_append]
        using congrArg Result.ok (reference_finish_appended accumulator [] right)
    | cons a leftTail =>
      cases right with
      | nil =>
        simpa only [referenceMerge, RInfScalar.mergeReference, Std.bind_ok, List.map_nil, List.map_cons, List.append_nil]
          using congrArg Result.ok (reference_finish_appended accumulator (a :: leftTail) [])
      | cons b rightTail =>
        have phaseEq :
            compare ((toKernelTerm a).phase.numerator * 2 ^ (toKernelTerm b).phase.exponent)
              ((toKernelTerm b).phase.numerator * 2 ^ (toKernelTerm a).phase.exponent) =
                phaseCompare a.phase b.phase := rfl
        simp only [referenceMerge, List.map_cons, RInfScalar.mergeReference, phaseEq]
        cases order : phaseCompare a.phase b.phase with
        | lt =>
          simp only [mergeStep, order, Std.bind_ok, List.drop_succ_cons, List.drop_zero, Option.toList]
          rw [ih]
          simp only [List.map_append, List.map_cons, List.map_nil]
          exact congrArg Result.ok (prepend_before_finish _ [_] _)
        | gt =>
          simp only [mergeStep, order, Std.bind_ok, List.drop_succ_cons, List.drop_zero, Option.toList]
          rw [ih]
          simp only [List.map_append, List.map_cons, List.map_nil]
          exact congrArg Result.ok (prepend_before_finish _ [_] _)
        | eq =>
          obtain ⟨result, calculated, kernelCalculated⟩ := spec_returns
            (extracted_coefficients_agree a.coefficient b.coefficient)
          change RInfScalar.coefficientAddReference (toKernelTerm a).coefficient
            (toKernelTerm b).coefficient = toKernelCoefficientResult result at kernelCalculated
          simp only [mergeStep, order, calculated, Std.bind_ok, kernelCalculated]
          cases result with
          | Err error =>
            simp only [pure, Std.bind_ok, toKernelCoefficientResult, Bind.bind, Except.bind,
              finishKernelReference, mapReferenceAnswer]
          | Ok coefficient =>
            cases coefficient with
            | none =>
              simp only [pure, Std.bind_ok, Option.map_none, Option.toList, List.append_nil,
                List.drop_succ_cons, List.drop_zero, toKernelCoefficientResult,
                Bind.bind, Except.bind, Except.pure, List.map_nil]
              rw [ih]
              cases RInfScalar.mergeReference fuel (leftTail.map toKernelTerm) (rightTail.map toKernelTerm) <;> rfl
            | some coefficient =>
              simp only [pure, Std.bind_ok, Option.map_some, Option.toList, List.drop_succ_cons,
                List.drop_zero, toKernelCoefficientResult, Bind.bind, Except.bind, Except.pure]
              rw [ih]
              cases RInfScalar.mergeReference fuel (leftTail.map toKernelTerm) (rightTail.map toKernelTerm) <;>
                simp [finishKernelReference, Bind.bind, Except.bind, List.map_append, List.append_assoc, toKernelTerm]

private theorem map_reference_matches (expected : ReferenceAnswer)
    (actual : core.result.Result SparseScalar ScalarError) (matched : MergeMatches expected actual) :
    mapReferenceAnswer expected = toKernelResult actual := by
  cases expected with
  | Ok terms =>
    cases actual with
    | Err error => exact matched.elim
    | Ok result =>
      change result.val = terms at matched
      simp only [mapReferenceAnswer, toKernelResult, matched]
  | Err expected =>
    cases actual with
    | Ok result => exact matched.elim
    | Err actual =>
      change actual = expected at matched
      subst actual
      cases expected <;> rfl

/-- On corresponding term lists whose combined size fits the Rust index type,
the public Rust model and production Lean adder return identical mapped
coordinates or the same typed refusal. -/
theorem extracted_and_kernel_checked_add (rustLeft rustRight : SparseScalar)
    (leanLeft leanRight : RInfScalar.Scalar)
    (left : leanLeft.terms = rustLeft.val.map toKernelTerm)
    (right : leanRight.terms = rustRight.val.map toKernelTerm)
    (fits : rustLeft.length + rustRight.length ≤ Usize.max) :
    SparseScalar.checked_add rustLeft rustRight ⦃ outcome =>
      (RInfScalar.checkedAdd leanLeft leanRight).map RInfScalar.Scalar.terms = toKernelResult outcome ⦄ := by
  obtain ⟨expected, outcome, ran, returned, matched⟩ :=
    extracted_checked_add_returns rustLeft rustRight fits
  rw [returned, spec_ok, RInfScalar.checkedAdd_eq_reference, left, right]
  simp only [List.length_map]
  have agrees := list_references_agree (rustLeft.length + rustRight.length) rustLeft.val rustRight.val []
  rw [ran, Std.bind_ok] at agrees
  have exactAnswer := Result.ok_injective agrees
  change _ = finishKernelReference [] _ at exactAnswer
  change finishKernelReference [] _ = _
  exact exactAnswer.symm.trans (map_reference_matches expected outcome matched)

/-- Every pair of operands within the wire codec's per-input term limit
satisfies the machine-index bound in the public addition theorem. -/
theorem extracted_and_kernel_checked_add_at_capacity (rustLeft rustRight : SparseScalar)
    (leanLeft leanRight : RInfScalar.Scalar)
    (left : leanLeft.terms = rustLeft.val.map toKernelTerm)
    (right : leanRight.terms = rustRight.val.map toKernelTerm)
    (leftFits : rustLeft.length ≤ MAX_TERMS.val) (rightFits : rustRight.length ≤ MAX_TERMS.val) :
    SparseScalar.checked_add rustLeft rustRight ⦃ outcome =>
      (RInfScalar.checkedAdd leanLeft leanRight).map RInfScalar.Scalar.terms =
        toKernelResult outcome ⦄ := by
  have cap : MAX_TERMS.val = 4096 := by
    unfold MAX_TERMS
    scalar_tac
  have word : 8192 ≤ Usize.max := by scalar_tac
  exact extracted_and_kernel_checked_add rustLeft rustRight leanLeft leanRight
    left right (by omega)

#print axioms extracted_and_kernel_checked_add
#print axioms extracted_and_kernel_checked_add_at_capacity

end RInfScalarResearch
