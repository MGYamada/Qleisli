import SingletonAddition

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP
open alloc.vec (Vec)

namespace RInfScalarResearch

open QleisliKernel.RInfScalar (termNegReference)

private def toKernelTermResult : core.result.Result Term ScalarError →
    Except QleisliKernel.RInfScalar.Error QleisliKernel.RInfScalar.Term
  | .Ok term => .ok (toKernelTerm term)
  | .Err error => .error (toKernelError error)

private theorem negated_term_agrees (term : Term) :
    term.checked_neg ⦃ result =>
      termNegReference (toKernelTerm term) = toKernelTermResult result ⦄ := by
  apply spec_mono (extracted_term_negation term)
  intro result observed
  rw [QleisliKernel.RInfScalar.termNegReference_spec (toKernelTerm term) term.coefficient.numerator.hBounds]
  by_cases minimum : term.coefficient.numerator.val = -((2 : Int) ^ 63)
  · rw [ite_eq_left minimum] at observed
    have kernelMinimum : (toKernelTerm term).coefficient.numerator = -((2 : Int) ^ 63) := minimum
    rw [observed, ite_eq_left kernelMinimum]
    rfl
  · rw [ite_eq_right minimum] at observed
    obtain ⟨negative, returned, phase, exponent, numerator⟩ := observed
    have kernelMinimum : (toKernelTerm term).coefficient.numerator ≠ -((2 : Int) ^ 63) := minimum
    rw [returned, ite_eq_right kernelMinimum]
    simp only [toKernelTermResult, toKernelTerm, toKernelCoefficient, phase, exponent, numerator]

private def negatedSuffix (source : SparseScalar) (index : Nat) :=
  ((source.val.drop index).map toKernelTerm).mapM termNegReference

private theorem extracted_negation_loop (fuel : Nat) (source : SparseScalar) (accumulated : Vec Term)
    (index : Usize) (within : index.val ≤ source.length)
    (remaining : source.length - index.val = fuel)
    (fits : accumulated.length + fuel ≤ Usize.max) :
    SparseScalar.checked_neg_loop source accumulated index ⦃ result =>
      toKernelResult result = (negatedSuffix source index.val).map (accumulated.val.map toKernelTerm ++ ·) ⦄ := by
  induction fuel generalizing accumulated index with
  | zero =>
    have exhausted : source.length ≤ index.val := by omega
    have test : ¬index < Vec.len source := by scalar_tac
    have suffix : source.val.drop index.val = [] := List.drop_eq_nil_iff.2 exhausted
    unfold SparseScalar.checked_neg_loop
    rw [loop.eq_def]
    simp [SparseScalar.checked_neg_loop.body, test, negatedSuffix, suffix, toKernelResult,
      Except.map, pure, Except.pure]
  | succ fuel ih =>
    have available : index.val < source.length := by omega
    have test : index < Vec.len source := by scalar_tac
    unfold SparseScalar.checked_neg_loop
    rw [loop.eq_def]
    dsimp only
    unfold SparseScalar.checked_neg_loop.body
    rw [ite_eq_left test, Vec.index_slice_index]
    simp only [Std.bind_assoc]
    apply spec_bind (Vec.index_usize_spec source index available)
    intro term atIndex
    apply spec_bind (negated_term_agrees term)
    intro result observed
    have suffix := List.drop_eq_getElem_cons available
    rw [← atIndex] at suffix
    have expected : negatedSuffix source index.val =
        (toKernelTermResult result).bind (fun term =>
          (negatedSuffix source (index.val + 1)).map (term :: ·)) := by
      unfold negatedSuffix
      rw [suffix, List.map_cons, List.mapM_cons, observed]
      rfl
    cases result with
    | Err error =>
      simp [expected, toKernelTermResult, toKernelResult, Except.bind,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Except.map]
    | Ok term =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.bind_assoc]
      have space : accumulated.length < Usize.max := by omega
      apply spec_bind (Vec.push_spec accumulated term space)
      intro nextPrefix appended
      have room : index.val + (1#usize).val ≤ Usize.max := by scalar_tac
      apply spec_bind (Usize.add_spec room)
      intro nextIndex advanced
      change SparseScalar.checked_neg_loop source nextPrefix nextIndex ⦃ result =>
        toKernelResult result = (negatedSuffix source index.val).map (accumulated.val.map toKernelTerm ++ ·) ⦄
      have next : nextIndex.val = index.val + 1 := advanced
      have longer : nextPrefix.length = accumulated.length + 1 := by
        change nextPrefix.val.length = accumulated.val.length + 1
        simp [appended]
      apply spec_mono (ih nextPrefix nextIndex (by omega) (by omega) (by omega))
      intro result matched
      rw [matched, expected, next, appended, List.map_append, List.map_cons, List.map_nil]
      cases negatedSuffix source (index.val + 1) <;> simp [toKernelTermResult, Except.map, Except.bind, List.append_assoc]

/-- The two public sign reversals agree for every mapped input support. -/
theorem extracted_and_kernel_checked_neg (rust : SparseScalar) (lean : QleisliKernel.RInfScalar.Scalar)
    (terms : lean.terms = rust.val.map toKernelTerm) :
    rust.checked_neg ⦃ result =>
      (QleisliKernel.RInfScalar.checkedNeg lean).map QleisliKernel.RInfScalar.Scalar.terms =
        toKernelResult result ⦄ := by
  apply spec_mono (extracted_negation_loop rust.length rust (Vec.new Term) 0#usize
    (by simp) (by simp) (by simp))
  intro result matched
  rw [QleisliKernel.RInfScalar.checkedNeg_terms, terms, matched]
  simp only [negatedSuffix, UScalar.ofNatCore_val_eq, List.drop_zero, Vec.from_val, List.map_nil, List.nil_append]
  cases (rust.val.map toKernelTerm).mapM termNegReference <;> rfl

#print axioms extracted_and_kernel_checked_neg

end RInfScalarResearch
