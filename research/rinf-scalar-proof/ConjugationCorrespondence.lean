import PhaseReduction
import NegationCorrespondence

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP
open alloc.vec (Vec)

namespace RInfScalarResearch

open QleisliKernel

private theorem negative_coordinate (numerator : U64) :
    (-. (UScalar.hcast .I128 numerator)) ⦃ signed => signed.val = -(Int.ofNat numerator.val) ⦄ := by
  have unsigned : (numerator.val : Int) < (2 : Int) ^ 64 := by scalar_tac
  have widened : (UScalar.hcast .I128 numerator).val = (numerator.val : Int) := by
    rw [UScalar.hcast_val_eq]
    change Int.bmod (numerator.val : Int) (2 ^ 128) = _
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have notMinimum : (UScalar.hcast .I128 numerator).val ≠ IScalar.min .I128 := by
    rw [widened, IScalar.min_IScalarTy_I128_eq, I128.min_eq]
    omega
  apply spec_mono (HNeg.hNeg.step (UScalar.hcast .I128 numerator) notMinimum)
  intro signed exactValue
  rw [exactValue, widened]
  rfl

private theorem conjugated_term_agrees (term : Term) :
    term.checked_conj ⦃ result =>
      RInfScalar.termConjReference (toKernelTerm term) = toKernelTermResult result ⦄ := by
  unfold Term.checked_conj
  simp only [lift, Std.bind_ok]
  apply spec_bind (negative_coordinate term.phase.numerator)
  intro signed coordinate
  apply spec_bind (extracted_phase_reduction_agrees signed term.phase.exponent)
  intro result reduction
  rw [coordinate] at reduction
  rw [RInfScalar.termConjReference_reduction]
  change _ ⦃ result => (RInfScalar.phaseReductionReference
    (-(Int.ofNat term.phase.numerator.val)) term.phase.exponent.val).bind _ = toKernelTermResult result ⦄
  rw [← reduction]
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, toKernelPhaseResult, toKernelTermResult, Except.bind]
  | Ok value =>
    rcases value with ⟨phase, negative⟩
    cases negative with
    | false =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, toKernelTermResult, toKernelPhaseResult, Except.bind]
      rfl
    | true =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, toKernelPhaseResult, Except.bind, ite_true]
      exact negated_term_agrees { term with phase }

private def conjugateRemaining (source : SparseScalar) (first index : Nat) :
    Except RInfScalar.Error (List RInfScalar.Term) :=
  (((source.val.take index).drop first).reverse.map toKernelTerm).mapM RInfScalar.termConjReference

private theorem conjugate_remaining_cons (source : SparseScalar) (first index : Nat)
    (lower : first ≤ index) (within : index < source.length)
    (term : Term) (atIndex : term = source.val[index]) :
    conjugateRemaining source first (index + 1) =
      (RInfScalar.termConjReference (toKernelTerm term)).bind (fun head =>
        (conjugateRemaining source first index).map (head :: ·)) := by
  unfold conjugateRemaining
  have retained : first ≤ (source.val.take index).length := by
    rw [List.length_take_of_le (Nat.le_of_lt within)]
    exact lower
  rw [List.take_succ_eq_append_getElem within, ← atIndex, List.drop_append_of_le_length retained,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, List.mapM_cons]
  rfl

private theorem conjugation_loop (fuel : Nat) (source : SparseScalar) (terms : Vec Term)
    (index first : Usize) (lower : first.val ≤ index.val) (within : index.val ≤ source.length)
    (remaining : index.val - first.val = fuel) (fits : terms.length + fuel ≤ Usize.max) :
    SparseScalar.checked_conj_loop source terms index first ⦃ result =>
      toKernelResult result = (conjugateRemaining source first.val index.val).map (terms.val.map toKernelTerm ++ ·) ⦄ := by
  induction fuel generalizing terms index with
  | zero =>
    have closed : ¬ first < index := by scalar_tac
    have exhausted : (source.val.take index.val).length ≤ first.val := by
      have size := List.length_take_le index.val source.val
      omega
    unfold SparseScalar.checked_conj_loop
    rw [loop.eq_def]
    simp [SparseScalar.checked_conj_loop.body, closed, conjugateRemaining,
      List.drop_eq_nil_iff.2 exhausted, toKernelResult, Except.map, pure, Except.pure]
  | succ fuel ih =>
    have openRange : first < index := by scalar_tac
    have positive : 1 ≤ index.val := by omega
    have space : terms.length < Usize.max := by omega
    unfold SparseScalar.checked_conj_loop
    rw [loop.eq_def]
    dsimp only
    unfold SparseScalar.checked_conj_loop.body
    rw [ite_eq_left openRange]
    simp only [Std.bind_assoc]
    apply spec_bind (Usize.sub_spec (x := index) (y := 1#usize) positive)
    intro nextIndex decrement
    have next : nextIndex.val = index.val - 1 := decrement.1
    have old : nextIndex.val + 1 = index.val := by omega
    have available : nextIndex.val < source.length := by omega
    rw [Vec.index_slice_index]
    apply spec_bind (Vec.index_usize_spec source nextIndex available)
    intro term atIndex
    apply spec_bind (conjugated_term_agrees term)
    intro result observed
    have expected := conjugate_remaining_cons source first.val nextIndex.val (by omega) available term atIndex
    rw [old, observed] at expected
    cases result with
    | Err error =>
      simp [expected, toKernelTermResult, toKernelResult, Except.bind, Except.map,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    | Ok reflected =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.bind_assoc]
      apply spec_bind (Vec.push_spec terms reflected space)
      intro accumulated appended
      change SparseScalar.checked_conj_loop source accumulated nextIndex first ⦃ outcome =>
        toKernelResult outcome = (conjugateRemaining source first.val index.val).map (terms.val.map toKernelTerm ++ ·) ⦄
      have size : accumulated.length = terms.length + 1 := by
        change accumulated.val.length = terms.val.length + 1
        simp [appended]
      apply spec_mono (ih accumulated nextIndex (by omega) (by omega) (by omega) (by omega))
      intro outcome matched
      rw [matched, expected, appended, List.map_append, List.map_cons, List.map_nil]
      cases conjugateRemaining source first.val nextIndex.val <;>
        simp [toKernelTermResult, Except.bind, Except.map, List.append_assoc]

private theorem conjugation_from_end (source : SparseScalar) (terms : Vec Term) (first : Usize)
    (lower : first.val ≤ source.length) (fits : terms.length + (source.length - first.val) ≤ Usize.max) :
    SparseScalar.checked_conj_loop source terms (Vec.len source) first ⦃ result =>
      toKernelResult result = (((source.val.drop first.val).reverse.map toKernelTerm).mapM
        RInfScalar.termConjReference).map (terms.val.map toKernelTerm ++ ·) ⦄ := by
  apply spec_mono (conjugation_loop (source.length - first.val) source terms (Vec.len source) first
    (by simpa only [Vec.len_val] using lower) (by simp) (by simp) fits)
  intro result matched
  simpa only [conjugateRemaining, Vec.len_val, List.take_length] using matched

/-- The extracted public conjugation matches production Lean, preserving exact coordinates and typed refusal. -/
theorem extracted_and_kernel_checked_conj (rust : SparseScalar) (lean : RInfScalar.Scalar)
    (mapped : lean.terms = rust.val.map toKernelTerm) :
    rust.checked_conj ⦃ result =>
      (RInfScalar.checkedConj lean).map RInfScalar.Scalar.terms = toKernelResult result ⦄ := by
  unfold SparseScalar.checked_conj
  dsimp only
  rw [RInfScalar.checkedConj_terms, mapped]
  have maximum : rust.length ≤ Usize.max := rust.property
  cases shape : rust.val with
  | nil =>
    have isEmpty : Vec.len rust = 0#usize := by
      have size : (Vec.len rust).val = 0 := by simp [shape]
      scalar_tac
    have noHead : ¬ (Vec.len rust != 0#usize) = true := by simp [isEmpty]
    rw [ite_eq_right noHead, Std.bind_ok]
    apply spec_mono (conjugation_from_end rust (Vec.new Term) 0#usize (by simp) (by simp))
    intro result matched
    rw [matched]
    simp [shape, Except.map, pure, Except.pure]
  | cons head rest =>
    have nonempty : 0 < rust.length := by simp [shape]
    have hasHead : (Vec.len rust != 0#usize) = true := bne_iff_ne.mpr (by scalar_tac)
    rw [ite_eq_left hasHead, Vec.index_slice_index]
    simp only [Std.bind_assoc]
    apply spec_bind (Vec.index_usize_spec rust 0#usize (by simpa using nonempty))
    intro first atStart
    have headFirst : first = head := by
      rw [atStart]
      simp [shape]
    rw [headFirst]
    simp only [List.map_cons]
    by_cases zero : head.phase.numerator = 0#u64
    · have constant : (toKernelTerm head).phase.numerator = 0 := by
        change head.phase.numerator.val = 0
        scalar_tac
      rw [ite_eq_left zero]
      simp only [Std.bind_assoc, ite_eq_left constant]
      have space : (Vec.new Term).length < Usize.max := by
        simp only [Vec.length, Vec.from_val, List.length_nil]
        scalar_tac
      apply spec_bind (Vec.push_spec (Vec.new Term) head space)
      intro terms prefixTerms
      rw [Std.bind_ok]
      have size : terms.length = 1 := by
        change terms.val.length = 1
        simp [prefixTerms]
      have firstIndex : (1#usize : Usize).val = 1 := by scalar_tac
      apply spec_mono (conjugation_from_end rust terms 1#usize
        (by rw [firstIndex]; omega) (by rw [size, firstIndex]; omega))
      intro result matched
      rw [matched]
      simp only [prefixTerms, Vec.from_val, List.nil_append, List.map_cons, List.map_nil,
        UScalar.ofNatCore_val_eq, shape, List.drop_succ_cons, List.drop_zero, List.map_reverse, List.singleton_append]
    · have notConstant : (toKernelTerm head).phase.numerator ≠ 0 := by
        change head.phase.numerator.val ≠ 0
        scalar_tac
      rw [ite_eq_right zero, Std.bind_ok]
      apply spec_mono (conjugation_from_end rust (Vec.new Term) 0#usize (by simp) (by simp))
      intro result matched
      rw [matched]
      simp only [ite_eq_right notConstant, UScalar.ofNatCore_val_eq, List.drop_zero, shape, List.map_reverse,
        List.map_cons, Vec.from_val, List.map_nil, List.nil_append]
      cases ((toKernelTerm head :: rest.map toKernelTerm).reverse.mapM RInfScalar.termConjReference) <;> rfl

#print axioms conjugated_term_agrees
#print axioms extracted_and_kernel_checked_conj

end RInfScalarResearch
