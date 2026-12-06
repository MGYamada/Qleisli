import ProductPosition

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP
open alloc.vec (Vec)

namespace RInfScalarResearch

open QleisliKernel

private abbrev AccumulationAnswer := core.result.Result (Vec Term) ScalarError

def toKernelAccumulationResult : AccumulationAnswer → Except RInfScalar.Error (List RInfScalar.Term)
  | .Ok terms => .ok (terms.val.map toKernelTerm)
  | .Err error => .error (toKernelError error)

private def kernelTerms (terms : Vec Term) : Array RInfScalar.Term :=
  (terms.val.map toKernelTerm).toArray

private theorem kernelTerms_size (terms : Vec Term) : (kernelTerms terms).size = terms.length := by
  simp [kernelTerms, Vec.length]

private theorem mapped_insert (terms : List Term) (index : Nat) (term : Term) :
    (terms.insertIdx index term).map toKernelTerm =
      (terms.map toKernelTerm).insertIdx index (toKernelTerm term) := by
  induction terms generalizing index with
  | nil => cases index <;> rfl
  | cons head tail inductionHypothesis =>
    cases index with
    | zero => rfl
    | succ next =>
      exact congrArg (toKernelTerm head :: ·) (inductionHypothesis next)

private theorem insertion_agrees (terms : Vec Term) (term : Term) (index : Usize)
    (within : index.val ≤ terms.length) (bounded : terms.length ≤ MAX_TERMS.val) :
    (if Vec.len terms = MAX_TERMS then .ok (.Err .Capacity : AccumulationAnswer)
     else if index = Vec.len terms then
       do
         let added ← terms.push term
         .ok (.Ok added : AccumulationAnswer)
     else
       do
         let added ← terms.insert index term
         .ok (.Ok added : AccumulationAnswer)) ⦃ result =>
        (if terms.length = RInfScalar.maxTerms then .error .capacity
          else .ok ((terms.val.map toKernelTerm).insertIdx index.val (toKernelTerm term))) =
        toKernelAccumulationResult result ⦄ := by
  have capacity : MAX_TERMS.val = RInfScalar.maxTerms := by cbv
  have length := Vec.len_val terms
  by_cases full : Vec.len terms = MAX_TERMS
  · have fullValue := congrArg UScalar.val full
    rw [length, capacity] at fullValue
    rw [ite_eq_left full, ite_eq_left fullValue, spec_ok]
    rfl
  · have below : terms.length < MAX_TERMS.val := by
      have different : terms.length ≠ MAX_TERMS.val := by
        intro same
        exact full ((UScalar.eq_equiv _ _).2 (length.trans same))
      omega
    have capacityOpen : terms.length ≠ RInfScalar.maxTerms := by omega
    have word : MAX_TERMS.val ≤ Usize.max := by scalar_tac
    have room : terms.length < Usize.max := by omega
    simp only [full, capacityOpen, ite_false]
    by_cases append : index = Vec.len terms
    · have atEnd := (congrArg UScalar.val append).trans length
      rw [ite_eq_left append]
      apply spec_bind (Vec.push_spec terms term room)
      intro added contents
      have appended := List.insertIdx_length_self
        (l := terms.val.map toKernelTerm) (x := toKernelTerm term)
      rw [List.length_map] at appended
      simp [toKernelAccumulationResult, contents, atEnd, appended]
    · have present : index.val < terms.length := by
        have different : index.val ≠ terms.length := by
          intro same
          exact append ((UScalar.eq_equiv _ _).2 (same.trans length.symm))
        omega
      rw [ite_eq_right append]
      apply spec_bind (Vec.insert_spec terms index term present room)
      intro added contents
      simp [toKernelAccumulationResult, contents, mapped_insert]

private theorem removal_agrees (terms : Vec Term) (index : Usize) (present : index.val < terms.length)
    (bounded : terms.length ≤ MAX_TERMS.val) (post : AccumulationAnswer → Prop)
    (observed : ∀ remaining : Vec Term, remaining.val = terms.val.eraseIdx index.val →
      post (.Ok remaining)) :
    (do
      let left ← Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Term) terms { «end» := index }
      let withLeft ← Vec.extend_from_slice Term.Insts.CoreCloneClone (Vec.new Term) left
      let next ← index + 1#usize
      let right ← Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Term) terms { start := next }
      let remaining ← Vec.extend_from_slice Term.Insts.CoreCloneClone withLeft right
      .ok (.Ok remaining : AccumulationAnswer)) ⦃ result => post result ⦄ := by
  have word : MAX_TERMS.val ≤ Usize.max := by scalar_tac
  apply spec_bind (Vec.index_RangeTo_spec terms { «end» := index } (by
    change index.val ≤ terms.length
    omega))
  intro left leftContents
  dsimp only at leftContents
  apply spec_bind (extend_terms (Vec.new Term) left (by simp))
  intro withLeft prefixContents
  have prefixSize : withLeft.length = index.val := by
    change withLeft.val.length = _
    simpa [prefixContents, Slice.length] using leftContents.2
  apply spec_bind (advance_index index (by omega))
  intro next nextValue
  apply spec_bind (Vec.index_RangeFrom_spec terms { start := next } (by
    change next.val ≤ terms.length
    omega))
  intro right rightContents
  dsimp only at rightContents
  apply spec_bind (extend_terms withLeft right (by omega))
  intro remaining contents
  apply (spec_ok _).2
  apply observed
  rw [contents, prefixContents, leftContents.1, rightContents.1, nextValue, List.eraseIdx_eq_take_drop_succ]
  simp [List.slice]

private theorem kernel_at_eq (terms : Array RInfScalar.Term) (term : RInfScalar.Term)
    {found position : Nat} (same : found = position) (foundWithin : found ≤ terms.size)
    (positionWithin : position ≤ terms.size) :
    RInfScalar.accumulateProductAt terms term found foundWithin =
      RInfScalar.accumulateProductAt terms term position positionWithin := by
  subst position
  rfl

/-- Both accumulators update the same support or return the same typed refusal. -/
theorem extracted_accumulate_product_agrees (terms : Vec Term) (term : Term)
    (bounded : terms.length ≤ MAX_TERMS.val) :
    accumulate_product terms term ⦃ result =>
      (RInfScalar.accumulateProduct (terms.val.map toKernelTerm).toArray (toKernelTerm term)).map Array.toList =
        toKernelAccumulationResult result ⦄ := by
  unfold accumulate_product
  dsimp only
  apply spec_bind (extracted_product_position_agrees (Vec.deref terms) term.phase)
  intro index found
  let mapped := kernelTerms terms
  have size : mapped.size = terms.length := kernelTerms_size terms
  have foundMapped : index.val = RInfScalar.productPosition mapped (toKernelPhase term.phase)
      0 mapped.size (Nat.le_refl _) := by
    simpa [Vec.deref, mapped, kernelTerms] using found
  have within : index.val ≤ mapped.size := by
    rw [foundMapped]
    exact (RInfScalar.productPosition_within mapped (toKernelPhase term.phase)
      0 mapped.size (Nat.le_refl _) (Nat.zero_le _)).2
  have rustWithin : index.val ≤ terms.length := within.trans size.le
  have length := Vec.len_val terms
  have insert := insertion_agrees terms term index rustWithin bounded
  have kernelAt : RInfScalar.accumulateProduct mapped (toKernelTerm term) =
      RInfScalar.accumulateProductAt mapped (toKernelTerm term) index.val within := by
    unfold RInfScalar.accumulateProduct
    exact kernel_at_eq mapped (toKernelTerm term) foundMapped.symm _ within
  have kernelInsert :
      ((if mapped.size = RInfScalar.maxTerms then .error .capacity
        else .ok (mapped.insertIdx index.val (toKernelTerm term) within)) :
        Except RInfScalar.Error (Array RInfScalar.Term)).map Array.toList =
      if terms.length = RInfScalar.maxTerms then .error .capacity
      else .ok ((terms.val.map toKernelTerm).insertIdx index.val (toKernelTerm term)) := by
    simp only [size]
    split <;> simp [mapped, kernelTerms, Except.map]
  change _ ⦃ result =>
    (RInfScalar.accumulateProduct mapped (toKernelTerm term)).map Array.toList =
      toKernelAccumulationResult result ⦄
  rw [kernelAt]
  by_cases present : index.val < mapped.size
  · have rustPresent : index.val < terms.length := present.trans_le size.le
    have rustOpen : index < Vec.len terms := by
      change index.val < (Vec.len terms).val
      rw [length]
      exact rustPresent
    rw [ite_eq_left rustOpen]
    rw [RInfScalar.accumulateProductAt, dite_eq_left present, Vec.index_slice_index]
    dsimp only
    apply spec_bind (Vec.index_usize_spec terms index rustPresent)
    intro current read
    have mappedRead : (mapped[index.val]'present) = toKernelTerm current := by
      simp [mapped, kernelTerms, read]
    have compare : Phase.Insts.CoreCmpOrd.cmp current.phase term.phase =
        .ok (RInfScalar.phaseOrder (toKernelPhase current.phase) (toKernelPhase term.phase)) := by
      simp only [extracted_phase_compare, RInfScalar.phase_order_exact, toKernelPhase]
    rw [mappedRead, compare, Std.bind_ok]
    cases order : RInfScalar.phaseOrder (toKernelPhase current.phase) (toKernelPhase term.phase) with
    | lt | gt =>
      simp only [toKernelTerm, order, reduceCtorEq, ite_false]
      change _ ⦃ result =>
        ((if mapped.size = RInfScalar.maxTerms then .error .capacity
          else .ok (mapped.insertIdx index.val (toKernelTerm term) within)) :
          Except RInfScalar.Error (Array RInfScalar.Term)).map Array.toList =
          toKernelAccumulationResult result ⦄
      rw [kernelInsert]
      exact insert
    | eq =>
      simp only [toKernelTerm, order, ite_true]
      apply spec_bind (extracted_coefficients_agree current.coefficient term.coefficient)
      intro choice coefficient
      rw [coefficient]
      cases choice with
      | Err error =>
        simp [toKernelCoefficientResult, toKernelAccumulationResult,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Except.map]
      | Ok value =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        cases value with
        | none =>
          apply removal_agrees terms index rustPresent bounded
          intro remaining contents
          simp [toKernelCoefficientResult, toKernelAccumulationResult, contents,
            List.eraseIdx_eq_take_drop_succ, mapped, kernelTerms, Except.map]
        | some value =>
          rw [Vec.index_mut_slice_index]
          apply spec_bind (Vec.index_mut_usize_spec terms index rustPresent)
          intro result update
          rcases result with ⟨existing, writeBack⟩
          obtain ⟨readBack, written⟩ := update
          simp [toKernelCoefficientResult, toKernelAccumulationResult, readBack, written,
            ← read, mapped, kernelTerms, toKernelTerm, Except.map]
  · have rustAbsent : ¬ index < Vec.len terms := by
      change ¬ index.val < (Vec.len terms).val
      rw [length, ← size]
      exact present
    rw [ite_eq_right rustAbsent, RInfScalar.accumulateProductAt, dite_eq_right present]
    simpa only [kernelInsert] using insert

#print axioms extracted_accumulate_product_agrees

end RInfScalarResearch
