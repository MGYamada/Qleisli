import AdditionCorrespondence
import NegationCorrespondence

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP
open alloc.vec (Vec)

namespace RInfScalarResearch

open QleisliKernel

private def remainingTerms (source : SparseScalar) (index : Nat) : List RInfScalar.Term :=
  (source.val.drop index).map toKernelTerm

private theorem remaining_cons (source : SparseScalar) (index : Usize)
    (within : index.val < source.length) (term : Term) (atIndex : term = source.val[index.val]) :
    remainingTerms source index.val = toKernelTerm term :: remainingTerms source (index.val + 1) := by
  unfold remainingTerms
  rw [List.drop_eq_getElem_cons within, ← atIndex, List.map_cons]

private theorem subtract_reference_empty_right (fuel : Nat) (left : List RInfScalar.Term) :
    RInfScalar.subtractReference fuel left [] = .ok left := by
  cases fuel with
  | zero => simp [RInfScalar.subtractReference_zero, Except.map, pure, Except.pure]
  | succ fuel => cases left <;> rfl

private theorem subtract_reference_empty_left (fuel : Nat) (right : List RInfScalar.Term) :
    RInfScalar.subtractReference fuel [] right = right.mapM RInfScalar.termNegReference := by
  cases fuel with
  | zero =>
    simp only [RInfScalar.subtractReference_zero]
    cases right.mapM RInfScalar.termNegReference <;> rfl
  | succ fuel => rfl

private def orderAt (left : SparseScalar) (index : Usize) (right : Term) : Ordering :=
  if within : index.val < left.length then phaseCompare left.val[index.val].phase right.phase else .gt

private theorem extracted_order_at (left : SparseScalar) (index : Usize) (right : Term) :
    (if index < Vec.len left then do
      let term ← Vec.index (core.slice.index.SliceIndexUsizeSlice Term) left index
      let order ← Phase.Insts.CoreCmpOrd.cmp term.phase right.phase
      .ok (right, order)
    else .ok (right, .gt)) ⦃ pair => pair = (right, orderAt left index right) ⦄ := by
  unfold orderAt
  by_cases within : index.val < left.length
  · have test : index < Vec.len left := by scalar_tac
    rw [ite_eq_left test, dite_eq_left within, Vec.index_slice_index]
    apply spec_bind (Vec.index_usize_spec left index within)
    intro term atIndex
    rw [extracted_phase_compare, Std.bind_ok, atIndex, spec_ok]
    rfl
  · have test : ¬ index < Vec.len left := by scalar_tac
    rw [ite_eq_right test, dite_eq_right within, spec_ok]

private theorem finish_subtraction (left right : SparseScalar) (terms : Vec Term)
    (leftIndex rightIndex : Usize) (fuel : Nat)
    (leftWithin : leftIndex.val ≤ left.length) (rightDone : rightIndex.val = right.length)
    (fits : terms.length + (left.length - leftIndex.val) ≤ Usize.max) :
    SparseScalar.checked_sub_loop left right terms leftIndex rightIndex ⦃ outcome =>
      toKernelResult outcome = finishKernelReference (terms.val.map toKernelTerm)
        (RInfScalar.subtractReference fuel (remainingTerms left leftIndex.val)
          (remainingTerms right rightIndex.val)) ⦄ := by
  have test : ¬ rightIndex < Vec.len right := by scalar_tac
  have empty : remainingTerms right rightIndex.val = [] := by
    rw [remainingTerms, List.drop_eq_nil_iff.2 rightDone.ge, List.map_nil]
  unfold SparseScalar.checked_sub_loop
  rw [loop.eq_def]
  dsimp only
  unfold SparseScalar.checked_sub_loop.body
  rw [ite_eq_right test]
  simp only [Std.bind_assoc]
  apply spec_bind (Vec.index_RangeFrom_spec left { start := leftIndex } leftWithin)
  intro suffix suffixFacts
  dsimp only at suffixFacts
  apply spec_bind (extend_terms terms suffix (by rw [suffixFacts.2]; exact fits))
  intro output outputTerms
  have mapped : output.val.map toKernelTerm =
      terms.val.map toKernelTerm ++ remainingTerms left leftIndex.val := by
    rw [outputTerms, suffixFacts.1, List.map_append, remainingTerms]
  have cap : MAX_TERMS.val = 4096 := by
    unfold MAX_TERMS
    scalar_tac
  have outputSize : (Vec.len output).val =
      (terms.val.map toKernelTerm ++ remainingTerms left leftIndex.val).length := by
    rw [← mapped, Vec.len_val, List.length_map]
  rw [empty, subtract_reference_empty_right]
  by_cases tooMany : MAX_TERMS < Vec.len output
  · have full : 4096 < (terms.val.map toKernelTerm ++ remainingTerms left leftIndex.val).length := by
      change MAX_TERMS.val < (Vec.len output).val at tooMany
      simpa only [cap, outputSize] using tooMany
    rw [ite_eq_left tooMany, Std.bind_ok, spec_ok]
    simp only [toKernelResult, toKernelError, finishKernelReference, Bind.bind, Except.bind, ite_eq_left full]
  · have full : ¬ 4096 < (terms.val.map toKernelTerm ++ remainingTerms left leftIndex.val).length := by
      change ¬ MAX_TERMS.val < (Vec.len output).val at tooMany
      simpa only [cap, outputSize] using tooMany
    rw [ite_eq_right tooMany, Std.bind_ok, spec_ok]
    simp only [toKernelResult, finishKernelReference, Bind.bind, Except.bind, ite_eq_right full, mapped]

private theorem order_at_open (left : SparseScalar) (index : Usize) (right : Term)
    (order : orderAt left index right ≠ .gt) : index.val < left.length := by
  by_contra closed
  exact order (by simp [orderAt, closed])

private theorem reference_consumes_right (left right : SparseScalar) (leftIndex rightIndex : Usize)
    (head : Term) (rightOpen : rightIndex.val < right.length) (atRight : head = right.val[rightIndex.val])
    (order : orderAt left leftIndex head = .gt) (fuel : Nat) :
    RInfScalar.subtractReference (fuel + 1) (remainingTerms left leftIndex.val)
        (remainingTerms right rightIndex.val) =
      (RInfScalar.termNegReference (toKernelTerm head)).bind (fun negative =>
        (RInfScalar.subtractReference fuel (remainingTerms left leftIndex.val)
          (remainingTerms right (rightIndex.val + 1))).map (negative :: ·)) := by
  rw [remaining_cons right rightIndex rightOpen head atRight]
  by_cases leftOpen : leftIndex.val < left.length
  · simp only [orderAt, dite_eq_left leftOpen] at order
    rw [remaining_cons left leftIndex leftOpen left.val[leftIndex.val] rfl]
    simp only [RInfScalar.subtractReference_succ]
    change (match phaseCompare left.val[leftIndex.val].phase head.phase with
      | .lt => _ | .gt => _ | .eq => _) = _
    rw [order]
    rfl
  · have empty : remainingTerms left leftIndex.val = [] := by
      rw [remainingTerms, List.drop_eq_nil_iff.2 (Nat.le_of_not_gt leftOpen), List.map_nil]
    rw [empty, subtract_reference_empty_left, subtract_reference_empty_left, List.mapM_cons]
    rfl

private theorem reference_consumes_left (left right : SparseScalar) (leftIndex rightIndex : Usize)
    (a b : Term) (leftOpen : leftIndex.val < left.length) (rightOpen : rightIndex.val < right.length)
    (atLeft : a = left.val[leftIndex.val]) (atRight : b = right.val[rightIndex.val])
    (order : phaseCompare a.phase b.phase = .lt) (fuel : Nat) :
    RInfScalar.subtractReference (fuel + 1) (remainingTerms left leftIndex.val)
        (remainingTerms right rightIndex.val) =
      (RInfScalar.subtractReference fuel (remainingTerms left (leftIndex.val + 1))
        (remainingTerms right rightIndex.val)).map (toKernelTerm a :: ·) := by
  rw [remaining_cons left leftIndex leftOpen a atLeft, remaining_cons right rightIndex rightOpen b atRight]
  simp only [RInfScalar.subtractReference_succ]
  change (match phaseCompare a.phase b.phase with | .lt => _ | .gt => _ | .eq => _) = _
  rw [order]

private def prepend_difference (left : Term) (tail : KernelAnswer) : CoefficientAnswer → KernelAnswer
  | .Err error => .error (toKernelError error)
  | .Ok coefficient => tail.map
    (fun rest => (coefficient.map (fun value => toKernelTerm { left with coefficient := value })).toList ++ rest)

private theorem reference_consumes_both (left right : SparseScalar) (leftIndex rightIndex : Usize)
    (a b : Term) (leftOpen : leftIndex.val < left.length) (rightOpen : rightIndex.val < right.length)
    (atLeft : a = left.val[leftIndex.val]) (atRight : b = right.val[rightIndex.val])
    (order : phaseCompare a.phase b.phase = .eq) (fuel : Nat)
    (result : CoefficientAnswer)
    (shared : RInfScalar.coefficientSubReference (toKernelCoefficient a.coefficient)
      (toKernelCoefficient b.coefficient) = toKernelCoefficientResult result) :
    RInfScalar.subtractReference (fuel + 1) (remainingTerms left leftIndex.val)
      (remainingTerms right rightIndex.val) =
      prepend_difference a (RInfScalar.subtractReference fuel
        (remainingTerms left (leftIndex.val + 1)) (remainingTerms right (rightIndex.val + 1))) result := by
  rw [remaining_cons left leftIndex leftOpen a atLeft, remaining_cons right rightIndex rightOpen b atRight]
  simp only [RInfScalar.subtractReference_succ]
  change (match phaseCompare a.phase b.phase with | .lt => _ | .gt => _ | .eq => _) = _
  rw [order]
  change (RInfScalar.coefficientSubReference (toKernelCoefficient a.coefficient)
    (toKernelCoefficient b.coefficient)).bind _ = _
  rw [shared]
  cases result with
  | Err error => rfl
  | Ok coefficient =>
    cases coefficient <;>
      cases RInfScalar.subtractReference fuel (remainingTerms left (leftIndex.val + 1))
        (remainingTerms right (rightIndex.val + 1)) <;> rfl

private theorem subtraction_loop (fuel : Nat) (left right : SparseScalar) (terms : Vec Term)
    (leftIndex rightIndex : Usize)
    (leftWithin : leftIndex.val ≤ left.length) (rightWithin : rightIndex.val ≤ right.length)
    (remaining : (left.length - leftIndex.val) + (right.length - rightIndex.val) ≤ fuel)
    (fits : terms.length + (left.length - leftIndex.val) + (right.length - rightIndex.val) ≤ Usize.max) :
    SparseScalar.checked_sub_loop left right terms leftIndex rightIndex ⦃ outcome =>
      toKernelResult outcome = finishKernelReference (terms.val.map toKernelTerm)
        (RInfScalar.subtractReference fuel (remainingTerms left leftIndex.val)
          (remainingTerms right rightIndex.val)) ⦄ := by
  induction fuel generalizing terms leftIndex rightIndex with
  | zero => exact finish_subtraction left right terms leftIndex rightIndex 0 leftWithin (by omega) (by omega)
  | succ fuel ih =>
    by_cases rightOpen : rightIndex.val < right.length
    · have recurse (accumulated : Vec Term) (nextLeft nextRight : Usize)
          (leftInside : nextLeft.val ≤ left.length) (rightInside : nextRight.val ≤ right.length)
          (remainingInputs : (left.length - nextLeft.val) + (right.length - nextRight.val) ≤ fuel)
          (space : accumulated.length + (left.length - nextLeft.val) +
            (right.length - nextRight.val) ≤ Usize.max)
          (added : List RInfScalar.Term)
          (appended : accumulated.val.map toKernelTerm = terms.val.map toKernelTerm ++ added)
          (rest : RInfScalar.subtractReference (fuel + 1) (remainingTerms left leftIndex.val)
              (remainingTerms right rightIndex.val) =
            (RInfScalar.subtractReference fuel (remainingTerms left nextLeft.val)
              (remainingTerms right nextRight.val)).map (added ++ ·)) :
          SparseScalar.checked_sub_loop left right accumulated nextLeft nextRight ⦃ outcome =>
            toKernelResult outcome = finishKernelReference (terms.val.map toKernelTerm)
              (RInfScalar.subtractReference (fuel + 1) (remainingTerms left leftIndex.val)
                (remainingTerms right rightIndex.val)) ⦄ := by
        apply spec_mono (ih accumulated nextLeft nextRight leftInside rightInside remainingInputs space)
        intro outcome matched
        rw [matched, appended, rest]
        exact prepend_before_finish _ _ _
      have space : terms.length < Usize.max := by omega
      have rightRoom : rightIndex.val < Usize.max := by scalar_tac
      have test : rightIndex < Vec.len right := by scalar_tac
      unfold SparseScalar.checked_sub_loop
      rw [loop.eq_def]
      dsimp only
      unfold SparseScalar.checked_sub_loop.body
      rw [ite_eq_left test, Vec.index_slice_index]
      simp only [Std.bind_assoc]
      apply spec_bind (Vec.index_usize_spec right rightIndex rightOpen)
      intro b atRight
      apply spec_bind (extracted_order_at left leftIndex b)
      intro choice chosen
      subst choice
      cases order : orderAt left leftIndex b
      case lt =>
        have leftOpen : leftIndex.val < left.length := order_at_open left leftIndex b (by rw [order]; decide)
        have leftRoom : leftIndex.val < Usize.max := by scalar_tac
        rw [Vec.index_slice_index]
        change (Std.bind (Std.bind (Vec.index_usize left leftIndex) _) _) ⦃ _ ⦄
        rw [Std.bind_assoc]
        apply spec_bind (Vec.index_usize_spec left leftIndex leftOpen)
        intro a atLeft
        have exactOrder : phaseCompare a.phase b.phase = .lt := by
          simpa only [orderAt, dite_eq_left leftOpen, atLeft] using order
        change (Std.bind (Std.bind (Vec.push terms a) _) _) ⦃ _ ⦄
        rw [Std.bind_assoc]
        apply spec_bind (Vec.push_spec terms a space)
        intro accumulated appended
        change (Std.bind (Std.bind (leftIndex + 1#usize : Result Usize) _) _) ⦃ _ ⦄
        rw [Std.bind_assoc]
        apply spec_bind (advance_index leftIndex leftRoom)
        intro nextLeft advanced
        rw [Std.bind_ok]
        change SparseScalar.checked_sub_loop left right accumulated nextLeft rightIndex ⦃ _ ⦄
        have size : accumulated.length = terms.length + 1 := by
          change accumulated.val.length = terms.val.length + 1
          simp [appended]
        apply recurse accumulated nextLeft rightIndex (by omega) rightWithin (by omega) (by omega)
          [toKernelTerm a]
        · simp [appended]
        · rw [advanced]
          exact reference_consumes_left left right leftIndex rightIndex a b leftOpen rightOpen
            atLeft atRight exactOrder fuel
      case gt =>
        change (Std.bind (Std.bind b.checked_neg _) _) ⦃ _ ⦄
        rw [Std.bind_assoc]
        apply spec_bind (negated_term_agrees b)
        intro result negated
        have ref := reference_consumes_right left right leftIndex rightIndex b rightOpen atRight order fuel
        rw [negated] at ref
        cases result with
        | Err error =>
          simp [ref, toKernelTermResult, toKernelResult, finishKernelReference, Bind.bind, Except.bind,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
        | Ok negative =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.bind_assoc]
          apply spec_bind (Vec.push_spec terms negative space)
          intro accumulated appended
          apply spec_bind (advance_index rightIndex rightRoom)
          intro nextRight advanced
          change SparseScalar.checked_sub_loop left right accumulated leftIndex nextRight ⦃ _ ⦄
          have size : accumulated.length = terms.length + 1 := by
            change accumulated.val.length = terms.val.length + 1
            simp [appended]
          apply recurse accumulated leftIndex nextRight leftWithin (by omega) (by omega) (by omega)
            [toKernelTerm negative]
          · simp [appended]
          · rw [advanced]
            exact ref
      case eq =>
        have leftOpen : leftIndex.val < left.length := order_at_open left leftIndex b (by rw [order]; decide)
        have leftRoom : leftIndex.val < Usize.max := by scalar_tac
        rw [Vec.index_slice_index]
        change (Std.bind (Std.bind (Vec.index_usize left leftIndex) _) _) ⦃ _ ⦄
        rw [Std.bind_assoc]
        apply spec_bind (Vec.index_usize_spec left leftIndex leftOpen)
        intro a atLeft
        have exactOrder : phaseCompare a.phase b.phase = .eq := by
          simpa only [orderAt, dite_eq_left leftOpen, atLeft] using order
        change (Std.bind (Std.bind (subtract_coefficients a.coefficient b.coefficient) _) _) ⦃ _ ⦄
        rw [Std.bind_assoc]
        apply spec_bind (extracted_subtracted_coefficients_agree a.coefficient b.coefficient)
        intro result shared
        have ref := reference_consumes_both left right leftIndex rightIndex a b leftOpen rightOpen
          atLeft atRight exactOrder fuel result shared
        cases result with
        | Err error =>
          simp [ref, prepend_difference, toKernelResult, finishKernelReference, Bind.bind, Except.bind,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
        | Ok coefficient =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.bind_assoc]
          apply spec_bind (append_coefficient terms a coefficient space)
          intro accumulated appended
          apply spec_bind (advance_index leftIndex leftRoom)
          intro nextLeft advancedLeft
          apply spec_bind (advance_index rightIndex rightRoom)
          intro nextRight advancedRight
          change SparseScalar.checked_sub_loop left right accumulated nextLeft nextRight ⦃ _ ⦄
          have size : accumulated.length ≤ terms.length + 1 := by
            change accumulated.val.length ≤ terms.val.length + 1
            cases coefficient <;> simp [appended]
          apply recurse accumulated nextLeft nextRight (by omega) (by omega) (by omega) (by omega)
            (coefficient.map (fun value => toKernelTerm { a with coefficient := value })).toList
          · cases coefficient <;> simp [appended]
          · rw [advancedLeft, advancedRight]
            exact ref
    · exact finish_subtraction left right terms leftIndex rightIndex (fuel + 1) leftWithin (by omega) (by omega)

/-- Public Rust and Lean sparse subtraction agree for every corresponding pair of supports
whose combined length fits in the machine index type. -/
theorem extracted_and_kernel_checked_sub (rustLeft rustRight : SparseScalar)
    (leanLeft leanRight : RInfScalar.Scalar)
    (left : leanLeft.terms = rustLeft.val.map toKernelTerm)
    (right : leanRight.terms = rustRight.val.map toKernelTerm)
    (fits : rustLeft.length + rustRight.length ≤ Usize.max) :
    rustLeft.checked_sub rustRight ⦃ outcome =>
      (RInfScalar.checkedSub leanLeft leanRight).map RInfScalar.Scalar.terms = toKernelResult outcome ⦄ := by
  apply spec_mono (subtraction_loop (rustLeft.length + rustRight.length) rustLeft rustRight (Vec.new Term)
    0#usize 0#usize (by simp) (by simp) (by simp) (by simpa using fits))
  intro outcome matched
  rw [RInfScalar.checkedSub_eq_reference, left, right, matched]
  simp only [List.length_map, remainingTerms, UScalar.ofNatCore_val_eq, List.drop_zero, Vec.from_val, List.map_nil]
  rfl

/-- The wire codec's 4,096 terms per operand fit the subtraction index bound. -/
theorem extracted_and_kernel_checked_sub_at_capacity (rustLeft rustRight : SparseScalar)
    (leanLeft leanRight : RInfScalar.Scalar)
    (left : leanLeft.terms = rustLeft.val.map toKernelTerm)
    (right : leanRight.terms = rustRight.val.map toKernelTerm)
    (leftFits : rustLeft.length ≤ MAX_TERMS.val) (rightFits : rustRight.length ≤ MAX_TERMS.val) :
    rustLeft.checked_sub rustRight ⦃ outcome =>
      (RInfScalar.checkedSub leanLeft leanRight).map RInfScalar.Scalar.terms = toKernelResult outcome ⦄ := by
  have cap : MAX_TERMS.val = 4096 := by
    unfold MAX_TERMS
    scalar_tac
  have word : 8192 ≤ Usize.max := by scalar_tac
  exact extracted_and_kernel_checked_sub rustLeft rustRight leanLeft leanRight left right (by omega)

#print axioms extracted_and_kernel_checked_sub
#print axioms extracted_and_kernel_checked_sub_at_capacity

end RInfScalarResearch
