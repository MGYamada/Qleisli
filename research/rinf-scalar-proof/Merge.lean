import ExtractedScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP
open alloc.vec (Vec)

private theorem spec_to_ok {α : Type} {result : Result α} {value : α} :
    result ⦃ actual => actual = value ⦄ → result = .ok value := by
  cases result <;> simp

private theorem extend_terms (terms : Vec Term) (tail : Slice Term)
    (fits : terms.length + tail.length ≤ Usize.max) :
    Vec.extend_from_slice Term.Insts.CoreCloneClone terms tail
      ⦃ extended => extended.val = terms.val ++ tail.val ⦄ := by
  unfold Vec.extend_from_slice
  rw [dite_eq_left fits]
  apply spec_bind (List.clone_spec (by intros; rfl))
  intro cloned facts
  simpa using facts.1

-- Capacity is checked after both unchecked suffixes have been copied.
private def MergeResult (expected : List Term) : core.result.Result SparseScalar ScalarError → Prop
  | .Ok scalar => scalar.val = expected ∧ expected.length ≤ MAX_TERMS.val
  | .Err error => error = .Capacity ∧ MAX_TERMS.val < expected.length

private theorem finish_merge_body (left right : SparseScalar) (terms : Vec Term)
    (leftIndex rightIndex : Usize)
    (leftWithin : leftIndex.val ≤ left.length) (rightWithin : rightIndex.val ≤ right.length)
    (exhausted : leftIndex.val = left.length ∨ rightIndex.val = right.length)
    (fits : terms.length + (left.length - leftIndex.val) +
      (right.length - rightIndex.val) ≤ Usize.max) :
    SparseScalar.checked_add_loop.body left right terms leftIndex rightIndex
      ⦃ branch => match branch with
        | .cont _ => False
        | .done result => MergeResult
            (terms.val ++ left.val.drop leftIndex.val ++ right.val.drop rightIndex.val) result ⦄ := by
  unfold SparseScalar.checked_add_loop.body
  dsimp only
  by_cases leftOpen : leftIndex < Vec.len left <;> first
  | rw [ite_eq_right leftOpen]
  | have rightClosed : ¬ rightIndex < Vec.len right := by
      rcases exhausted with leftEnd | rightEnd <;> scalar_tac
    rw [ite_eq_left leftOpen, ite_eq_right rightClosed]
  all_goals
    apply spec_bind (Vec.index_RangeFrom_spec left { start := leftIndex } leftWithin)
    intro leftSuffix leftFacts
    dsimp only at leftFacts
    apply spec_bind (extend_terms terms leftSuffix (by rw [leftFacts.2]; omega))
    intro withLeftTerms withLeft
    apply spec_bind (Vec.index_RangeFrom_spec right { start := rightIndex } rightWithin)
    intro rightSuffix rightFacts
    dsimp only at rightFacts
    have prefixSize : withLeftTerms.length = terms.length + (left.length - leftIndex.val) := by
      change withLeftTerms.val.length = _
      rw [withLeft, List.length_append]
      exact congrArg (terms.length + ·) leftFacts.2
    apply spec_bind (extend_terms withLeftTerms rightSuffix (by rw [prefixSize, rightFacts.2]; exact fits))
    intro result bytes
    have resultTerms : result.val =
        terms.val ++ left.val.drop leftIndex.val ++ right.val.drop rightIndex.val := by
      rw [bytes, withLeft, leftFacts.1, rightFacts.1]
    have resultSize : (Vec.len result).val =
        (terms.val ++ left.val.drop leftIndex.val ++ right.val.drop rightIndex.val).length := by
      rw [Vec.len_val]
      exact congrArg List.length resultTerms
    by_cases tooMany : MAX_TERMS < Vec.len result
    · rw [ite_eq_left tooMany]
      simp only [spec_ok, MergeResult, true_and]
      scalar_tac
    · rw [ite_eq_right tooMany]
      simp only [spec_ok, MergeResult]
      exact ⟨resultTerms, by scalar_tac⟩

private theorem finish_merge (left right : SparseScalar) (terms : Vec Term)
    (leftIndex rightIndex : Usize)
    (leftWithin : leftIndex.val ≤ left.length) (rightWithin : rightIndex.val ≤ right.length)
    (exhausted : leftIndex.val = left.length ∨ rightIndex.val = right.length)
    (fits : terms.length + (left.length - leftIndex.val) +
      (right.length - rightIndex.val) ≤ Usize.max) :
    SparseScalar.checked_add_loop left right terms leftIndex rightIndex
      ⦃ result => MergeResult
        (terms.val ++ left.val.drop leftIndex.val ++ right.val.drop rightIndex.val) result ⦄ := by
  unfold SparseScalar.checked_add_loop
  rw [loop.eq_def]
  apply spec_bind (finish_merge_body left right terms leftIndex rightIndex
    leftWithin rightWithin exhausted fits)
  intro branch post
  cases branch with
  | cont next => exact post.elim
  | done value => exact (spec_ok _).2 post

private theorem merge_empty_left_spec (right : SparseScalar) :
    SparseScalar.checked_add (Vec.new Term) right ⦃ result => MergeResult right.val result ⦄ := by
  unfold SparseScalar.checked_add
  convert finish_merge (Vec.new Term) right (Vec.new Term) 0#usize 0#usize
    (by simp) (by simp) (Or.inl (by simp)) (by simp) using 1
  simp

private theorem merge_empty_right_spec (left : SparseScalar) :
    SparseScalar.checked_add left (Vec.new Term) ⦃ result => MergeResult left.val result ⦄ := by
  unfold SparseScalar.checked_add
  convert finish_merge left (Vec.new Term) (Vec.new Term) 0#usize 0#usize
    (by simp) (by simp) (Or.inr (by simp)) (by simp) using 1
  simp

private theorem merge_identity {value : SparseScalar}
    (fits : value.length ≤ MAX_TERMS.val)
    (result : core.result.Result SparseScalar ScalarError) (spec : MergeResult value.val result) :
    result = .Ok value := by
  cases result with
  | Ok actual =>
    exact congrArg core.result.Result.Ok (Vec.ext _ _ spec.1)
  | Err error => exact (Nat.not_lt_of_ge fits spec.2).elim

/-- Adding empty support on the left returns the original right support when it fits. -/
theorem extracted_add_empty_left (value : SparseScalar) (fits : value.length ≤ MAX_TERMS.val) :
    SparseScalar.checked_add (Vec.new Term) value = .ok (.Ok value) := by
  apply spec_to_ok
  apply spec_mono (merge_empty_left_spec value)
  exact merge_identity fits

/-- Adding empty support on the right returns the original left support when it fits. -/
theorem extracted_add_empty_right (value : SparseScalar) (fits : value.length ≤ MAX_TERMS.val) :
    SparseScalar.checked_add value (Vec.new Term) = .ok (.Ok value) := by
  apply spec_to_ok
  apply spec_mono (merge_empty_right_spec value)
  exact merge_identity fits

private theorem merge_capacity {value : SparseScalar}
    (oversized : MAX_TERMS.val < value.length)
    (result : core.result.Result SparseScalar ScalarError) (spec : MergeResult value.val result) :
    result = .Err .Capacity := by
  cases result with
  | Err error => exact congrArg core.result.Result.Err spec.1
  | Ok actual => exact (Nat.not_lt_of_ge spec.2 oversized).elim

/-- Adding empty support on the left still applies the output term limit. -/
theorem extracted_add_empty_left_refuses (value : SparseScalar) (oversized : MAX_TERMS.val < value.length) :
    SparseScalar.checked_add (Vec.new Term) value = .ok (.Err .Capacity) := by
  apply spec_to_ok
  apply spec_mono (merge_empty_left_spec value)
  exact merge_capacity oversized

/-- Adding empty support on the right still applies the output term limit. -/
theorem extracted_add_empty_right_refuses (value : SparseScalar) (oversized : MAX_TERMS.val < value.length) :
    SparseScalar.checked_add value (Vec.new Term) = .ok (.Err .Capacity) := by
  apply spec_to_ok
  apply spec_mono (merge_empty_right_spec value)
  exact merge_capacity oversized

#print axioms extracted_add_empty_left
#print axioms extracted_add_empty_right
#print axioms extracted_add_empty_left_refuses
#print axioms extracted_add_empty_right_refuses
