import PhaseOrder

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

private abbrev MergeState := SparseScalar × SparseScalar × Vec Term × Usize × Usize
private abbrev MergeAnswer := core.result.Result SparseScalar ScalarError

private structure MergeUpdate where
  term : Option Term
  leftAdvance : Nat
  rightAdvance : Nat

private def phaseCompare (left right : Phase) : Ordering :=
  compare (left.numerator.val * 2 ^ right.exponent.val)
    (right.numerator.val * 2 ^ left.exponent.val)

/-- The list-level step uses natural indices and exact phase order. Coefficient
addition retains the extracted result so that its implementation can be verified separately. -/
private def mergeStep (left right : Term) : Result (core.result.Result MergeUpdate ScalarError) :=
  match phaseCompare left.phase right.phase with
  | .lt => .ok (.Ok ⟨some left, 1, 0⟩)
  | .gt => .ok (.Ok ⟨some right, 0, 1⟩)
  | .eq => do
    let combined ← add_coefficients left.coefficient right.coefficient
    pure (match combined with
      | .Ok coefficient => .Ok ⟨coefficient.map (fun value => {left with coefficient := value}), 1, 1⟩
      | .Err error => .Err error)

private def StepMatches (left right : SparseScalar) (terms : Vec Term)
    (leftIndex rightIndex : Usize) :
    core.result.Result MergeUpdate ScalarError → ControlFlow MergeState MergeAnswer → Prop
  | .Ok update, .cont (nextLeft, nextRight, appended, nextLeftIndex, nextRightIndex) =>
    nextLeft = left ∧ nextRight = right ∧
    appended.val = terms.val ++ update.term.toList ∧
    nextLeftIndex.val = leftIndex.val + update.leftAdvance ∧
    nextRightIndex.val = rightIndex.val + update.rightAdvance
  | .Err expected, .done (.Err actual) => actual = expected
  | _, _ => False

private theorem advance_index (index : Usize) (fits : index.val < Usize.max) :
    (index + 1#usize : Result Usize) ⦃ next => next.val = index.val + 1 ⦄ := by
  apply spec_mono (Usize.add_spec (by scalar_tac))
  intro next added
  scalar_tac

private theorem append_coefficient (terms : Vec Term) (left : Term)
    (coefficient : Option Coefficient) (room : terms.length < Usize.max) :
    (match coefficient with
      | none => .ok terms
      | some value => terms.push { left with coefficient := value }) ⦃
      extended => extended.val =
        terms.val ++ (coefficient.map (fun value => { left with coefficient := value })).toList ⦄ := by
  cases coefficient with
  | none => simp
  | some value => exact Vec.push_spec _ _ room

/-- Every nonempty-pair step of the extracted loop follows the list-level
choice, including the appended term, both cursors and coefficient errors. -/
theorem extracted_open_merge_step (left right : SparseScalar) (terms : Vec Term)
    (leftIndex rightIndex : Usize)
    (leftOpen : leftIndex.val < left.length) (rightOpen : rightIndex.val < right.length)
    (room : terms.length < Usize.max)
    (expected : core.result.Result MergeUpdate ScalarError)
    (step : mergeStep left.val[leftIndex.val] right.val[rightIndex.val] = .ok expected) :
    SparseScalar.checked_add_loop.body left right terms leftIndex rightIndex ⦃
      branch => StepMatches left right terms leftIndex rightIndex expected branch ⦄ := by
  unfold SparseScalar.checked_add_loop.body
  dsimp only
  have lTest : leftIndex < Vec.len left := by scalar_tac
  have rTest : rightIndex < Vec.len right := by scalar_tac
  rw [ite_eq_left lTest, ite_eq_left rTest, Vec.index_slice_index]
  apply spec_bind (Vec.index_usize_spec left leftIndex leftOpen)
  intro leftHead leftAt
  rw [Vec.index_slice_index]
  apply spec_bind (Vec.index_usize_spec right rightIndex rightOpen)
  intro rightHead rightAt
  rw [← leftAt, ← rightAt] at step
  rw [extracted_phase_compare, Std.bind_ok]
  change (match phaseCompare leftHead.phase rightHead.phase with
    | .lt => _
    | .eq => _
    | .gt => _) ⦃ _ ⦄
  have leftRoom : leftIndex.val < Usize.max := by scalar_tac
  have rightRoom : rightIndex.val < Usize.max := by scalar_tac
  cases order : phaseCompare leftHead.phase rightHead.phase with
  | lt =>
    simp [mergeStep, order] at step
    subst expected
    apply spec_bind (Vec.push_spec terms leftHead room)
    intro output appended
    apply spec_bind (advance_index leftIndex leftRoom)
    intro next advanced
    simp [StepMatches, appended, advanced]
  | gt =>
    simp [mergeStep, order] at step
    subst expected
    apply spec_bind (Vec.push_spec terms rightHead room)
    intro output appended
    apply spec_bind (advance_index rightIndex rightRoom)
    intro next advanced
    simp [StepMatches, appended, advanced]
  | eq =>
    cases coefficient : add_coefficients leftHead.coefficient rightHead.coefficient using Result.cases with
    | vis effect continuation => simp [mergeStep, order, coefficient] at step
    | div => simp [mergeStep, order, coefficient] at step
    | ret returned =>
      rw [Std.bind_ok]
      cases returned with
      | Err error =>
        simp [mergeStep, order, coefficient, Std.pure_tc_eq] at step
        subst expected
        simp [StepMatches, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok combined =>
        simp [mergeStep, order, coefficient, Std.pure_tc_eq] at step
        subst expected
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        apply spec_bind (append_coefficient terms leftHead combined room)
        intro output appended
        apply spec_bind (advance_index leftIndex leftRoom)
        intro nextLeft advancedLeft
        apply spec_bind (advance_index rightIndex rightRoom)
        intro nextRight advancedRight
        simp [StepMatches, appended, advancedLeft, advancedRight]


/-- A successful reference step consumes at least one input term, and appends
at most as many terms as it consumes. These are the measures of the merge loop. -/
private theorem merge_step_advances (left right : Term) (update : MergeUpdate)
    (step : mergeStep left right = .ok (.Ok update)) :
    update.leftAdvance ≤ 1 ∧ update.rightAdvance ≤ 1 ∧
      0 < update.leftAdvance + update.rightAdvance ∧
      update.term.toList.length ≤ update.leftAdvance + update.rightAdvance := by
  cases order : phaseCompare left.phase right.phase with
  | lt => simp [mergeStep, order] at step; subst update; simp
  | gt => simp [mergeStep, order] at step; subst update; simp
  | eq =>
    cases coefficient : add_coefficients left.coefficient right.coefficient using Result.cases with
    | vis effect continuation => simp [mergeStep, order, coefficient] at step
    | div => simp [mergeStep, order, coefficient] at step
    | ret result =>
      cases result with
      | Err error => simp [mergeStep, order, coefficient, Std.pure_tc_eq] at step
      | Ok combined =>
        simp [mergeStep, order, coefficient, Std.pure_tc_eq] at step
        subst update
        cases combined <;> simp


/-- The loop's remaining-input measure decreases. The sum of the accumulated
and remaining terms never grows on a successful step. -/
private theorem merge_step_bounds (left right : SparseScalar) (terms : Vec Term)
    (leftIndex rightIndex : Usize)
    (leftOpen : leftIndex.val < left.length) (rightOpen : rightIndex.val < right.length)
    (update : MergeUpdate)
    (step : mergeStep left.val[leftIndex.val] right.val[rightIndex.val] = .ok (.Ok update))
    (next : MergeState)
    (matchedStep : StepMatches left right terms leftIndex rightIndex (.Ok update) (.cont next)) :
    let (_, _, nextTerms, nextLeft, nextRight) := next
    let remaining := (left.length - leftIndex.val) + (right.length - rightIndex.val)
    let nextRemaining := (left.length - nextLeft.val) + (right.length - nextRight.val)
    nextLeft.val ≤ left.length ∧ nextRight.val ≤ right.length ∧
      nextRemaining < remaining ∧ nextTerms.length + nextRemaining ≤ terms.length + remaining := by
  rcases next with ⟨nextLeft, nextRight, nextTerms, nextLeftIndex, nextRightIndex⟩
  simp only [StepMatches] at matchedStep
  rcases matchedStep with ⟨_, _, appended, leftAdvanced, rightAdvanced⟩
  have ⟨leftByOne, rightByOne, advances, appends⟩ :=
    merge_step_advances left.val[leftIndex.val] right.val[rightIndex.val] update step
  have length : nextTerms.length = terms.length + update.term.toList.length := by
    change nextTerms.val.length = _
    rw [appended, List.length_append]
  dsimp only
  omega

#print axioms extracted_add_empty_left
#print axioms extracted_add_empty_right
#print axioms extracted_add_empty_left_refuses
#print axioms extracted_add_empty_right_refuses
#print axioms extracted_open_merge_step
#print axioms merge_step_advances
#print axioms merge_step_bounds
