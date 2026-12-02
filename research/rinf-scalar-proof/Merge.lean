import CoefficientAddition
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

private abbrev ReferenceAnswer := core.result.Result (List Term) ScalarError

private def referenceFinish (terms : List Term) : ReferenceAnswer :=
  if MAX_TERMS.val < terms.length then .Err .Capacity else .Ok terms

-- Fuel is at least the sum of the two input lengths at the checked entry point.
private def referenceMerge : Nat → List Term → List Term → List Term → Result ReferenceAnswer
  | 0, left, right, accumulator => .ok (referenceFinish (accumulator ++ left ++ right))
  | fuel + 1, left, right, accumulator =>
    match left, right with
    | leftHead :: _, rightHead :: _ => do
      let choice ← mergeStep leftHead rightHead
      match choice with
      | .Err error => .ok (.Err error)
      | .Ok update =>
        referenceMerge fuel (left.drop update.leftAdvance)
          (right.drop update.rightAdvance) (accumulator ++ update.term.toList)
    | _, _ => .ok (referenceFinish (accumulator ++ left ++ right))

private theorem reference_left_empty (fuel : Nat) (right accumulator : List Term) :
    referenceMerge fuel [] right accumulator = .ok (referenceFinish (accumulator ++ [] ++ right)) := by
  cases fuel <;> rfl

private theorem reference_right_empty (fuel : Nat) (left accumulator : List Term) :
    referenceMerge fuel left [] accumulator = .ok (referenceFinish (accumulator ++ left ++ [])) := by
  cases fuel <;> cases left <;> rfl

private theorem reference_open (fuel : Nat) (left right accumulator : List Term)
    (leftHead rightHead : Term) (leftTail rightTail : List Term)
    (leftCons : left = leftHead :: leftTail) (rightCons : right = rightHead :: rightTail) :
    referenceMerge (fuel + 1) left right accumulator =
      Std.bind (mergeStep leftHead rightHead) (fun choice =>
        match choice with
        | .Err error => .ok (.Err error)
        | .Ok update => referenceMerge fuel (left.drop update.leftAdvance)
            (right.drop update.rightAdvance) (accumulator ++ update.term.toList)) := by
  subst left
  subst right
  rfl

private def MergeMatches : ReferenceAnswer → MergeAnswer → Prop
  | .Ok expected, .Ok actual => actual.val = expected
  | .Err expected, .Err actual => actual = expected
  | _, _ => False

private theorem finish_matches (terms : List Term) (actual : MergeAnswer)
    (finished : MergeResult terms actual) : MergeMatches (referenceFinish terms) actual := by
  cases actual with
  | Ok value =>
    have fits : ¬ MAX_TERMS.val < terms.length := Nat.not_lt_of_ge finished.2
    simpa only [referenceFinish, fits, ite_false, MergeMatches] using finished.1
  | Err error =>
    rw [referenceFinish, ite_eq_left finished.2]
    exact finished.1

private theorem finish_matches_reference (fuel : Nat) (left right : SparseScalar) (terms : Vec Term)
    (leftIndex rightIndex : Usize)
    (leftWithin : leftIndex.val ≤ left.length) (rightWithin : rightIndex.val ≤ right.length)
    (exhausted : leftIndex.val = left.length ∨ rightIndex.val = right.length)
    (fits : terms.length + (left.length - leftIndex.val) +
      (right.length - rightIndex.val) ≤ Usize.max)
    (expected : ReferenceAnswer)
    (ran : referenceMerge fuel (left.val.drop leftIndex.val) (right.val.drop rightIndex.val)
      terms.val = .ok expected) :
    SparseScalar.checked_add_loop left right terms leftIndex rightIndex ⦃ MergeMatches expected ⦄ := by
  have equation : expected = referenceFinish
      (terms.val ++ left.val.drop leftIndex.val ++ right.val.drop rightIndex.val) := by
    rcases exhausted with leftEnd | rightEnd
    · have empty : left.val.drop leftIndex.val = [] := List.drop_eq_nil_iff.2 leftEnd.ge
      rw [empty, reference_left_empty] at ran
      rw [empty]
      exact (Result.ok_injective ran).symm
    · have empty : right.val.drop rightIndex.val = [] := List.drop_eq_nil_iff.2 rightEnd.ge
      rw [empty, reference_right_empty] at ran
      rw [empty]
      exact (Result.ok_injective ran).symm
  subst expected
  apply spec_mono (finish_merge left right terms leftIndex rightIndex
    leftWithin rightWithin exhausted fits)
  intro actual observed
  exact finish_matches _ actual observed

private theorem bind_returns_input {α β : Type} (input : Result α) (next : α → Result β)
    (value : β) (ran : Std.bind input next = .ok value) :
    ∃ actual, input = .ok actual := by
  cases input using Result.cases with
  | ret actual => exact ⟨actual, rfl⟩
  | vis event continuation => simp at ran
  | div => simp at ran

private theorem failed_step (left right : SparseScalar) (terms : Vec Term)
    (leftIndex rightIndex : Usize) (error : ScalarError) (branch : ControlFlow MergeState MergeAnswer)
    (matchesStep : StepMatches left right terms leftIndex rightIndex (.Err error) branch) :
    branch = .done (.Err error) := by
  cases branch with
  | cont next => exact matchesStep.elim
  | done observed =>
    cases observed with
    | Ok value => exact matchesStep.elim
    | Err actual =>
      change actual = error at matchesStep
      rw [matchesStep]

private theorem merge_loop_matches_reference (fuel : Nat) (left right : SparseScalar)
    (terms : Vec Term) (leftIndex rightIndex : Usize)
    (leftWithin : leftIndex.val ≤ left.length) (rightWithin : rightIndex.val ≤ right.length)
    (enoughFuel : (left.length - leftIndex.val) + (right.length - rightIndex.val) ≤ fuel)
    (fits : terms.length + (left.length - leftIndex.val) +
      (right.length - rightIndex.val) ≤ Usize.max)
    (expected : ReferenceAnswer)
    (ran : referenceMerge fuel (left.val.drop leftIndex.val) (right.val.drop rightIndex.val)
      terms.val = .ok expected) :
    SparseScalar.checked_add_loop left right terms leftIndex rightIndex ⦃ MergeMatches expected ⦄ := by
  induction fuel generalizing terms leftIndex rightIndex with
  | zero =>
    exact finish_matches_reference _ left right terms leftIndex rightIndex leftWithin rightWithin
      (Or.inl (by omega)) fits expected ran
  | succ fuel ih =>
    by_cases leftOpen : leftIndex.val < left.length
    · by_cases rightOpen : rightIndex.val < right.length
      · have leftCons := List.drop_eq_getElem_cons leftOpen
        have rightCons := List.drop_eq_getElem_cons rightOpen
        rw [reference_open _ _ _ _ _ _ _ _ leftCons rightCons] at ran
        obtain ⟨choice, stepped⟩ := bind_returns_input _ _ _ ran
        rw [stepped, Std.bind_ok] at ran
        have room : terms.length < Usize.max := by omega
        unfold SparseScalar.checked_add_loop
        rw [loop.eq_def]
        apply spec_bind (extracted_open_merge_step left right terms leftIndex rightIndex
          leftOpen rightOpen room choice stepped)
        intro branch post
        cases choice with
        | Err error =>
          rw [failed_step _ _ _ _ _ _ _ post]
          dsimp only
          have exactError : (core.result.Result.Err error : ReferenceAnswer) = expected := Result.ok_injective ran
          rw [← exactError]
          simp [MergeMatches]
        | Ok update =>
          cases branch with
          | done result => exact post.elim
          | cont next =>
            have bounds := merge_step_bounds left right terms leftIndex rightIndex leftOpen rightOpen
              update stepped next post
            rcases next with ⟨sourceLeft, sourceRight, nextTerms, nextLeft, nextRight⟩
            dsimp only at bounds
            rcases bounds with ⟨nextLeftWithin, nextRightWithin, decreases, nextFits⟩
            rcases post with ⟨sameLeft, sameRight, appended, advancedLeft, advancedRight⟩
            subst sourceLeft
            subst sourceRight
            have ldrop : left.val.drop nextLeft.val =
                (left.val.drop leftIndex.val).drop update.leftAdvance := by
              rw [List.drop_drop, advancedLeft]
            have rdrop : right.val.drop nextRight.val =
                (right.val.drop rightIndex.val).drop update.rightAdvance := by
              rw [List.drop_drop, advancedRight]
            have nextRan : referenceMerge fuel (left.val.drop nextLeft.val)
                (right.val.drop nextRight.val) nextTerms.val = .ok expected := by
              rw [ldrop, rdrop, appended]
              exact ran
            change SparseScalar.checked_add_loop left right nextTerms nextLeft nextRight ⦃ _ ⦄
            exact ih nextTerms nextLeft nextRight nextLeftWithin nextRightWithin
              (by omega) (by omega) nextRan
      · exact finish_matches_reference _ left right terms leftIndex rightIndex leftWithin rightWithin
          (Or.inr (by omega)) fits expected ran
    · exact finish_matches_reference _ left right terms leftIndex rightIndex leftWithin rightWithin
        (Or.inl (by omega)) fits expected ran

/-- If the reference returns an answer and the total input size fits in a
machine word, extracted public addition returns the same terms or typed error. -/
theorem extracted_checked_add_matches_reference (left right : SparseScalar)
    (fits : left.length + right.length ≤ Usize.max)
    (expected : ReferenceAnswer)
    (ran : referenceMerge (left.length + right.length) left.val right.val [] = .ok expected) :
    SparseScalar.checked_add left right ⦃ MergeMatches expected ⦄ := by
  apply merge_loop_matches_reference (left.length + right.length)
  · simp
  · simp
  · simp
  · simpa using fits
  · simpa using ran

private theorem spec_returns {α : Type} {operation : Result α} {p : Post α}
    (checked : operation ⦃ p ⦄) : ∃ result, operation = .ok result ∧ p result := by
  cases operation using Result.cases with
  | ret actual => exact ⟨actual, rfl, (spec_ok _).1 checked⟩
  | vis event continuation => exact False.elim ((spec_vis _ _).1 checked)
  | div => exact False.elim (spec_div.1 checked)

private theorem merge_step_returns (left right : Term) :
    ∃ choice, mergeStep left right = .ok choice := by
  unfold mergeStep
  cases phaseCompare left.phase right.phase with
  | lt => exact ⟨_, rfl⟩
  | gt => exact ⟨_, rfl⟩
  | eq =>
    obtain ⟨combined, computed, _⟩ := spec_returns
      (RInfScalarResearch.extracted_coefficient_addition left.coefficient right.coefficient)
    rw [computed, Std.bind_ok]
    exact ⟨_, rfl⟩

private theorem reference_merge_returns (fuel : Nat) (left right accumulator : List Term) :
    ∃ result, referenceMerge fuel left right accumulator = .ok result := by
  induction fuel generalizing left right accumulator with
  | zero => exact ⟨_, rfl⟩
  | succ fuel inductionHypothesis =>
    cases left with
    | nil => exact ⟨_, reference_left_empty _ _ _⟩
    | cons leftHead leftTail =>
      cases right with
      | nil => exact ⟨_, reference_right_empty _ _ _⟩
      | cons rightHead rightTail =>
        obtain ⟨choice, stepped⟩ := merge_step_returns leftHead rightHead
        rw [reference_open fuel _ _ _ leftHead rightHead leftTail rightTail rfl rfl,
          stepped, Std.bind_ok]
        cases choice with
        | Err error => exact ⟨_, rfl⟩
        | Ok update => exact inductionHypothesis _ _ _

/-- For input lengths that fit in the machine word, the extracted Rust merge
returns a scalar or typed error that matches the terminating list reference. -/
theorem extracted_checked_add_returns (left right : SparseScalar)
    (fits : left.length + right.length ≤ Usize.max) :
    ∃ expected actual,
      referenceMerge (left.length + right.length) left.val right.val [] = .ok expected ∧
      SparseScalar.checked_add left right = .ok actual ∧ MergeMatches expected actual := by
  obtain ⟨expected, calculated⟩ := reference_merge_returns (left.length + right.length) left.val right.val []
  obtain ⟨actual, returned, matched⟩ :=
    spec_returns (extracted_checked_add_matches_reference left right fits expected calculated)
  exact ⟨expected, actual, calculated, returned, matched⟩

/-- The codec's per-input capacity suffices for the extracted public merge. -/
theorem extracted_checked_add_returns_at_capacity (left right : SparseScalar)
    (leftFits : left.length ≤ MAX_TERMS.val) (rightFits : right.length ≤ MAX_TERMS.val) :
    ∃ expected actual,
      referenceMerge (left.length + right.length) left.val right.val [] = .ok expected ∧
      SparseScalar.checked_add left right = .ok actual ∧ MergeMatches expected actual := by
  have cap : MAX_TERMS.val = 4096 := by
    unfold MAX_TERMS
    scalar_tac
  have word : 8192 ≤ Usize.max := by scalar_tac
  apply extracted_checked_add_returns
  omega

private def singleton_coefficients (phase : Phase) :
    RInfScalarResearch.CoefficientAnswer → ReferenceAnswer
  | .Ok coefficient => .Ok (coefficient.toList.map (Term.mk phase))
  | .Err error => .Err error

private theorem reference_single_phase (phase : Phase) (a b : Coefficient)
    (outcome : RInfScalarResearch.CoefficientAnswer)
    (coefficients : add_coefficients a b = .ok outcome) :
    referenceMerge 2 [⟨phase, a⟩] [⟨phase, b⟩] [] =
      .ok (singleton_coefficients phase outcome) := by
  have same : phaseCompare phase phase = .eq := Nat.compare_eq_eq.2 rfl
  have cap : MAX_TERMS.val = 4096 := by
    unfold MAX_TERMS
    scalar_tac
  cases outcome with
  | Err error => simp [referenceMerge, mergeStep, same, coefficients, Std.bind_ok, pure, singleton_coefficients]
  | Ok coeff =>
    cases coeff <;>
      simp [referenceMerge, mergeStep, same, coefficients, Std.bind_ok, pure, singleton_coefficients,
        referenceFinish, cap]

/-- On equal-phase singleton supports the Rust merge either retains the
coefficient adder's nonzero result or propagates its zero result or refusal. -/
theorem extracted_checked_add_single_phase (left right : SparseScalar) (phase : Phase) (a b : Coefficient)
    (leftTerms : left.val = [⟨phase, a⟩]) (rightTerms : right.val = [⟨phase, b⟩])
    (outcome : RInfScalarResearch.CoefficientAnswer)
    (coefficients : add_coefficients a b = .ok outcome) :
    SparseScalar.checked_add left right ⦃ produced =>
      match outcome, produced with
      | .Ok coefficient, .Ok terms => terms.val = coefficient.toList.map (Term.mk phase)
      | .Err expected, .Err actual => actual = expected
      | _, _ => False ⦄ := by
  have size : left.length + right.length = 2 := by
    change left.val.length + right.val.length = 2
    rw [leftTerms, rightTerms]
    rfl
  have fits : left.length + right.length ≤ Usize.max := by
    rw [size]
    scalar_tac
  have reference : referenceMerge (left.length + right.length) left.val right.val [] =
      .ok (singleton_coefficients phase outcome) := by
    rw [size, leftTerms, rightTerms]
    exact reference_single_phase phase a b outcome coefficients
  apply spec_mono (extracted_checked_add_matches_reference left right fits _ reference)
  intro produced observed
  cases outcome <;> cases produced <;> exact observed

#print axioms extracted_add_empty_left
#print axioms extracted_add_empty_right
#print axioms extracted_add_empty_left_refuses
#print axioms extracted_add_empty_right_refuses
#print axioms extracted_open_merge_step
#print axioms merge_step_advances
#print axioms merge_step_bounds
#print axioms extracted_checked_add_matches_reference
#print axioms extracted_checked_add_returns
#print axioms extracted_checked_add_returns_at_capacity
#print axioms extracted_checked_add_single_phase
