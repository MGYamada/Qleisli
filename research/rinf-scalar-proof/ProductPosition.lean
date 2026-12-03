import SingletonAddition

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

open QleisliKernel

private theorem extracted_phase_lt (left right : Phase) :
    core.cmp.PartialOrd.lt.trait_default Phase.Insts.CoreCmpPartialOrdPhase left right =
      .ok (decide (RInfScalar.phaseOrder (toKernelPhase left) (toKernelPhase right) = .lt)) := by
  simp [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default,
    core.cmp.PartialOrd.lt_body, Phase.Insts.CoreCmpPartialOrdPhase.partial_cmp, extracted_phase_compare,
    RInfScalar.phase_order_exact, toKernelPhase]

private def kernelTerms (terms : Slice Term) : Array RInfScalar.Term :=
  (terms.val.map toKernelTerm).toArray

private theorem kernelTerms_size (terms : Slice Term) : (kernelTerms terms).size = terms.length := by
  simp [kernelTerms, Slice.length]

private theorem position_loop_agrees (terms : Slice Term) (phase : Phase) (lower upper : Usize)
    (nonemptyOrDone : lower.val ≤ upper.val) (within : upper.val ≤ (kernelTerms terms).size) :
    product_position_loop terms phase lower upper ⦃ index =>
      index.val = RInfScalar.productPosition (kernelTerms terms) (toKernelPhase phase)
        lower.val upper.val within ⦄ := by
  unfold product_position_loop
  rw [loop.eq_def]
  simp only [product_position_loop.body]
  by_cases openRange : lower.val < upper.val
  · rw [ite_eq_left (show lower < upper from openRange)]
    simp only [Std.bind_assoc]
    apply spec_bind (Usize.sub_spec nonemptyOrDone)
    intro span exactSpan
    apply spec_bind (Usize.div_spec span (y := 2#usize) (by scalar_tac))
    intro half exactHalf
    have halfValue : half.val = (upper.val - lower.val) / 2 := by
      have divisor : (2#usize).val = 2 := by scalar_tac
      simpa only [exactSpan.1, divisor] using exactHalf
    have upperFits : upper.val ≤ Usize.max := by scalar_tac
    have sumFits : lower.val + half.val ≤ Usize.max := by omega
    apply spec_bind (Usize.add_spec sumFits)
    intro middle exactMiddle
    have middleValue : middle.val = lower.val + (upper.val - lower.val) / 2 := by
      rw [exactMiddle, halfValue]
    have middleWithin : middle.val < terms.length := by
      rw [kernelTerms_size] at within
      omega
    apply spec_bind (Slice.index_usize_spec terms middle middleWithin)
    intro current read
    rw [extracted_phase_lt]
    simp only [Std.bind_ok]
    have phaseRead :
        ((kernelTerms terms)[lower.val + (upper.val - lower.val) / 2]'(by
          rw [kernelTerms_size]; omega)).phase = toKernelPhase current.phase := by
      simp [kernelTerms, read, middleValue, toKernelTerm]
    rw [RInfScalar.productPosition_step, dite_eq_left openRange]
    dsimp only
    rw [phaseRead]
    by_cases earlier : RInfScalar.phaseOrder (toKernelPhase current.phase) (toKernelPhase phase) = .lt
    · simp only [earlier, decide_true, ite_true, Std.bind_assoc]
      apply spec_bind (advance_index middle (by omega))
      intro next advanced
      simp only [Std.bind_ok]
      simpa only [product_position_loop, product_position_loop.body, advanced, middleValue] using
        position_loop_agrees terms phase next upper (by omega) within
    · simp only [earlier, decide_false, Bool.false_eq_true, ite_false, Std.bind_ok]
      have reducedWithin : middle.val ≤ (kernelTerms terms).size := by omega
      simpa only [product_position_loop, product_position_loop.body, middleValue] using
        position_loop_agrees terms phase lower middle (by omega) reducedWithin
  · rw [ite_eq_right (show ¬ lower < upper from openRange)]
    rw [RInfScalar.productPosition_step, dite_eq_right openRange]
    simp only [Std.bind_ok, spec_ok]
termination_by upper.val - lower.val
decreasing_by all_goals omega

/-- The Rust slice search and Lean array search return the same insertion index. -/
theorem extracted_product_position_agrees (terms : Slice Term) (phase : Phase) :
    product_position terms phase ⦃ index =>
      index.val = RInfScalar.productPosition (terms.val.map toKernelTerm).toArray
        (toKernelPhase phase) 0 (terms.val.map toKernelTerm).toArray.size (Nat.le_refl _) ⦄ := by
  unfold product_position
  have size : (Slice.len terms).val = (kernelTerms terms).size := by
    rw [Slice.len_val, kernelTerms_size]
  have initial := position_loop_agrees terms phase 0#usize (Slice.len terms) (by scalar_tac) size.le
  have zero : (0#usize).val = 0 := by scalar_tac
  simpa only [zero, size, kernelTerms] using initial

#print axioms extracted_product_position_agrees

end RInfScalarResearch
