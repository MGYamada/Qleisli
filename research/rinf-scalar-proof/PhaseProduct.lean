import PhaseReduction

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

open QleisliKernel

private theorem phase_shift_bound (value : U64) (shift : Nat) (within : shift ≤ 63) :
    value.val <<< shift < 2 ^ 127 := by
  have fits : value.val < 2 ^ 64 := by scalar_tac
  rw [Nat.shiftLeft_eq]
  calc
    _ < 2 ^ 64 * 2 ^ shift := Nat.mul_lt_mul_of_pos_right fits (Nat.two_pow_pos _)
    _ ≤ 2 ^ 64 * 2 ^ 63 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two within)
    _ = 2 ^ 127 := by decide

private theorem exact_phase_shift (value : U64) (shift : U32) (within : shift.val ≤ 63) :
    (UScalar.cast .U128 value <<< shift) ⦃ aligned => aligned.val = value.val <<< shift.val ⦄ := by
  have fits : value.val < 2 ^ 128 := by scalar_tac
  have widened : (UScalar.cast .U128 value).val = value.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt fits
  apply spec_mono (U128.ShiftLeft_spec (UScalar.cast .U128 value) shift (by omega))
  intro aligned shifted
  have small := phase_shift_bound value shift.val within
  rw [shifted.1, widened, U128.size_eq, Nat.mod_eq_of_lt (by omega)]

private theorem exact_phase_sum (left right : U64) (leftShift rightShift : U32)
    (leftFits : leftShift.val ≤ 63) (rightFits : rightShift.val ≤ 63) :
    (do
      let a ← (UScalar.cast .U128 left) <<< leftShift
      let b ← (UScalar.cast .U128 right) <<< rightShift
      a + b) ⦃ sum => sum.val = (left.val <<< leftShift.val) + (right.val <<< rightShift.val) ⦄ := by
  apply spec_bind (exact_phase_shift left leftShift leftFits)
  intro a exactA
  apply spec_bind (exact_phase_shift right rightShift rightFits)
  intro b exactB
  have aSmall := phase_shift_bound left leftShift.val leftFits
  have bSmall := phase_shift_bound right rightShift.val rightFits
  have fits : a.val + b.val ≤ U128.max := by
    rw [U128.max_eq, exactA, exactB]
    omega
  apply spec_mono (U128.add_spec (x := a) (y := b) fits)
  intro sum exactSum
  rw [exactSum, exactA, exactB]

private theorem signed_phase_sum (numerator : U128) :
    (UScalar.hcast .I128 numerator).val =
      if numerator.val < 2 ^ 127 then (numerator.val : Int) else (numerator.val : Int) - 2 ^ 128 := by
  have fits : (numerator.val : Int) < (2 : Int) ^ 128 := by scalar_tac
  rw [UScalar.hcast_val_eq]
  change Int.bmod (numerator.val : Int) (2 ^ 128) = _
  rw [Int.bmod_def]
  have remainder : (numerator.val : Int) % (↑((2 ^ 128 : Nat)) : Int) = (numerator.val : Int) := by
    change (numerator.val : Int) % ((2 : Int) ^ 128) = _
    exact Int.emod_eq_of_lt (by omega) fits
  rw [remainder]
  split <;> split <;> omega

private theorem reduce_aligned_product (numerator : U128) (exponent : U32) :
    (do
      let largest ← lift (IScalar.hcast .U128 core.num.I128.MAX)
      if numerator > largest then
        if exponent > 128#u32 then .ok (.Err .Capacity)
        else Phase.reduce_signed (UScalar.hcast .I128 numerator) exponent
      else Phase.reduce_signed (UScalar.hcast .I128 numerator) exponent) ⦃ result =>
        toKernelPhaseResult result =
          if numerator.val < 2 ^ 127 then
            RInfScalar.phaseReductionReference (Int.ofNat numerator.val) exponent.val
          else if exponent.val ≤ 128 then
            RInfScalar.phaseReductionReference (Int.ofNat numerator.val - 2 ^ 128) exponent.val
          else .error .capacity ⦄ := by
  simp only [lift, Std.bind_ok]
  have largest : (IScalar.hcast .U128 core.num.I128.MAX).val = 2 ^ 127 - 1 := by cbv
  by_cases small : numerator.val < 2 ^ 127
  · have machine : ¬ (IScalar.hcast .U128 core.num.I128.MAX) < numerator := by
      change ¬ (IScalar.hcast .U128 core.num.I128.MAX).val < numerator.val
      rw [largest]
      omega
    rw [ite_eq_right machine, ite_eq_left small]
    have cast := signed_phase_sum numerator
    rw [ite_eq_left small] at cast
    apply spec_mono (extracted_phase_reduction_agrees (UScalar.hcast .I128 numerator) exponent)
    intro result reduced
    rw [reduced, cast]
    rfl
  · have machine : (IScalar.hcast .U128 core.num.I128.MAX) < numerator := by
      change (IScalar.hcast .U128 core.num.I128.MAX).val < numerator.val
      rw [largest]
      omega
    rw [ite_eq_left machine, ite_eq_right small]
    by_cases short : exponent.val ≤ 128
    · rw [ite_eq_right (show ¬ 128#u32 < exponent from Nat.not_lt.mpr short), ite_eq_left short]
      have cast := signed_phase_sum numerator
      rw [ite_eq_right small] at cast
      apply spec_mono (extracted_phase_reduction_agrees (UScalar.hcast .I128 numerator) exponent)
      intro result reduced
      rw [reduced, cast]
      rfl
    · rw [ite_eq_left (show 128#u32 < exponent from Nat.lt_of_not_ge short), ite_eq_right short, spec_ok]
      rfl

/-- Extracted Rust and production Lean combine phase keys identically for all machine inputs. -/
theorem extracted_phase_product_agrees (left right : Phase) :
    Phase.multiply left right ⦃ result =>
      toKernelPhaseResult result = RInfScalar.phaseProductReference (toKernelPhase left) (toKernelPhase right) ⦄ := by
  unfold Phase.multiply RInfScalar.phaseProductReference toKernelPhase
  by_cases leftZero : left.numerator = 0#u64
  · have zero : left.numerator.val = 0 := by scalar_tac
    rw [ite_eq_left leftZero, ite_eq_left zero, spec_ok]
    rfl
  · have leftNonzero : left.numerator.val ≠ 0 := by scalar_tac
    rw [ite_eq_right leftZero, ite_eq_right leftNonzero]
    by_cases rightZero : right.numerator = 0#u64
    · have zero : right.numerator.val = 0 := by scalar_tac
      rw [ite_eq_left rightZero, ite_eq_left zero, spec_ok]
      rfl
    · have rightNonzero : right.numerator.val ≠ 0 := by scalar_tac
      rw [ite_eq_right rightZero, ite_eq_right rightNonzero]
      simp only [lift, Std.bind_ok]
      let exponent := core.cmp.impls.OrdU32.max left.exponent right.exponent
      have exactExponent : exponent.val = max left.exponent.val right.exponent.val :=
        core.cmp.impls.OrdU32.max_val _ _
      have fitsLeft : left.exponent.val ≤ exponent.val := by omega
      have fitsRight : right.exponent.val ≤ exponent.val := by omega
      change (do let leftShift ← exponent - left.exponent
                 let rightShift ← exponent - right.exponent
                 _) ⦃ _ ⦄
      apply spec_bind (U32.sub_spec (x := exponent) (y := left.exponent) fitsLeft)
      intro leftShift leftDiff
      apply spec_bind (U32.sub_spec (x := exponent) (y := right.exponent) fitsRight)
      intro rightShift rightDiff
      have exactLeft : leftShift.val = exponent.val - left.exponent.val := leftDiff.1
      have exactRight : rightShift.val = exponent.val - right.exponent.val := rightDiff.1
      rw [← exactExponent, ← exactLeft, ← exactRight]
      by_cases leftGap : 63 < leftShift.val
      · rw [ite_eq_left (show 63#u32 < leftShift from leftGap), ite_eq_left (Or.inl leftGap), spec_ok]
        rfl
      · rw [ite_eq_right (show ¬ 63#u32 < leftShift from leftGap)]
        by_cases rightGap : 63 < rightShift.val
        · rw [ite_eq_left (show 63#u32 < rightShift from rightGap), ite_eq_left (Or.inr rightGap), spec_ok]
          rfl
        · rw [ite_eq_right (show ¬ 63#u32 < rightShift from rightGap), ite_eq_right (not_or.mpr ⟨leftGap, rightGap⟩)]
          change _ ⦃ result => toKernelPhaseResult result = _ ⦄
          have computed : (do
              let numerator ← (do
                let a ← (UScalar.cast .U128 left.numerator) <<< leftShift
                let b ← (UScalar.cast .U128 right.numerator) <<< rightShift
                a + b)
              (do
                let largest ← lift (IScalar.hcast .U128 core.num.I128.MAX)
                if numerator > largest then
                  if exponent > 128#u32 then .ok (.Err .Capacity)
                  else Phase.reduce_signed (UScalar.hcast .I128 numerator) exponent
                else Phase.reduce_signed (UScalar.hcast .I128 numerator) exponent)) ⦃ result =>
                  toKernelPhaseResult result =
                    let sum := (left.numerator.val <<< leftShift.val) + (right.numerator.val <<< rightShift.val)
                    if sum < 2 ^ 127 then RInfScalar.phaseReductionReference (Int.ofNat sum) exponent.val
                    else if exponent.val ≤ 128 then
                      RInfScalar.phaseReductionReference (Int.ofNat sum - 2 ^ 128) exponent.val
                    else .error .capacity ⦄ := by
            apply spec_bind (exact_phase_sum left.numerator right.numerator leftShift rightShift
              (Nat.le_of_not_gt leftGap) (Nat.le_of_not_gt rightGap))
            intro sum exactSum
            have reduced := reduce_aligned_product sum exponent
            rw [exactSum] at reduced
            exact reduced
          simpa only [Std.bind_assoc, lift, Std.bind_ok] using computed

/-- A phase gap of at least 64 bits cannot wrap back into a bounded phase key. -/
theorem large_phase_gap_requires_wide_key (coarse fine coarseExponent fineExponent : Nat)
    (positive : 0 < coarseExponent) (coarseNonzero : 0 < coarse)
    (coarseKey : coarse < 2 ^ (coarseExponent - 1)) (fineKey : fine < 2 ^ 64)
    (fineOdd : fine % 2 = 1) (gap : coarseExponent + 64 ≤ fineExponent) :
    let sum := coarse * 2 ^ (fineExponent - coarseExponent) + fine
    2 ^ 64 ≤ sum ∧ sum < 2 ^ (fineExponent - 1) ∧ sum % 2 = 1 := by
  let width := fineExponent - coarseExponent
  let step := (2 : Nat) ^ width
  have largeStep : 2 ^ 64 ≤ step := Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp [width]; omega)
  change 2 ^ 64 ≤ coarse * step + fine ∧ coarse * step + fine < 2 ^ (fineExponent - 1) ∧
    (coarse * step + fine) % 2 = 1
  refine ⟨?_, ?_, ?_⟩
  · calc
      2 ^ 64 ≤ step := largeStep
      _ ≤ coarse * step := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right step coarseNonzero
      _ ≤ coarse * step + fine := Nat.le_add_right _ _
  · calc
      coarse * step + fine < coarse * step + step := Nat.add_lt_add_left (fineKey.trans_le largeStep) _
      _ = (coarse + 1) * step := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (2 ^ (coarseExponent - 1)) * step := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (fineExponent - 1) := by
        unfold step width
        rw [← Nat.pow_add]
        congr 1
        omega
  · have even : step % 2 = 0 := by
      have shifted : width = (width - 1) + 1 := by dsimp [width]; omega
      unfold step
      rw [shifted, Nat.pow_succ]
      simp
    rw [Nat.add_mod, Nat.mul_mod, even, fineOdd]
    simp

#print axioms extracted_phase_product_agrees
#print axioms large_phase_gap_requires_wide_key

end RInfScalarResearch
