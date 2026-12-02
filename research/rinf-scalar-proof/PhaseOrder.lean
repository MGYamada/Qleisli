import ExtractedScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

private theorem numerator_log_lt (numerator : U64) (nonzero : numerator.val ≠ 0) :
    numerator.val.log2 < 64 :=
  (Nat.log2_lt nonzero).2 (by scalar_tac)

private theorem leading_zeros_value (numerator : U64) (nonzero : numerator.val ≠ 0) :
    (core.num.U64.leading_zeros numerator).val = 64 - numerator.val.log2 - 1 := by
  have notZero : numerator.bv ≠ 0 := by
    intro equal
    apply nonzero
    change numerator.bv.toNat = 0
    simpa using congrArg BitVec.toNat equal
  have fits : 64 - numerator.val.log2 - 1 < 2 ^ 32 := by omega
  unfold core.num.U64.leading_zeros BitVec.leadingZeros
  simp only [notZero, ite_false]
  change (64 - Nat.log 2 numerator.val - 1) % (2 ^ 32) = _
  rw [← Nat.log2_eq_log_two, Nat.mod_eq_of_lt fits]

private theorem bit_width (numerator : U64) (nonzero : numerator.val ≠ 0) :
    (core.num.U64.BITS - core.num.U64.leading_zeros numerator : Result U32)
      ⦃ size => size.val = numerator.val.log2 + 1 ⦄ := by
  have supported := leading_zeros_value numerator nonzero
  have bits : core.num.U64.BITS.val = 64 := by scalar_tac
  have log_lt := numerator_log_lt numerator nonzero
  apply spec_mono (U32.sub_spec (by omega))
  intro size exactDiff
  omega

private theorem cast_u32_i64 (value : U32) :
    (UScalar.hcast .I64 value).val = (value.val : Int) := by
  rw [UScalar.hcast_val_eq]
  apply Int.bmod_eq_of_le
  all_goals scalar_tac

private theorem leading_position_value (phase : Phase) (nonzero : phase.numerator.val ≠ 0) :
    Phase.leading_position phase ⦃ value =>
      value.val = (phase.numerator.val.log2 : Int) + 1 - phase.exponent.val ⦄ := by
  unfold Phase.leading_position
  simp only [lift, Std.bind_ok]
  apply spec_bind (bit_width phase.numerator nonzero)
  intro size facts
  have bounded := numerator_log_lt phase.numerator nonzero
  apply spec_mono (I64.sub_spec
    (by simp only [cast_u32_i64]; scalar_tac)
    (by simp only [cast_u32_i64]; scalar_tac))
  intro position exactDiff
  rw [exactDiff, cast_u32_i64, cast_u32_i64]
  omega

private def leading (phase : Phase) : Int :=
  (phase.numerator.val.log2 : Int) + 1 - phase.exponent.val

private def exact_order (left right : Phase) : Ordering :=
  compare (left.numerator.val * 2 ^ right.exponent.val)
    (right.numerator.val * 2 ^ left.exponent.val)

private theorem aligned_order (left right : Phase) :
    let exponent := max left.exponent.val right.exponent.val
    compare (left.numerator.val * 2 ^ (exponent - left.exponent.val))
      (right.numerator.val * 2 ^ (exponent - right.exponent.val)) = exact_order left right := by
  let e := max left.exponent.val right.exponent.val
  let factor := min left.exponent.val right.exponent.val
  have leftSplit : e - left.exponent.val + factor = right.exponent.val := by dsimp [e, factor]; omega
  have rightSplit : e - right.exponent.val + factor = left.exponent.val := by dsimp [e, factor]; omega
  change compare (left.numerator.val * 2 ^ (e - left.exponent.val))
    (right.numerator.val * 2 ^ (e - right.exponent.val)) = _
  have scaleLeft : left.numerator.val * 2 ^ right.exponent.val =
      left.numerator.val * 2 ^ (e - left.exponent.val) * 2 ^ factor := by
    rw [Nat.mul_assoc, ← Nat.pow_add, leftSplit]
  have scaleRight : right.numerator.val * 2 ^ left.exponent.val =
      right.numerator.val * 2 ^ (e - right.exponent.val) * 2 ^ factor := by
    rw [Nat.mul_assoc, ← Nat.pow_add, rightSplit]
  simp only [exact_order, scaleLeft, scaleRight, Nat.compare_eq_ite_lt,
    Nat.mul_lt_mul_right (Nat.two_pow_pos factor)]

private theorem exact_order_of_leading_lt (left right : Phase) (nonzero : right.numerator.val ≠ 0)
    (leads : leading left < leading right) : exact_order left right = .lt := by
  apply Nat.compare_eq_lt.2
  have upper : left.numerator.val * 2 ^ right.exponent.val <
      2 ^ (left.numerator.val.log2 + 1 + right.exponent.val) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
  have lower : 2 ^ (right.numerator.val.log2 + left.exponent.val) ≤
      right.numerator.val * 2 ^ left.exponent.val := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le nonzero)
  have before : left.numerator.val.log2 + 1 + right.exponent.val ≤
      right.numerator.val.log2 + left.exponent.val := by
    unfold leading at leads
    omega
  exact Nat.lt_of_lt_of_le upper
    (Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two before) lower)

private theorem exact_order_swap (left right : Phase) :
    exact_order right left = (exact_order left right).swap := by
  exact (Nat.compare_swap _ _).symm

private theorem exact_alignment (phase other : Phase) (nonzero : phase.numerator.val ≠ 0)
    (otherNonzero : other.numerator.val ≠ 0) (sameLeading : leading phase = leading other)
    (exponent : U32)
    (maxExponent : exponent.val = max phase.exponent.val other.exponent.val) :
    (do
      let shift ← exponent - phase.exponent
      phase.numerator <<< shift) ⦃ shifted =>
        shifted.val = phase.numerator.val * 2 ^ (exponent.val - phase.exponent.val) ⦄ := by
  have log := numerator_log_lt phase.numerator nonzero
  have otherLog := numerator_log_lt other.numerator otherNonzero
  unfold leading at sameLeading
  have available : phase.exponent.val ≤ exponent.val := by omega
  apply spec_bind (U32.sub_spec available)
  intro shift increased
  -- Equal leading positions bound the aligned bit width by the larger input bit width.
  have within : phase.numerator.val.log2 + 1 + shift.val ≤ 64 := by omega
  apply spec_mono (U64.ShiftLeft_spec phase.numerator shift (by omega))
  intro shifted modResult
  have fits : phase.numerator.val * 2 ^ shift.val < U64.size := by
    have size : U64.size = 2 ^ 64 := by scalar_tac
    rw [size]
    have upper : phase.numerator.val * 2 ^ shift.val <
        2 ^ (phase.numerator.val.log2 + 1 + shift.val) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
    exact Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_right Nat.zero_lt_two within)
  rw [modResult.1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits, increased.1]

private theorem unshifted_zero_order (left right leftScale rightScale : Nat)
    (zero : left = 0 ∨ right = 0) :
    compare left right = compare (left * 2 ^ leftScale) (right * 2 ^ rightScale) := by
  by_cases leftZero : left = 0
  · by_cases rightZero : right = 0
    · simp [leftZero, rightZero]
    · have positive := Nat.pos_of_ne_zero rightZero
      have scaled := Nat.mul_pos positive (Nat.two_pow_pos rightScale)
      simp [leftZero, Nat.compare_eq_lt.2 positive, Nat.compare_eq_lt.2 scaled]
  · have rightZero := zero.resolve_left leftZero
    have positive := Nat.pos_of_ne_zero leftZero
    have scaled := Nat.mul_pos positive (Nat.two_pow_pos leftScale)
    simp [rightZero, Nat.compare_eq_gt.2 positive, Nat.compare_eq_gt.2 scaled]

/-- The extracted Rust comparator returns the exact ordering for every pair of machine phases. -/
theorem extracted_phase_compare (left right : Phase) :
    Phase.Insts.CoreCmpOrd.cmp left right =
      .ok (compare (left.numerator.val * 2 ^ right.exponent.val)
        (right.numerator.val * 2 ^ left.exponent.val)) := by
  change Phase.Insts.CoreCmpOrd.cmp left right = .ok (exact_order left right)
  suffices Phase.Insts.CoreCmpOrd.cmp left right ⦃ answer => answer = exact_order left right ⦄ by
    revert this
    cases Phase.Insts.CoreCmpOrd.cmp left right <;> simp
  unfold Phase.Insts.CoreCmpOrd.cmp
  by_cases leftZero : left.numerator.val = 0
  · have machineZero : left.numerator = 0#u64 := by scalar_tac
    simp only [machineZero, ite_true, spec_ok, core.cmp.impls.OrdU64.cmp]
    change compare (0#u64).val right.numerator.val = _
    rw [← machineZero]
    exact unshifted_zero_order _ _ _ _ (Or.inl leftZero)
  have leftMachine : left.numerator ≠ 0#u64 := by scalar_tac
  rw [ite_eq_right leftMachine]
  by_cases rightZero : right.numerator.val = 0
  · have machineZero : right.numerator = 0#u64 := by scalar_tac
    simp only [machineZero, ite_true, spec_ok, core.cmp.impls.OrdU64.cmp]
    change compare left.numerator.val (0#u64).val = _
    rw [← machineZero]
    exact unshifted_zero_order _ _ _ _ (Or.inr rightZero)
  have rightMachine : right.numerator ≠ 0#u64 := by scalar_tac
  rw [ite_eq_right rightMachine]
  apply spec_bind (leading_position_value left leftZero)
  intro a aPos
  apply spec_bind (leading_position_value right rightZero)
  intro b bPos
  change a.val = leading left at aPos
  change b.val = leading right at bPos
  simp only [core.cmp.impls.OrdI64.cmp, lift, Std.bind_ok, aPos, bPos]
  cases order : compare (leading left) (leading right) with
  | lt =>
    exact (spec_ok _).2 (exact_order_of_leading_lt _ _ rightZero (Int.compare_eq_lt.1 order)).symm
  | gt =>
    have gt := exact_order_of_leading_lt right left leftZero (Int.compare_eq_gt.1 order)
    rw [exact_order_swap] at gt
    cases h : exact_order left right <;> simp_all
  | eq =>
    have same : leading left = leading right := Int.compare_eq_eq.1 order
    let e := core.cmp.impls.OrdU32.max left.exponent right.exponent
    have maxExponent : e.val = max left.exponent.val right.exponent.val :=
      core.cmp.impls.OrdU32.max_val _ _
    change (Std.bind (e - left.exponent) fun shift =>
      Std.bind (left.numerator <<< shift) fun a =>
      Std.bind (e - right.exponent) fun shift =>
      Std.bind (right.numerator <<< shift) fun b =>
      .ok (core.cmp.impls.OrdU64.cmp a b)) ⦃ _ ⦄
    rw [← Std.bind_assoc]
    apply spec_bind (exact_alignment left right leftZero rightZero same e maxExponent)
    intro shiftedLeft alignedLeft
    rw [← Std.bind_assoc]
    apply spec_bind (exact_alignment right left rightZero leftZero same.symm e
      (maxExponent.trans (Nat.max_comm _ _)))
    intro shiftedRight alignedRight
    simp only [spec_ok, core.cmp.impls.OrdU64.cmp, alignedLeft, alignedRight, maxExponent]
    exact aligned_order left right

/-- The extracted Rust validator checks precisely the canonical half-turn domain. -/
theorem extracted_phase_valid (phase : Phase) :
    Phase.valid phase ⦃ accepted => accepted = true ↔
      if phase.numerator.val = 0 then phase.exponent.val = 0
      else phase.numerator.val % 2 = 1 ∧
        phase.numerator.val < 2 ^ (phase.exponent.val - 1) ⦄ := by
  unfold Phase.valid
  by_cases zero : phase.numerator.val = 0
  · have machineZero : phase.numerator = 0#u64 := by scalar_tac
    simp [machineZero, UScalar.eq_equiv]
  have machineNonzero : phase.numerator ≠ 0#u64 := by scalar_tac
  rw [ite_eq_right machineNonzero]
  simp only [lift, Std.bind_ok]
  apply spec_bind (bit_width phase.numerator zero)
  intro size sizeVal
  apply spec_bind (U64.rem_spec phase.numerator (y := 2#u64) (by decide))
  intro remainder rest
  have restVal : remainder.val = phase.numerator.val % 2 := rest
  have bound : size < phase.exponent ↔ phase.numerator.val < 2 ^ (phase.exponent.val - 1) := by
    rw [UScalar.lt_equiv, sizeVal, ← Nat.log2_lt zero]
    omega
  by_cases odd : phase.numerator.val % 2 = 1
  · have one : remainder = 1#u64 := by scalar_tac
    simp [one, zero, odd, bound]
  · have notOne : remainder ≠ 1#u64 := by scalar_tac
    simp [notOne, zero, odd]

#print axioms leading_position_value
#print axioms extracted_phase_compare
#print axioms extracted_phase_valid
