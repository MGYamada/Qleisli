import Denominator

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

private theorem scaled_i64_bounds (value : I64) (shift : Nat) (supported : shift ≤ 63) :
    -((2 : Int) ^ 126) ≤ value.val * (2 : Int) ^ shift ∧
      value.val * (2 : Int) ^ shift < (2 : Int) ^ 126 := by
  have lower : -((2 : Int) ^ 63) ≤ value.val := value.hmin
  have upper : value.val < (2 : Int) ^ 63 := value.hmax
  have power : (2 : Nat) ^ shift ≤ 2 ^ 63 := Nat.pow_le_pow_right Nat.zero_lt_two supported
  have capped : (2 : Int) ^ shift ≤ (2 : Int) ^ 63 := by exact_mod_cast power
  have positive : 0 < (2 : Int) ^ shift := Int.pow_pos (by decide)
  have limit : (2 : Int) ^ 63 * (2 : Int) ^ 63 = (2 : Int) ^ 126 := by decide
  constructor
  · calc
      -((2 : Int) ^ 126) = -((2 : Int) ^ 63) * (2 : Int) ^ 63 := by rw [Int.neg_mul, limit]
      _ ≤ -((2 : Int) ^ 63) * (2 : Int) ^ shift :=
        Int.mul_le_mul_of_nonpos_left (by decide) capped
      _ ≤ value.val * (2 : Int) ^ shift := Int.mul_le_mul_of_nonneg_right lower positive.le
  · calc
      value.val * (2 : Int) ^ shift < (2 : Int) ^ 63 * (2 : Int) ^ shift :=
        Int.mul_lt_mul_of_pos_right upper positive
      _ ≤ (2 : Int) ^ 63 * (2 : Int) ^ 63 := Int.mul_le_mul_of_nonneg_left capped (by decide)
      _ = (2 : Int) ^ 126 := limit

private theorem exact_signed_shift (value : I64) (shift : U32) (supported : shift.val ≤ 63) :
    (core.convert.num.FromI128I64.from value <<< shift) ⦃ shifted =>
      shifted.val = value.val * (2 : Int) ^ shift.val ⦄ := by
  have bounds := scaled_i64_bounds value shift.val supported
  apply spec_mono (I128.ShiftLeft_spec (core.convert.num.FromI128I64.from value) shift (by omega))
  intro shifted equation
  rw [equation.1, Int.shiftLeft_eq, core.convert.num.FromI128I64.from_val_eq]
  have size : I128.size = 2 ^ 128 := by scalar_tac
  rw [size]
  apply Int.bmod_eq_of_le
  · have lower := bounds.1
    omega
  · have upper := bounds.2
    omega

private theorem extracted_signed_alignment_sum (left right : I64) (leftShift rightShift : U32)
    (leftFits : leftShift.val ≤ 63) (rightFits : rightShift.val ≤ 63) :
    (do
      let a ← core.convert.num.FromI128I64.from left <<< leftShift
      let b ← core.convert.num.FromI128I64.from right <<< rightShift
      a + b) ⦃ sum =>
        sum.val = left.val * (2 : Int) ^ leftShift.val + right.val * (2 : Int) ^ rightShift.val ⦄ := by
  apply spec_bind (exact_signed_shift left leftShift leftFits)
  intro a aVal
  apply spec_bind (exact_signed_shift right rightShift rightFits)
  intro b bVal
  have ⟨aLower, aUpper⟩ := scaled_i64_bounds left leftShift.val leftFits
  have ⟨bLower, bUpper⟩ := scaled_i64_bounds right rightShift.val rightFits
  have lower : I128.min ≤ a.val + b.val := by rw [I128.min_eq, aVal, bVal]; omega
  have upper : a.val + b.val ≤ I128.max := by rw [I128.max_eq, aVal, bVal]; omega
  apply spec_mono (I128.add_spec lower upper)
  intro sum exactSum
  rw [exactSum, aVal, bVal]

abbrev CoefficientAnswer := core.result.Result (Option Coefficient) ScalarError

private def finishCoefficient (numerator : I128) (exponent : U32) : Result CoefficientAnswer := do
  let lower ← lift (IScalar.cast .I128 core.num.I64.MIN)
  if numerator < lower then
    .ok (.Err .Capacity)
  else
    let upper ← lift (IScalar.cast .I128 core.num.I64.MAX)
    if numerator > upper then
      .ok (.Err .Capacity)
    else
      let narrowed ← lift (IScalar.cast .I64 numerator)
      .ok (.Ok (some ⟨narrowed, exponent⟩))

abbrev FitsCoefficient (numerator : Int) : Prop :=
  -((2 : Int) ^ 63) ≤ numerator ∧ numerator < (2 : Int) ^ 63

private theorem narrow_coefficient (value : I128) (fits : FitsCoefficient value.val) :
    (IScalar.cast .I64 value).val = value.val := by
  rw [IScalar.cast_val_eq]
  change Int.bmod value.val (2 ^ 64) = _
  obtain ⟨lower, upper⟩ := fits
  apply Int.bmod_eq_of_le <;> omega

private theorem extracted_finish_coefficient (numerator : I128) (exponent : U32) :
    finishCoefficient numerator exponent ⦃ result =>
      if FitsCoefficient numerator.val then
        ∃ coefficient, result = .Ok (some coefficient) ∧
          coefficient.numerator.val = numerator.val ∧ coefficient.exponent = exponent
      else result = .Err .Capacity ⦄ := by
  have lower : (IScalar.cast .I128 core.num.I64.MIN).val = -((2 : Int) ^ 63) := by cbv
  have upper : (IScalar.cast .I128 core.num.I64.MAX).val = (2 : Int) ^ 63 - 1 := by cbv
  unfold finishCoefficient
  simp only [lift, Std.bind_ok, IScalar.lt_equiv, lower, upper]
  by_cases tooLow : numerator.val < -((2 : Int) ^ 63)
  · have doesNotFit : ¬ FitsCoefficient numerator.val := fun fits => (Int.not_lt_of_ge fits.1) tooLow
    rw [ite_eq_left tooLow, spec_ok, ite_eq_right doesNotFit]
  · by_cases tooHigh : (2 : Int) ^ 63 - 1 < numerator.val
    · have doesNotFit : ¬ FitsCoefficient numerator.val := fun fits => by
        have within := fits.2
        omega
      rw [ite_eq_right tooLow, ite_eq_left tooHigh, spec_ok, ite_eq_right doesNotFit]
    · have fits : FitsCoefficient numerator.val := ⟨by omega, by omega⟩
      rw [ite_eq_right tooLow, ite_eq_right tooHigh, spec_ok, ite_eq_left fits]
      exact ⟨_, rfl, narrow_coefficient numerator fits, rfl⟩

def CanonicalSum (sum : Int) (exponent : Nat) (numerator : Int) (denominator : Nat) : Prop :=
  (∃ removed : Nat, denominator + removed = exponent ∧ numerator * (2 : Int) ^ removed = sum) ∧
    (denominator = 0 ∨ ¬ (2 : Int) ∣ numerator)

def AdditionMatches (sum : Int) (exponent : Nat) (result : CoefficientAnswer) : Prop :=
  if sum = 0 then result = .Ok none
  else
    ∃ numerator denominator, CanonicalSum sum exponent numerator denominator ∧
      if FitsCoefficient numerator then
        ∃ coefficient, result = .Ok (some coefficient) ∧
          coefficient.numerator.val = numerator ∧ coefficient.exponent.val = denominator
      else result = .Err .Capacity

private def finishAlignedSum (sum : I128) (exponent : U32) : Result CoefficientAnswer := do
  if sum = 0#i128 then
    .ok (.Ok none)
  else
    let (numerator, denominator) ← normalizeDenominator (sum, exponent)
    finishCoefficient numerator denominator

private theorem finish_aligned_sum (sum : I128) (exponent : U32) :
    finishAlignedSum sum exponent ⦃ AdditionMatches sum.val exponent.val ⦄ := by
  unfold finishAlignedSum
  by_cases zero : sum.val = 0
  · have machineZero : sum = 0#i128 := by scalar_tac
    rw [ite_eq_left machineZero, spec_ok]
    simp only [AdditionMatches, zero, ite_true]
  · have machineNonzero : sum ≠ 0#i128 := by scalar_tac
    rw [ite_eq_right machineNonzero]
    apply spec_bind (extracted_normalize_denominator (sum, exponent) zero)
    intro reduced ⟨⟨removed, exactValue⟩, canonical⟩
    rcases reduced with ⟨numerator, denominator⟩
    apply spec_mono (extracted_finish_coefficient numerator denominator)
    intro result finish
    unfold AdditionMatches
    rw [ite_eq_right zero]
    refine ⟨numerator.val, denominator.val, ⟨⟨removed, exactValue⟩, canonical⟩, ?_⟩
    by_cases fits : FitsCoefficient numerator.val
    · rw [ite_eq_left fits] at finish ⊢
      obtain ⟨coefficient, answer, signed, exponent⟩ := finish
      exact ⟨coefficient, answer, signed, congrArg UScalar.val exponent⟩
    · rw [ite_eq_right fits] at finish ⊢
      exact finish

def CoefficientAddition (left right : Coefficient) (result : CoefficientAnswer) : Prop :=
  let exponent := max left.exponent.val right.exponent.val
  let leftShift := exponent - left.exponent.val
  let rightShift := exponent - right.exponent.val
  if 63 < leftShift ∨ 63 < rightShift then result = .Err .Capacity
  else
    let sum := left.numerator.val * (2 : Int) ^ leftShift + right.numerator.val * (2 : Int) ^ rightShift
    AdditionMatches sum exponent result

/-- For every pair of machine coefficients, the extracted Rust adder returns
the exact canonical dyadic sum, a zero result, or the prescribed typed refusal. -/
theorem extracted_coefficient_addition (left right : Coefficient) :
    add_coefficients left right ⦃ CoefficientAddition left right ⦄ := by
  let exponent := core.cmp.impls.OrdU32.max left.exponent right.exponent
  have exactExponent : exponent.val = max left.exponent.val right.exponent.val :=
    core.cmp.impls.OrdU32.max_val _ _
  have fitsLeft : left.exponent.val ≤ exponent.val := by omega
  have fitsRight : right.exponent.val ≤ exponent.val := by omega
  unfold add_coefficients
  simp only [lift, Std.bind_ok]
  change (do let leftShift ← exponent - left.exponent
             let rightShift ← exponent - right.exponent
             _) ⦃ _ ⦄
  apply spec_bind (U32.sub_spec (x := exponent) (y := left.exponent) fitsLeft)
  intro leftShift leftDiff
  apply spec_bind (U32.sub_spec (x := exponent) (y := right.exponent) fitsRight)
  intro rightShift rightDiff
  have leftVal : leftShift.val = exponent.val - left.exponent.val := leftDiff.1
  have rightVal : rightShift.val = exponent.val - right.exponent.val := rightDiff.1
  have gap (result : CoefficientAnswer) :
      CoefficientAddition left right result =
        (if 63 < leftShift.val ∨ 63 < rightShift.val then result = .Err .Capacity
          else AdditionMatches
            (left.numerator.val * (2 : Int) ^ leftShift.val + right.numerator.val * (2 : Int) ^ rightShift.val)
            exponent.val result) := by
    simp only [CoefficientAddition, leftVal, rightVal, exactExponent]
  by_cases leftGap : 63 < leftShift.val
  · rw [ite_eq_left (show 63#u32 < leftShift from leftGap), spec_ok, gap, ite_eq_left (Or.inl leftGap)]
  · rw [ite_eq_right (show ¬ 63#u32 < leftShift from leftGap)]
    by_cases rightGap : 63 < rightShift.val
    · rw [ite_eq_left (show 63#u32 < rightShift from rightGap), spec_ok, gap,
        ite_eq_left (Or.inr rightGap)]
    · rw [ite_eq_right (show ¬ 63#u32 < rightShift from rightGap)]
      have noGap : ¬ (63 < leftShift.val ∨ 63 < rightShift.val) := fun h => h.elim leftGap rightGap
      have computed : (do
          let sum ← (do
            let a ← core.convert.num.FromI128I64.from left.numerator <<< leftShift
            let b ← core.convert.num.FromI128I64.from right.numerator <<< rightShift
            a + b)
          finishAlignedSum sum exponent) ⦃ CoefficientAddition left right ⦄ := by
        apply spec_bind (extracted_signed_alignment_sum left.numerator right.numerator
          leftShift rightShift (Nat.le_of_not_gt leftGap) (Nat.le_of_not_gt rightGap))
        intro sum exactSum
        apply spec_mono (finish_aligned_sum sum exponent)
        intro result answer
        rw [gap, ite_eq_right noGap, ← exactSum]
        exact answer
      simpa only [Std.bind_assoc, finish_coefficient, finishAlignedSum, normalizeDenominator,
        finishCoefficient, lift, Std.bind_ok]
        using computed

#print axioms extracted_signed_alignment_sum
#print axioms extracted_finish_coefficient
#print axioms extracted_coefficient_addition

end RInfScalarResearch
