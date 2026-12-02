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

private def ExactWideOperation (machine : I128 → I128 → Result I128) (integer : Int → Int → Int) : Prop :=
  ∀ a b : I128,
    -((2 : Int) ^ 126) ≤ a.val → a.val < (2 : Int) ^ 126 →
    -((2 : Int) ^ 126) ≤ b.val → b.val < (2 : Int) ^ 126 →
    machine a b ⦃ result => result.val = integer a.val b.val ⦄

private theorem wide_add : ExactWideOperation (· + ·) (· + ·) := by
  intro a b aLower aUpper bLower bUpper
  exact I128.add_spec (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega)

private theorem wide_subtract : ExactWideOperation (· - ·) (· - ·) := by
  intro a b aLower aUpper bLower bUpper
  exact I128.sub_spec (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega)

private theorem extracted_signed_alignment {machine : I128 → I128 → Result I128}
    {integer : Int → Int → Int} (exactOp : ExactWideOperation machine integer)
    (left right : I64) (leftShift rightShift : U32)
    (leftFits : leftShift.val ≤ 63) (rightFits : rightShift.val ≤ 63) :
    (do
      let a ← core.convert.num.FromI128I64.from left <<< leftShift
      let b ← core.convert.num.FromI128I64.from right <<< rightShift
      machine a b) ⦃ result =>
        result.val = integer (left.val * (2 : Int) ^ leftShift.val)
          (right.val * (2 : Int) ^ rightShift.val) ⦄ := by
  apply spec_bind (exact_signed_shift left leftShift leftFits)
  intro a aVal
  apply spec_bind (exact_signed_shift right rightShift rightFits)
  intro b bVal
  have ⟨aLower, aUpper⟩ := scaled_i64_bounds left leftShift.val leftFits
  have ⟨bLower, bUpper⟩ := scaled_i64_bounds right rightShift.val rightFits
  apply spec_mono (exactOp a b (aVal.symm ▸ aLower) (aVal.symm ▸ aUpper)
    (bVal.symm ▸ bLower) (bVal.symm ▸ bUpper))
  intro result exactResult
  rw [exactResult, aVal, bVal]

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

def CanonicalDyadicResult (sum : Int) (exponent : Nat) (numerator : Int) (denominator : Nat) : Prop :=
  (∃ removed : Nat, denominator + removed = exponent ∧ numerator * (2 : Int) ^ removed = sum) ∧
    (denominator = 0 ∨ ¬ (2 : Int) ∣ numerator)

def CoefficientReductionMatches (sum : Int) (exponent : Nat) (result : CoefficientAnswer) : Prop :=
  if sum = 0 then result = .Ok none
  else
    ∃ numerator denominator, CanonicalDyadicResult sum exponent numerator denominator ∧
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
    finishAlignedSum sum exponent ⦃ CoefficientReductionMatches sum.val exponent.val ⦄ := by
  unfold finishAlignedSum
  by_cases zero : sum.val = 0
  · have machineZero : sum = 0#i128 := by scalar_tac
    rw [ite_eq_left machineZero, spec_ok]
    simp only [CoefficientReductionMatches, zero, ite_true]
  · have machineNonzero : sum ≠ 0#i128 := by scalar_tac
    rw [ite_eq_right machineNonzero]
    apply spec_bind (extracted_normalize_denominator (sum, exponent) zero)
    intro reduced ⟨⟨removed, exactValue⟩, canonical⟩
    rcases reduced with ⟨numerator, denominator⟩
    apply spec_mono (extracted_finish_coefficient numerator denominator)
    intro result finish
    unfold CoefficientReductionMatches
    rw [ite_eq_right zero]
    refine ⟨numerator.val, denominator.val, ⟨⟨removed, exactValue⟩, canonical⟩, ?_⟩
    by_cases fits : FitsCoefficient numerator.val
    · rw [ite_eq_left fits] at finish ⊢
      obtain ⟨coefficient, answer, signed, exponent⟩ := finish
      exact ⟨coefficient, answer, signed, congrArg UScalar.val exponent⟩
    · rw [ite_eq_right fits] at finish ⊢
      exact finish

/-- The actual extracted narrowing path preserves a canonical wide coefficient or refuses it. -/
theorem extracted_normalize_coefficient (numerator : I128) (exponent : U32) :
    finish_coefficient numerator exponent ⦃ CoefficientReductionMatches numerator.val exponent.val ⦄ := by
  simpa only [Std.bind_assoc, finish_coefficient, finishAlignedSum, normalize_denominator, normalizeDenominator,
    finishCoefficient, lift, Std.bind_ok] using finish_aligned_sum numerator exponent

def CoefficientOperation (op : Int → Int → Int) (left right : Coefficient)
    (result : CoefficientAnswer) : Prop :=
  let exponent := max left.exponent.val right.exponent.val
  let leftShift := exponent - left.exponent.val
  let rightShift := exponent - right.exponent.val
  if 63 < leftShift ∨ 63 < rightShift then result = .Err .Capacity
  else
    let number := op (left.numerator.val * (2 : Int) ^ leftShift) (right.numerator.val * (2 : Int) ^ rightShift)
    CoefficientReductionMatches number exponent result

abbrev CoefficientAddition := CoefficientOperation (· + ·)

abbrev CoefficientSubtraction := CoefficientOperation (· - ·)

private def runCoefficientOperation (op : I128 → I128 → Result I128) (left right : Coefficient) :
    Result CoefficientAnswer := do
  let exponent := core.cmp.impls.OrdU32.max left.exponent right.exponent
  let leftShift ← exponent - left.exponent
  let rightShift ← exponent - right.exponent
  if leftShift > 63#u32 then .ok (.Err .Capacity)
  else if rightShift > 63#u32 then .ok (.Err .Capacity)
  else
    let a ← core.convert.num.FromI128I64.from left.numerator <<< leftShift
    let b ← core.convert.num.FromI128I64.from right.numerator <<< rightShift
    let numerator ← op a b
    finish_coefficient numerator exponent

private theorem coefficient_operation {machine : I128 → I128 → Result I128}
    {integer : Int → Int → Int} (exactOp : ExactWideOperation machine integer) (left right : Coefficient) :
    runCoefficientOperation machine left right ⦃ CoefficientOperation integer left right ⦄ := by
  let exponent := core.cmp.impls.OrdU32.max left.exponent right.exponent
  have exactExponent : exponent.val = max left.exponent.val right.exponent.val :=
    core.cmp.impls.OrdU32.max_val _ _
  have fitsLeft : left.exponent.val ≤ exponent.val := by omega
  have fitsRight : right.exponent.val ≤ exponent.val := by omega
  unfold runCoefficientOperation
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
      CoefficientOperation integer left right result =
        (if 63 < leftShift.val ∨ 63 < rightShift.val then result = .Err .Capacity
          else CoefficientReductionMatches
            (integer (left.numerator.val * (2 : Int) ^ leftShift.val)
              (right.numerator.val * (2 : Int) ^ rightShift.val))
            exponent.val result) := by
    simp only [CoefficientOperation, leftVal, rightVal, exactExponent]
  by_cases leftGap : 63 < leftShift.val
  · rw [ite_eq_left (show 63#u32 < leftShift from leftGap), spec_ok, gap, ite_eq_left (Or.inl leftGap)]
  · rw [ite_eq_right (show ¬ 63#u32 < leftShift from leftGap)]
    by_cases rightGap : 63 < rightShift.val
    · rw [ite_eq_left (show 63#u32 < rightShift from rightGap), spec_ok, gap,
        ite_eq_left (Or.inr rightGap)]
    · rw [ite_eq_right (show ¬ 63#u32 < rightShift from rightGap)]
      have noGap : ¬ (63 < leftShift.val ∨ 63 < rightShift.val) := fun h => h.elim leftGap rightGap
      have computed : (do
          let numerator ← (do
            let a ← core.convert.num.FromI128I64.from left.numerator <<< leftShift
            let b ← core.convert.num.FromI128I64.from right.numerator <<< rightShift
            machine a b)
          finish_coefficient numerator exponent) ⦃ CoefficientOperation integer left right ⦄ := by
        apply spec_bind (extracted_signed_alignment exactOp left.numerator right.numerator
          leftShift rightShift (Nat.le_of_not_gt leftGap) (Nat.le_of_not_gt rightGap))
        intro sum exactSum
        apply spec_mono (extracted_normalize_coefficient sum exponent)
        intro result answer
        rw [gap, ite_eq_right noGap, ← exactSum]
        exact answer
      simpa only [Std.bind_assoc, lift, Std.bind_ok] using computed

/-- Extracted addition returns the canonical result or the prescribed typed refusal. -/
theorem extracted_coefficient_addition (left right : Coefficient) :
    add_coefficients left right ⦃ CoefficientAddition left right ⦄ := by
  simpa only [add_coefficients, runCoefficientOperation, lift, Std.bind_ok] using
    coefficient_operation wide_add left right

/-- Extracted subtraction returns the canonical result or the prescribed typed refusal. -/
theorem extracted_coefficient_subtraction (left right : Coefficient) :
    subtract_coefficients left right ⦃ CoefficientSubtraction left right ⦄ := by
  simpa only [subtract_coefficients, runCoefficientOperation, lift, Std.bind_ok] using
    coefficient_operation wide_subtract left right

/-- Extracted negation preserves the phase and exponent or refuses the signed minimum. -/
theorem extracted_term_negation (term : Term) :
    term.checked_neg ⦃ result =>
      if term.coefficient.numerator.val = -((2 : Int) ^ 63) then result = .Err .Capacity
      else ∃ negated, result = .Ok negated ∧ negated.phase = term.phase ∧
        negated.coefficient.exponent = term.coefficient.exponent ∧
        negated.coefficient.numerator.val = -term.coefficient.numerator.val ⦄ := by
  have signedMin : (core.num.I64.MIN : I64).val = -((2 : Int) ^ 63) := by cbv
  unfold Term.checked_neg
  by_cases minimum : term.coefficient.numerator = core.num.I64.MIN
  · rw [ite_eq_left minimum, spec_ok, minimum, signedMin, ite_eq_left (Eq.refl (-((2 : Int) ^ 63)))]
  · have notMinimum : term.coefficient.numerator.val ≠ -((2 : Int) ^ 63) := by scalar_tac
    rw [ite_eq_right minimum]
    have fits : term.coefficient.numerator.val ≠ IScalar.min .I64 := by
      rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq]
      omega
    apply spec_bind (HNeg.hNeg.step term.coefficient.numerator fits)
    intro negated coordinate
    rw [spec_ok, ite_eq_right notMinimum]
    exact ⟨_, rfl, rfl, rfl, coordinate⟩

#print axioms extracted_signed_alignment
#print axioms extracted_finish_coefficient
#print axioms extracted_normalize_coefficient
#print axioms extracted_coefficient_addition
#print axioms extracted_coefficient_subtraction
#print axioms extracted_term_negation

end RInfScalarResearch
