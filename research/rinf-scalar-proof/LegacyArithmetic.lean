import ExtractedScalar
import QleisliKernel.RInfScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

/-- The exact numerator range of the legacy signed machine word. -/
abbrev FitsLegacyNumerator (value : Int) : Prop := I128.min ≤ value ∧ value ≤ I128.max

private theorem signed_shift_factor (shift : U32) (within : shift.val < 127) :
    (1#i128 <<< shift) ⦃ factor => factor.val = (2 : Int) ^ shift.val ⦄ := by
  have bounded : (2 : Nat) ^ shift.val ≤ 2 ^ 126 :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have upper : (2 : Int) ^ shift.val ≤ 2 ^ 126 := by exact_mod_cast bounded
  have positive : 0 < (2 : Int) ^ shift.val := Int.pow_pos (by decide)
  apply spec_mono (I128.ShiftLeft_spec (1#i128) shift (by omega))
  intro factor computed
  rw [computed.1, Int.shiftLeft_eq]
  have size : I128.size = 2 ^ 128 := by scalar_tac
  have one : (1#i128 : I128).val = 1 := by decide
  rw [one, one_mul, size]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Checked alignment returns the exact shifted numerator or the typed capacity error. -/
theorem extracted_legacy_alignment (numerator : I128) (shift : U32) :
    align_legacy_coefficient numerator shift ⦃ answer =>
      if shift.val < 127 ∧ FitsLegacyNumerator (numerator.val * (2 : Int) ^ shift.val) then
        ∃ result, answer = .Ok result ∧ result.val = numerator.val * (2 : Int) ^ shift.val
      else answer = .Err .Capacity ⦄ := by
  unfold align_legacy_coefficient
  by_cases within : shift.val < 127
  · have guard : ¬ 127#u32 ≤ shift := by
      change ¬ 127 ≤ shift.val
      omega
    rw [ite_eq_right guard]
    apply spec_bind (signed_shift_factor shift within)
    intro factor value
    have limits := I128.checked_mul_bv_spec numerator factor
    cases computed : I128.checked_mul numerator factor with
    | none =>
      rw [show core.num.checked_mul_IScalar numerator factor = _ from computed, value] at limits
      simp [lift, spec_ok, within, limits]
    | some result =>
      rw [show core.num.checked_mul_IScalar numerator factor = _ from computed, value] at limits
      have fits : FitsLegacyNumerator (numerator.val * (2 : Int) ^ shift.val) :=
        ⟨limits.1, limits.2.1⟩
      simpa [lift, spec_ok, within, fits] using limits.2.2.1
  · have guard : 127#u32 ≤ shift := by
      change 127 ≤ shift.val
      omega
    simp [guard, spec_ok, within]

/-- The wide sum and reverse difference use exact values and fail exactly at the signed limit. -/
theorem extracted_legacy_sum_and_difference (left right : I128) :
    legacy_sum_and_difference left right ⦃ answer =>
      if FitsLegacyNumerator (left.val + right.val) ∧ FitsLegacyNumerator (right.val - left.val) then
        ∃ sum difference, answer = .Ok (sum, difference) ∧
          sum.val = left.val + right.val ∧ difference.val = right.val - left.val
      else answer = .Err .Capacity ⦄ := by
  unfold legacy_sum_and_difference
  have added := I128.checked_add_bv_spec left right
  cases addition : I128.checked_add left right with
  | none =>
    rw [show core.num.checked_add_IScalar left right = _ from addition] at added
    have overflow : ¬ (FitsLegacyNumerator (left.val + right.val) ∧
        FitsLegacyNumerator (right.val - left.val)) := fun bounds => added bounds.1
    simp [lift, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok, overflow]
  | some sum =>
    rw [show core.num.checked_add_IScalar left right = _ from addition] at added
    have subtracted := I128.checked_sub_bv_spec right left
    cases subtraction : I128.checked_sub right left with
    | none =>
      rw [show core.num.checked_sub_IScalar right left = _ from subtraction] at subtracted
      have overflow : ¬ (FitsLegacyNumerator (left.val + right.val) ∧
          FitsLegacyNumerator (right.val - left.val)) := fun bounds => subtracted bounds.2
      simp [lift, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok, overflow]
    | some difference =>
      rw [show core.num.checked_sub_IScalar right left = _ from subtraction] at subtracted
      have fits : FitsLegacyNumerator (left.val + right.val) ∧
          FitsLegacyNumerator (right.val - left.val) :=
        ⟨⟨added.1, added.2.1⟩, subtracted.1, subtracted.2.1⟩
      simp [lift, core.result.Result.Insts.CoreOpsTry.branch,
        spec_ok, fits, added.2.2.1, subtracted.2.2.1]
      exact fits.2

private theorem odd_halves (value : I128) (odd : value.val % 2 = 1) :
    -((2 : Int) ^ 126) < value.val.tdiv 2 ∧ value.val.tdiv 2 < (2 : Int) ^ 126 ∧
      (value.val.tmod 2 = -1 ∨ value.val.tmod 2 = 1) := by
  have lower : -((2 : Int) ^ 127) ≤ value.val := value.hmin
  have upper : value.val < (2 : Int) ^ 127 := value.hmax
  have remLow := Int.lt_tmod_of_pos value.val (show (0 : Int) < 2 by decide)
  have remHigh := Int.tmod_lt_of_pos value.val (show (0 : Int) < 2 by decide)
  have rebuilt := Int.tmod_add_tdiv_mul value.val 2
  by_cases nonnegative : 0 ≤ value.val
  · have nonnegativeRem := Int.tmod_nonneg 2 nonnegative
    omega
  · have nonpositiveRem := Int.tmod_nonneg (a := -value.val) 2 (by omega)
    rw [Int.neg_tmod] at nonpositiveRem
    omega

private theorem divide_by_two (value : I128) :
    (value / 2#i128) ⦃ result => result.val = value.val.tdiv 2 ⦄ := by
  have two : (2#i128 : I128).val = 2 := by decide
  apply spec_mono (I128.div_spec (x := value) (y := 2#i128) (by decide) (by omega))
  intro quotient correct
  simpa only [two] using correct

private theorem remainder_by_two (value : I128) :
    (value % 2#i128) ⦃ result => result.val = value.val.tmod 2 ⦄ := by
  have two : (2#i128 : I128).val = 2 := by decide
  apply spec_mono (I128.rem_spec value (y := 2#i128) (by decide))
  intro remainder correct
  simpa only [two] using correct

private theorem exact_small_halving (value : I128) (even : value.val % 2 = 0)
    (lower : -2 ≤ value.val) (upper : value.val ≤ 2) :
    (value / 2#i128) ⦃ result => result.val * 2 = value.val ∧ -1 ≤ result.val ∧ result.val ≤ 1 ⦄ := by
  apply spec_mono (divide_by_two value)
  intro quotient exactQuotient
  have divisible : (2 : Int) ∣ value.val := Int.dvd_iff_emod_eq_zero.mpr even
  have restored := Int.tdiv_mul_cancel_of_dvd divisible
  rw [← exactQuotient] at restored
  exact ⟨restored, by omega, by omega⟩

/-- The equal-scale odd branch halves before adding or subtracting at the signed limit. -/
theorem extracted_legacy_half_sum_and_difference (left right : I128)
    (leftOdd : left.val % 2 = 1) (rightOdd : right.val % 2 = 1) :
    legacy_half_sum_and_difference left right ⦃ output =>
      output.1.val * 2 = left.val + right.val ∧ output.2.val * 2 = right.val - left.val ⦄ := by
  obtain ⟨leftLow, leftHigh, leftRem⟩ := odd_halves left leftOdd
  obtain ⟨rightLow, rightHigh, rightRem⟩ := odd_halves right rightOdd
  unfold legacy_half_sum_and_difference
  apply spec_bind (divide_by_two left)
  intro leftHalf leftHalfValue
  apply spec_bind (divide_by_two right)
  intro rightHalf rightHalfValue
  apply spec_bind (remainder_by_two left)
  intro leftR leftRValue
  apply spec_bind (remainder_by_two right)
  intro rightR rightRValue
  have leftExact := Int.tmod_add_tdiv_mul left.val 2
  have rightExact := Int.tmod_add_tdiv_mul right.val 2
  rw [← leftHalfValue, ← leftRValue] at leftExact
  rw [← rightHalfValue, ← rightRValue] at rightExact
  rw [← leftHalfValue] at leftLow leftHigh
  rw [← rightHalfValue] at rightLow rightHigh
  rw [← leftRValue] at leftRem
  rw [← rightRValue] at rightRem
  apply spec_bind (I128.add_spec (x := leftHalf) (y := rightHalf)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  intro sumHalves sumHalvesValue
  apply spec_bind (I128.add_spec (x := leftR) (y := rightR)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  intro sumRemainders sumRemaindersValue
  apply spec_bind (exact_small_halving sumRemainders (by omega) (by omega) (by omega))
  intro sumCorrection correction
  apply spec_bind (I128.add_spec (x := sumHalves) (y := sumCorrection)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  intro sum sumExact
  apply spec_bind (I128.sub_spec (x := rightHalf) (y := leftHalf)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  intro differenceHalves differenceHalvesValue
  apply spec_bind (I128.sub_spec (x := rightR) (y := leftR)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  intro differenceRemainders differenceRemaindersValue
  apply spec_bind (exact_small_halving differenceRemainders (by omega) (by omega) (by omega))
  intro differenceCorrection differenceCorrect
  apply spec_bind (I128.add_spec (x := differenceHalves) (y := differenceCorrection)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  intro difference differenceExact
  rw [spec_ok]
  change sum.val * 2 = left.val + right.val ∧ difference.val * 2 = right.val - left.val
  constructor <;> omega

/-- Both aligned numerators and both changed coordinates fit the Rust intermediate. -/
def LegacyAlignmentFits (left : Int) (leftExponent : Nat) (right : Int) (rightExponent : Nat) : Prop :=
  let exponent := max leftExponent rightExponent
  let leftShift := exponent - leftExponent
  let rightShift := exponent - rightExponent
  let scaledLeft := left * (2 : Int) ^ leftShift
  let scaledRight := right * (2 : Int) ^ rightShift
  (leftShift < 127 ∧ FitsLegacyNumerator scaledLeft) ∧
    (rightShift < 127 ∧ FitsLegacyNumerator scaledRight) ∧
    (FitsLegacyNumerator (scaledLeft + scaledRight) ∧ FitsLegacyNumerator (scaledRight - scaledLeft))

/-- The two changed coordinates before sparse narrowing, expressed at the common input scale. -/
def LegacyBasisValue (left : Int) (leftExponent : Nat) (right : Int) (rightExponent : Nat)
    (answer : core.result.Result (I128 × I128 × U32) ScalarError) : Prop :=
  let exponent := max leftExponent rightExponent
  let scaledLeft := left * (2 : Int) ^ (exponent - leftExponent)
  let scaledRight := right * (2 : Int) ^ (exponent - rightExponent)
  match answer with
  | .Ok (sum, difference, outputExponent) =>
    outputExponent.val ≤ exponent ∧
      sum.val * (2 : Int) ^ (exponent - outputExponent.val) = scaledLeft + scaledRight ∧
      difference.val * (2 : Int) ^ (exponent - outputExponent.val) = scaledRight - scaledLeft
  | .Err error => error = .Capacity ∧
    ¬ (leftExponent = rightExponent ∧ leftExponent ≠ 0) ∧
    ¬ LegacyAlignmentFits left leftExponent right rightExponent

/-- The actual Rust change of basis returns the exact wide dyadics or a typed capacity error. -/
theorem extracted_legacy_basis_coefficients (left : I128) (leftExponent : U32)
    (right : I128) (rightExponent : U32)
    (leftCanonical : leftExponent.val = 0 ∨ left.val % 2 = 1)
    (rightCanonical : rightExponent.val = 0 ∨ right.val % 2 = 1) :
    legacy_basis_coefficients left leftExponent right rightExponent ⦃
      LegacyBasisValue left.val leftExponent.val right.val rightExponent.val ⦄ := by
  let exponent := core.cmp.impls.OrdU32.max leftExponent rightExponent
  have exponentValue : exponent.val = max leftExponent.val rightExponent.val :=
    core.cmp.impls.OrdU32.max_val _ _
  have leftWithin : leftExponent.val ≤ exponent.val := exponentValue.symm ▸ le_max_left _ _
  have rightWithin : rightExponent.val ≤ exponent.val := exponentValue.symm ▸ le_max_right _ _
  unfold legacy_basis_coefficients
  simp only [lift, Std.bind_ok]
  split
  case' isTrue equal =>
    split
    case isTrue positive =>
      change (exponent != 0#u32) = true at positive
      have nonzero : exponent.val ≠ 0 := by
        intro zero
        have zeroWord : exponent = 0#u32 := by scalar_tac
        simp [zeroWord] at positive
      have same : leftExponent.val = rightExponent.val := congrArg UScalar.val equal
      have maxLeft : exponent.val = leftExponent.val := by rw [exponentValue, ← same, max_self]
      have maxRight : exponent.val = rightExponent.val := maxLeft.trans same
      apply spec_bind (extracted_legacy_half_sum_and_difference left right
        (leftCanonical.resolve_left (maxLeft ▸ nonzero))
        (rightCanonical.resolve_left (maxRight ▸ nonzero)))
      rintro ⟨sum, difference⟩ scaled
      have one : (1#u32 : U32).val = 1 := by decide
      apply spec_bind (U32.sub_spec (x := exponent) (y := 1#u32) (by rw [one]; omega))
      intro outputExponent reduced
      rw [spec_ok]
      have shift : outputExponent.val = exponent.val - 1 := by simpa only [one] using reduced.1
      have offset : exponent.val - outputExponent.val = 1 := by omega
      have within : outputExponent.val ≤ exponent.val := by omega
      simp only [LegacyBasisValue, ← maxLeft, ← maxRight, max_self, Nat.sub_self,
        pow_zero, mul_one, offset, pow_one]
      exact ⟨within, scaled.1, scaled.2⟩
    case' isFalse integral =>
      have separate : ¬ (leftExponent.val = rightExponent.val ∧ leftExponent.val ≠ 0) := by
        intro ⟨same, nonzero⟩
        have exponentNonzero : exponent.val ≠ 0 := by omega
        have notZero : exponent ≠ 0#u32 := by
          intro zero
          apply exponentNonzero
          rw [zero]
          decide
        exact integral (bne_iff_ne.mpr notZero)
  case' isFalse unequal =>
    have separate : ¬ (leftExponent.val = rightExponent.val ∧ leftExponent.val ≠ 0) := by
      intro ⟨same, _⟩
      exact unequal (UScalar.eq_equiv _ _ |>.mpr same)
  all_goals
    apply spec_bind (U32.sub_spec (x := exponent) (y := leftExponent) leftWithin)
    intro leftShift leftShiftValue
    have leftScale : leftShift.val = max leftExponent.val rightExponent.val - leftExponent.val := by
      rw [← exponentValue]
      exact leftShiftValue.1
    apply spec_bind (extracted_legacy_alignment left leftShift)
    intro leftAligned leftAnswer
    split at leftAnswer
    next =>
      obtain ⟨leftNumerator, rfl, leftValue⟩ := leftAnswer
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      apply spec_bind (U32.sub_spec (x := exponent) (y := rightExponent) rightWithin)
      intro rightShift rightShiftValue
      have rightScale : rightShift.val = max leftExponent.val rightExponent.val - rightExponent.val := by
        rw [← exponentValue]
        exact rightShiftValue.1
      apply spec_bind (extracted_legacy_alignment right rightShift)
      intro rightAligned rightAnswer
      split at rightAnswer
      next =>
        obtain ⟨rightNumerator, rfl, rightValue⟩ := rightAnswer
        simp only [Std.bind_ok]
        apply spec_bind (extracted_legacy_sum_and_difference leftNumerator rightNumerator)
        intro coordinates exactCoordinates
        split at exactCoordinates
        next =>
          obtain ⟨sum, difference, rfl, sumValue, differenceValue⟩ := exactCoordinates
          simp only [Std.bind_ok]
          change (Result.ok (.Ok (sum, difference, exponent))) ⦃
            LegacyBasisValue left.val leftExponent.val right.val rightExponent.val ⦄
          rw [spec_ok]
          simp only [LegacyBasisValue, ← exponentValue, Nat.sub_self, pow_zero, mul_one, Nat.le_refl, true_and]
          rw [exponentValue, ← leftScale, ← rightScale, ← leftValue, ← rightValue]
          exact ⟨sumValue, differenceValue⟩
        next =>
          rename_i failed
          have notFits : ¬ LegacyAlignmentFits left.val leftExponent.val right.val rightExponent.val := by
            intro fits
            apply failed
            rw [leftValue, rightValue, leftScale, rightScale]
            exact fits.2.2
          rw [exactCoordinates]
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok,
            LegacyBasisValue, separate, notFits]
      next =>
        rename_i failed
        have notFits : ¬ LegacyAlignmentFits left.val leftExponent.val right.val rightExponent.val := by
          intro fits
          apply failed
          rw [rightScale]
          exact fits.2.1
        rw [rightAnswer]
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok,
          LegacyBasisValue, separate, notFits]
    next =>
      rename_i failed
      have notFits : ¬ LegacyAlignmentFits left.val leftExponent.val right.val rightExponent.val := by
        intro fits
        apply failed
        rw [leftScale]
        exact fits.1
      rw [leftAnswer]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok,
        LegacyBasisValue, separate, notFits]

private theorem scaled_same_value (numerator reference : Int) (exponent common : Nat)
    (within : exponent ≤ common)
    (aligned : numerator * (2 : Int) ^ (common - exponent) = reference) :
    (⟨numerator, exponent⟩ : QleisliKernel.RInfScalar.Coefficient).SameValue ⟨reference, common⟩ := by
  change numerator * (2 : Int) ^ common = reference * (2 : Int) ^ exponent
  calc
    numerator * (2 : Int) ^ common =
        numerator * ((2 : Int) ^ (common - exponent) * (2 : Int) ^ exponent) := by
      rw [← pow_add, Nat.sub_add_cancel within]
    _ = reference * (2 : Int) ^ exponent := by rw [← Int.mul_assoc, aligned]

/-- The exact values of the two changed coordinates in the independent Lean basis. -/
def KernelLegacyBasisValue (legacy : QleisliKernel.RInfScalar.LegacyCoordinates)
    (answer : core.result.Result (I128 × I128 × U32) ScalarError) : Prop :=
  match answer with
  | .Ok (sum, difference, exponent) =>
    exponent.val ≤ max legacy.b.exponent legacy.d.exponent ∧
    ∃ first third : QleisliKernel.RInfScalar.Term,
      (QleisliKernel.RInfScalar.legacyBasisTerms legacy)[1]? = some first ∧
      (QleisliKernel.RInfScalar.legacyBasisTerms legacy)[3]? = some third ∧
      (⟨sum.val, exponent.val⟩ : QleisliKernel.RInfScalar.Coefficient).SameValue first.coefficient ∧
      (⟨difference.val, exponent.val⟩ : QleisliKernel.RInfScalar.Coefficient).SameValue third.coefficient
  | .Err error => error = .Capacity ∧
    ¬ (legacy.b.exponent = legacy.d.exponent ∧ legacy.b.exponent ≠ 0) ∧
    ¬ LegacyAlignmentFits legacy.b.numerator legacy.b.exponent legacy.d.numerator legacy.d.exponent

/-- The extracted Rust basis change gives the Lean wide coordinates or the exact failed alignment conditions. -/
theorem extracted_legacy_basis_agrees_with_kernel
    (a c : QleisliKernel.RInfScalar.Coefficient)
    (b : I128) (bExponent : U32) (d : I128) (dExponent : U32)
    (bCanonical : bExponent.val = 0 ∨ b.val % 2 = 1)
    (dCanonical : dExponent.val = 0 ∨ d.val % 2 = 1) :
    legacy_basis_coefficients b bExponent d dExponent ⦃ KernelLegacyBasisValue
      ⟨a, ⟨b.val, bExponent.val⟩, c, ⟨d.val, dExponent.val⟩⟩ ⦄ := by
  apply spec_mono (extracted_legacy_basis_coefficients b bExponent d dExponent bCanonical dCanonical)
  intro answer exactValue
  cases answer with
  | Err error => exact exactValue
  | Ok value =>
    obtain ⟨sum, difference, exponent⟩ := value
    let common := max bExponent.val dExponent.val
    let left := b.val * (2 : Int) ^ (common - bExponent.val)
    let right := d.val * (2 : Int) ^ (common - dExponent.val)
    obtain ⟨within, sumValue, differenceValue⟩ := exactValue
    exact ⟨within, ⟨⟨1, 3⟩, ⟨left + right, common⟩⟩, ⟨⟨3, 3⟩, ⟨right - left, common⟩⟩, rfl, rfl,
      scaled_same_value _ _ _ _ within sumValue, scaled_same_value _ _ _ _ within differenceValue⟩

#print axioms extracted_legacy_alignment
#print axioms extracted_legacy_sum_and_difference
#print axioms extracted_legacy_half_sum_and_difference
#print axioms extracted_legacy_basis_coefficients
#print axioms extracted_legacy_basis_agrees_with_kernel

end RInfScalarResearch
