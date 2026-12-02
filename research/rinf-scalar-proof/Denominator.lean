import ExtractedScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

abbrev DenominatorPair := I128 × U32

private theorem exact_divisor (bits : U32) (supported : bits.val ≤ 64) :
    ((1#i128 : I128) <<< bits) ⦃ divisor => divisor.val = (2 : Int) ^ bits.val ⦄ := by
  have powerBound : (2 : Nat) ^ bits.val ≤ 2 ^ 64 :=
    Nat.pow_le_pow_right Nat.zero_lt_two supported
  have intBound : (2 : Int) ^ bits.val ≤ (2 : Int) ^ 64 := by exact_mod_cast powerBound
  have positive : 0 < (2 : Int) ^ bits.val := Int.pow_pos (by decide)
  apply spec_mono (I128.ShiftLeft_spec (1#i128) bits (by omega))
  intro divisor shifted
  have bound : Int.bmod ((2 : Int) ^ bits.val) I128.size = (2 : Int) ^ bits.val := by
    have size : I128.size = 2 ^ 128 := by scalar_tac
    rw [size]
    apply Int.bmod_eq_of_le <;> omega
  have one : (1#i128 : I128).val = 1 := by decide
  rw [shifted.1, Int.shiftLeft_eq, one, Int.one_mul, bound]

private def Cancels (value : DenominatorPair) (bits : Nat) : Prop :=
  bits ≤ value.2.val ∧ (2 : Int) ^ bits ∣ value.1.val

def ReducedBy (input output : DenominatorPair) (bits : Nat) : Prop :=
  output.2.val + bits = input.2.val ∧
    output.1.val * (2 : Int) ^ bits = input.1.val

/-- The extracted helper either preserves the pair or removes exactly the
requested power of two from its numerator and denominator. -/
private theorem extracted_cancel_denominator_bits (value : DenominatorPair) (bits : U32)
    (supported : bits.val ≤ 64) :
    cancel_denominator_bits value bits ⦃ output =>
      (Cancels value bits.val → ReducedBy value output bits.val) ∧
      (¬ Cancels value bits.val → output = value) ⦄ := by
  rcases value with ⟨numerator, exponent⟩
  unfold cancel_denominator_bits
  apply spec_bind (exact_divisor bits supported)
  intro divisor divisorVal
  have positive : 0 < divisor.val := by
    rw [divisorVal]
    exact Int.pow_pos (by decide)
  by_cases available : bits.val ≤ exponent.val
  · rw [ite_eq_left (show bits ≤ exponent from available)]
    apply spec_bind (I128.rem_spec numerator (ne_of_gt positive))
    intro remainder remainderVal
    have zero : remainder = 0#i128 ↔ (2 : Int) ^ bits.val ∣ numerator.val := by
      rw [IScalar.eq_equiv, remainderVal, divisorVal]
      exact Int.dvd_iff_tmod_eq_zero.symm
    by_cases divides : (2 : Int) ^ bits.val ∣ numerator.val
    · rw [ite_eq_left (zero.mpr divides)]
      apply spec_bind (I128.div_spec (x := numerator) (y := divisor)
        (ne_of_gt positive) (by omega))
      intro quotient quotientVal
      apply spec_bind (U32.sub_spec (x := exponent) (y := bits) available)
      intro remaining remainderExponent
      rw [spec_ok]
      refine ⟨?_, fun impossible => False.elim (impossible ⟨available, divides⟩)⟩
      intro _
      constructor
      · change remaining.val + bits.val = exponent.val
        omega
      · change quotient.val * (2 : Int) ^ bits.val = numerator.val
        rw [quotientVal, ← divisorVal]
        exact Int.tdiv_mul_cancel_of_tmod_eq_zero (by
          rw [divisorVal]
          exact Int.tmod_eq_zero_of_dvd divides)
    · rw [ite_eq_right (zero.not.mpr divides)]
      exact (spec_ok _).2 ⟨fun ⟨_, factor⟩ => False.elim (divides factor), fun _ => rfl⟩
  · rw [ite_eq_right (show ¬ bits ≤ exponent from available)]
    exact (spec_ok _).2 ⟨fun ⟨fits, _⟩ => False.elim (available fits), fun _ => rfl⟩

private def CancellationBound (value : DenominatorPair) (upper : Nat) : Prop :=
  ∀ bits, Cancels value bits → bits < upper

private theorem reduced_trans {input middle output : DenominatorPair} {first second : Nat}
    (early : ReducedBy input middle first) (late : ReducedBy middle output second) :
    ReducedBy input output (second + first) := by
  constructor
  · rw [← Nat.add_assoc, late.1, early.1]
  · rw [Int.pow_add, ← Int.mul_assoc, late.2, early.2]

private theorem initial_bound (value : DenominatorPair) (nonzero : value.1.val ≠ 0) :
    CancellationBound value 128 := by
  intro bits allowed
  have magnitude : value.1.val.natAbs ≤ 2 ^ 127 := by
    have lower : -((2 : Int) ^ 127) ≤ value.1.val := value.1.hmin
    have upper : value.1.val < (2 : Int) ^ 127 := value.1.hmax
    omega
  have divides : (2 : Nat) ^ bits ∣ value.1.val.natAbs := by
    simpa only [Int.natAbs_pow, show Int.natAbs 2 = 2 by decide] using
      Int.natAbs_dvd_natAbs.mpr allowed.2
  exact Nat.lt_of_not_ge (fun tooLarge => by
    have power : (2 : Nat) ^ 128 ≤ 2 ^ bits := Nat.pow_le_pow_right Nat.zero_lt_two tooLarge
    have bounded := Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) divides
    omega)

private theorem bounded_cancellation (value : DenominatorPair) (bits : U32)
    (supported : bits.val ≤ 64) (bounded : CancellationBound value (bits.val + bits.val)) :
    cancel_denominator_bits value bits ⦃ output =>
      (∃ removed, ReducedBy value output removed) ∧ CancellationBound output bits.val ⦄ := by
  apply spec_mono (extracted_cancel_denominator_bits value bits supported)
  intro output step
  by_cases cancels : Cancels value bits.val
  · have reduced := step.1 cancels
    refine ⟨⟨bits.val, reduced⟩, ?_⟩
    intro remaining possible
    have exponent : remaining + bits.val ≤ value.2.val := by
      have available := possible.1
      have decrease := reduced.1
      omega
    obtain ⟨multiple, factor⟩ := possible.2
    have divides : (2 : Int) ^ (remaining + bits.val) ∣ value.1.val := by
      refine ⟨multiple, ?_⟩
      calc
        value.1.val = output.1.val * (2 : Int) ^ bits.val := reduced.2.symm
        _ = ((2 : Int) ^ remaining * multiple) * (2 : Int) ^ bits.val := by rw [factor]
        _ = (2 : Int) ^ remaining * (2 : Int) ^ bits.val * multiple := Int.mul_right_comm _ _ _
        _ = (2 : Int) ^ (remaining + bits.val) * multiple := by rw [Int.pow_add]
    have limit := bounded (remaining + bits.val) ⟨exponent, divides⟩
    omega
  · have unchanged := step.2 cancels
    subst output
    refine ⟨⟨0, ⟨Nat.add_zero _, by simp⟩⟩, ?_⟩
    intro remaining possible
    apply Nat.lt_of_not_ge
    intro tooLarge
    apply cancels
    unfold Cancels at possible ⊢
    refine ⟨Nat.le_trans tooLarge possible.1, dvd_trans ?_ possible.2⟩
    refine ⟨(2 : Int) ^ (remaining - bits.val), ?_⟩
    rw [← Int.pow_add, Nat.add_sub_of_le tooLarge]

def normalizeDenominator (value : DenominatorPair) : Result DenominatorPair := do
  let by64 ← cancel_denominator_bits value 64#u32
  let by32 ← cancel_denominator_bits by64 32#u32
  let by16 ← cancel_denominator_bits by32 16#u32
  let by8 ← cancel_denominator_bits by16 8#u32
  let by4 ← cancel_denominator_bits by8 4#u32
  let by2 ← cancel_denominator_bits by4 2#u32
  cancel_denominator_bits by2 1#u32

private theorem bind_cancellation (origin input : DenominatorPair) (bits : U32)
    (supported : bits.val ≤ 64) (bounded : CancellationBound input (bits.val + bits.val))
    (preserved : ∃ removed, ReducedBy origin input removed) :
    cancel_denominator_bits input bits ⦃ output =>
      (∃ removed, ReducedBy origin output removed) ∧ CancellationBound output bits.val ⦄ := by
  apply spec_mono (bounded_cancellation input bits supported bounded)
  intro output ⟨⟨late, step⟩, bound⟩
  obtain ⟨early, started⟩ := preserved
  exact ⟨⟨late + early, reduced_trans started step⟩, bound⟩

/-- The seven calls extracted from Rust addition preserve the exact dyadic
value of every nonzero input. A remaining denominator has an odd numerator. -/
theorem extracted_normalize_denominator (value : DenominatorPair) (nonzero : value.1.val ≠ 0) :
    normalizeDenominator value ⦃ output =>
      (∃ removed, ReducedBy value output removed) ∧
        (output.2.val = 0 ∨ ¬ (2 : Int) ∣ output.1.val) ⦄ := by
  unfold normalizeDenominator
  apply spec_bind (bounded_cancellation value 64#u32 (by decide) (initial_bound value nonzero))
  intro by64 ⟨value64, bound64⟩
  apply spec_bind (bind_cancellation value by64 32#u32 (by decide) bound64 value64)
  intro by32 ⟨value32, bound32⟩
  apply spec_bind (bind_cancellation value by32 16#u32 (by decide) bound32 value32)
  intro by16 ⟨value16, bound16⟩
  apply spec_bind (bind_cancellation value by16 8#u32 (by decide) bound16 value16)
  intro by8 ⟨value8, bound8⟩
  apply spec_bind (bind_cancellation value by8 4#u32 (by decide) bound8 value8)
  intro by4 ⟨value4, bound4⟩
  apply spec_bind (bind_cancellation value by4 2#u32 (by decide) bound4 value4)
  intro by2 ⟨value2, bound2⟩
  apply spec_mono (bind_cancellation value by2 1#u32 (by decide) bound2 value2)
  intro output ⟨preserved, bound⟩
  refine ⟨preserved, ?_⟩
  by_cases integer : output.2.val = 0
  · exact Or.inl integer
  · refine Or.inr (fun even => ?_)
    have possible : Cancels output 1 := ⟨by omega, by simpa only [Int.pow_one] using even⟩
    have tooSmall := bound 1 possible
    exact (by decide : ¬ 1 < (1#u32 : U32).val) tooSmall

#print axioms extracted_cancel_denominator_bits
#print axioms extracted_normalize_denominator

end RInfScalarResearch
