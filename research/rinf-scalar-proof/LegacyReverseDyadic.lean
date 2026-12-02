import Denominator
import QleisliKernel.RInfScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std WP QleisliKernel

namespace RInfScalarResearch

/-- The legacy reduction loop divides out an exact power of two and stops at an integer or odd numerator. -/
theorem extracted_legacy_dyadic_reduce (numerator : I128) (exponent : U32) :
    RustScalar.contract.exact.Dyadic.new_loop numerator exponent ⦃ result =>
      (∃ removed : Nat, ReducedBy (numerator, exponent) result removed) ∧
      (result.2.val = 0 ∨ ¬ (2 : Int) ∣ result.1.val) ⦄ := by
  unfold RustScalar.contract.exact.Dyadic.new_loop
  apply loop.spec_decr_nat (fun state => state.2.val)
    (fun state => ∃ removed : Nat, ReducedBy (numerator, exponent) state removed)
  · rintro ⟨value, scale⟩ ⟨removed, reduced⟩
    unfold RustScalar.contract.exact.Dyadic.new_loop.body
    dsimp only
    by_cases integral : scale.val = 0
    · have zero : scale = 0#u32 := by scalar_tac
      rw [ite_eq_right (by simp [zero]), spec_ok]
      exact ⟨⟨removed, reduced⟩, Or.inl integral⟩
    · have positive : 0 < scale.val := by omega
      have nonzeroWord : scale ≠ 0#u32 := by scalar_tac
      rw [ite_eq_left (bne_iff_ne.mpr nonzeroWord)]
      have two : (2#i128 : I128).val = 2 := by decide
      apply spec_bind (I128.rem_spec value (y := 2#i128) (by rw [two]; decide))
      intro remainder remValue
      have even : remainder = 0#i128 ↔ (2 : Int) ∣ value.val := by
        rw [IScalar.eq_equiv, remValue, two]
        exact Int.dvd_iff_tmod_eq_zero.symm
      by_cases divisible : (2 : Int) ∣ value.val
      · rw [ite_eq_left (even.mpr divisible)]
        apply spec_bind (I128.div_spec (x := value) (y := 2#i128) (by rw [two]; decide) (by omega))
        intro quotient divValue
        apply spec_bind (U32.sub_spec (x := scale) (y := 1#u32) (by scalar_tac))
        intro nextScale scaleValue
        rw [spec_ok]
        have halved : quotient.val * 2 = value.val := by
          rw [divValue, two]
          exact Int.tdiv_mul_cancel_of_tmod_eq_zero (Int.tmod_eq_zero_of_dvd divisible)
        have decreased : nextScale.val + 1 = scale.val := by scalar_tac
        change (∃ count, ReducedBy (numerator, exponent) (quotient, nextScale) count) ∧
          nextScale.val < scale.val
        refine ⟨⟨1 + removed, ?_, ?_⟩, by omega⟩
        · change nextScale.val + (1 + removed) = exponent.val
          rw [← Nat.add_assoc, decreased]
          exact reduced.1
        · change quotient.val * (2 : Int) ^ (1 + removed) = numerator.val
          rw [Int.pow_add, pow_one, ← Int.mul_assoc, halved]
          exact reduced.2
      · rw [ite_eq_right (fun zero => divisible (even.mp zero)), spec_ok]
        exact ⟨⟨removed, reduced⟩, Or.inr divisible⟩
  · exact ⟨0, Nat.add_zero _, by simp⟩

/-- Exact reduction and the legacy denominator limit for the extracted dyadic constructor. -/
def LegacyDyadicResult (input : DenominatorPair)
    (answer : core.result.Result RustScalar.contract.exact.Dyadic RustScalar.contract.exact.ExactError) : Prop :=
  if input.1.val = 0 then answer = .Ok ⟨0#i128, 0#u32⟩
  else ∃ (reduced : DenominatorPair) (removed : Nat),
    ReducedBy input reduced removed ∧
    (reduced.2.val = 0 ∨ ¬ (2 : Int) ∣ reduced.1.val) ∧
    answer = (if 126 < reduced.2.val then .Err .ArithmeticCapacity else .Ok ⟨reduced.1, reduced.2⟩)

/-- The public legacy constructor applies its typed limit after exact canonical reduction. -/
theorem extracted_legacy_dyadic (numerator : I128) (exponent : U32) :
    RustScalar.contract.exact.Dyadic.new numerator exponent ⦃ LegacyDyadicResult (numerator, exponent) ⦄ := by
  unfold RustScalar.contract.exact.Dyadic.new
  by_cases zero : numerator.val = 0
  · have wordZero : numerator = 0#i128 := by scalar_tac
    rw [ite_eq_left wordZero]
    simp [RustScalar.contract.exact.Dyadic.integer, Std.bind_ok, spec_ok, LegacyDyadicResult, zero]
  · have wordNonzero : numerator ≠ 0#i128 := by scalar_tac
    rw [ite_eq_right wordNonzero]
    apply spec_bind (extracted_legacy_dyadic_reduce numerator exponent)
    rintro ⟨value, scale⟩ ⟨⟨removed, reduced⟩, canonical⟩
    change (if RustScalar.contract.exact.MAX_DENOMINATOR_BITS < scale then
        Result.ok (core.result.Result.Err RustScalar.contract.exact.ExactError.ArithmeticCapacity)
      else Result.ok (core.result.Result.Ok (RustScalar.contract.exact.Dyadic.mk value scale))) ⦃
        LegacyDyadicResult (numerator, exponent) ⦄
    have denominatorLimit : RustScalar.contract.exact.MAX_DENOMINATOR_BITS.val = 126 := by cbv
    by_cases exceeds : 126 < scale.val
    · have guard : RustScalar.contract.exact.MAX_DENOMINATOR_BITS < scale := by
        change RustScalar.contract.exact.MAX_DENOMINATOR_BITS.val < scale.val
        rwa [denominatorLimit]
      rw [ite_eq_left guard, spec_ok]
      simp only [LegacyDyadicResult, zero, ite_false]
      exact ⟨(value, scale), removed, reduced, canonical, (ite_eq_left exceeds).symm⟩
    · have guard : ¬ RustScalar.contract.exact.MAX_DENOMINATOR_BITS < scale := by
        change ¬ RustScalar.contract.exact.MAX_DENOMINATOR_BITS.val < scale.val
        rwa [denominatorLimit]
      rw [ite_eq_right guard, spec_ok]
      simp only [LegacyDyadicResult, zero, ite_false]
      exact ⟨(value, scale), removed, reduced, canonical, (ite_eq_right exceeds).symm⟩

def toKernelLegacyDyadicResult :
    core.result.Result RustScalar.contract.exact.Dyadic RustScalar.contract.exact.ExactError →
      Except RInfScalar.Error RInfScalar.Coefficient
  | .Ok value => .ok ⟨value.numerator.val, value.denominator_bits.val⟩
  | .Err _ => .error .capacity

/-- The extracted Rust constructor and the production Lean coordinate agree, including the limit. -/
theorem extracted_legacy_dyadic_agrees (numerator : I128) (exponent : U32) :
    RustScalar.contract.exact.Dyadic.new numerator exponent ⦃ answer =>
      RInfScalar.legacyCoordinate numerator.val exponent.val = toKernelLegacyDyadicResult answer ⦄ := by
  apply spec_mono (extracted_legacy_dyadic numerator exponent)
  intro answer observed
  have inputLower : -((2 : Int) ^ 127) ≤ numerator.val := numerator.hmin
  have inputUpper : numerator.val < (2 : Int) ^ 127 := numerator.hmax
  have bound : numerator.val.natAbs < 2 ^ 128 := by omega
  by_cases zero : numerator.val = 0
  · have result : answer = .Ok ⟨0#i128, 0#u32⟩ := by
      simpa only [LegacyDyadicResult, zero, ite_true] using observed
    have normalized := RInfScalar.legacyCoordinate_of_reduction numerator.val exponent.val ⟨0, 0⟩
      bound (by decide) ⟨exponent.val, by simp [zero]⟩ (Or.inl rfl)
    rw [result, normalized]
    rfl
  · simp only [LegacyDyadicResult, zero, ite_false] at observed
    obtain ⟨⟨value, scale⟩, removed, reduced, canonical, recorded⟩ := observed
    let coordinate : RInfScalar.Coefficient := ⟨value.val, scale.val⟩
    have normalized := RInfScalar.legacyCoordinate_of_reduction numerator.val exponent.val coordinate
      bound value.hBounds ⟨removed, reduced.1, reduced.2⟩ canonical
    rw [recorded, normalized]
    by_cases exceeds : 126 < scale.val <;> simp [coordinate, exceeds, toKernelLegacyDyadicResult]

#print axioms extracted_legacy_dyadic_reduce
#print axioms extracted_legacy_dyadic
#print axioms extracted_legacy_dyadic_agrees

end RInfScalarResearch
