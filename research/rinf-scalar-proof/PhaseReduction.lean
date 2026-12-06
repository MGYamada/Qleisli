import SingletonAddition

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP
open alloc.vec (Vec)

namespace RInfScalarResearch

open QleisliKernel

private theorem signed_word_bits (value : I128) :
    (value.bv.toNat : Int) = value.val % ((2 : Int) ^ 128) := by
  have signed : value.val = Int.bmod value.bv.toNat (2 ^ 128) := by
    rw [← I128.bv_toInt_eq, BitVec.toInt_eq_toNat_bmod]
  have bound : (value.bv.toNat : Int) < (2 : Int) ^ 128 := by
    exact_mod_cast value.bv.isLt
  rw [signed]
  change (value.bv.toNat : Int) = Int.bmod value.bv.toNat (2 ^ 128) % ((2 ^ 128 : Nat) : Int)
  rw [Int.bmod_emod]
  change (value.bv.toNat : Int) = (value.bv.toNat : Int) % ((2 : Int) ^ 128)
  rw [Int.emod_eq_of_lt (by omega) bound]

private theorem maximum_shifted (shift : Nat) (within : shift ≤ 127) :
    ((2 : Int) ^ 127 - 1) / (2 : Int) ^ shift = (2 : Int) ^ (127 - shift) - 1 := by
  let half := (2 : Int) ^ (127 - shift)
  let factor := (2 : Int) ^ shift
  have positive : 0 < factor := Int.pow_pos (by decide)
  have power : (2 : Int) ^ 127 = half * factor := by
    dsimp [half, factor]
    rw [← Int.pow_add, Nat.sub_add_cancel within]
    decide
  rw [power]
  change (half * factor - 1) / factor = half - 1
  have shifted : half * factor - 1 = (half - 1) * factor + (factor - 1) := by
    rw [Int.sub_mul, Int.one_mul]
    omega
  rw [shifted, Int.mul_add_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  exact Int.add_zero _

private theorem phase_mask (shift : U32) (within : shift.val ≤ 127) :
    (core.num.I128.MAX >>> shift) ⦃ mask => mask.bv.toNat = 2 ^ (127 - shift.val) - 1 ⦄ := by
  apply spec_mono (I128.ShiftRight_spec core.num.I128.MAX shift (by omega))
  intro mask exactMask
  have top : (core.num.I128.MAX : I128).val = (2 : Int) ^ 127 - 1 := by cbv
  have value : mask.val = (2 : Int) ^ (127 - shift.val) - 1 := by
    rw [exactMask.1, Int.shiftRight_eq_div_pow, top]
    simpa only [Int.natCast_pow, Nat.cast_ofNat] using maximum_shifted _ within
  have positive : (0 : Int) < (2 : Int) ^ (127 - shift.val) := Int.pow_pos (by decide)
  have max := mask.hmax
  have fits : mask.val < (2 : Int) ^ 128 := by
    have maxSigned : mask.val < (2 : Int) ^ 127 := max
    omega
  have bits := signed_word_bits mask
  rw [Int.emod_eq_of_lt (by omega) fits, value] at bits
  have positiveNat : 1 ≤ (2 : Nat) ^ (127 - shift.val) := Nat.two_pow_pos _
  exact_mod_cast bits

private theorem low_bits_are_remainder (value mask : I128) (bits : Nat) (within : bits ≤ 127)
    (maskBits : mask.bv.toNat = 2 ^ bits - 1) :
    lift (value &&& mask) ⦃ remainder => remainder.val = value.val % (2 : Int) ^ bits ⦄ := by
  apply spec_mono (IScalar.and_spec value mask)
  intro remainder exactRemainder
  have modulusDvd : (2 : Int) ^ bits ∣ (2 : Int) ^ 128 := by
    refine ⟨2 ^ (128 - bits), ?_⟩
    rw [← Int.pow_add, Nat.add_sub_of_le (by omega : bits ≤ 128)]
  have small : value.val % ((2 : Int) ^ bits) < (2 : Int) ^ 127 :=
    (Int.emod_lt_of_pos _ (Int.pow_pos (by decide))).trans_le (by
      exact_mod_cast Nat.pow_le_pow_right Nat.zero_lt_two within)
  rw [← I128.bv_toInt_eq remainder]
  change remainder.bv.toInt = _
  rw [exactRemainder.2, BitVec.toInt_and, maskBits, Nat.and_two_pow_sub_one_eq_mod]
  have castModulo : ((value.bv.toNat % 2 ^ bits : Nat) : Int) = value.val % (2 : Int) ^ bits := by
    rw [Int.natCast_mod, Int.natCast_pow, Nat.cast_ofNat, signed_word_bits, Int.emod_emod_of_dvd _ modulusDvd]
  rw [castModulo]
  change Int.bmod (value.val % (2 : Int) ^ bits) (2 ^ 128) = _
  have nonnegative := Int.emod_nonneg value.val (show (2 : Int) ^ bits ≠ 0 from by positivity)
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem exact_quotient (value : I128) (bits : U32) (within : bits.val < 128) :
    (value >>> bits) ⦃ quotient => quotient.val = value.val / (2 : Int) ^ bits.val ⦄ := by
  apply spec_mono (I128.ShiftRight_spec value bits within)
  intro quotient equation
  simp only [equation.1, Int.shiftRight_eq_div_pow, Int.natCast_pow, Nat.cast_ofNat]

private theorem quotient_parity (quotient : I128) :
    (quotient % 2#i128) ⦃ rem => (rem != 0#i128) = (quotient.val % 2 != 0) ⦄ := by
  apply spec_mono (I128.rem_spec quotient (by decide : (2#i128 : I128).val ≠ 0))
  intro rem result
  change rem.val = Int.tmod quotient.val 2 at result
  have equivalence : rem = 0#i128 ↔ quotient.val % 2 = 0 := by
    have zero : rem = 0#i128 ↔ rem.val = 0 := by scalar_tac
    rw [zero, result, ← Int.dvd_iff_tmod_eq_zero, Int.dvd_iff_emod_eq_zero]
  exact Bool.eq_iff_iff.mpr (bne_iff_ne.trans ((not_congr equivalence).trans bne_iff_ne.symm))

abbrev PhaseAnswer := core.result.Result (Phase × Bool) ScalarError

def toKernelPhaseResult : PhaseAnswer → Except RInfScalar.Error (RInfScalar.Phase × Bool)
  | .Ok (phase, negative) => .ok (toKernelPhase phase, negative)
  | .Err error => .error (toKernelError error)

private theorem mapped_phase_zero : toKernelPhase Phase.ZERO = ⟨0, 0⟩ := by
  unfold Phase.ZERO toKernelPhase
  simp only [UScalar.ofNatCore_val_eq]

private def storePhase (remainder : I128) (exponent : U32) (negative : Bool) : Result PhaseAnswer := do
  let largest ← lift (UScalar.hcast .I128 core.num.U64.MAX)
  if remainder > largest then .ok (.Err .Capacity)
  else if remainder = 0#i128 then .ok (.Ok (Phase.ZERO, negative))
  else
    let narrowed ← lift (IScalar.hcast .U64 remainder)
    .ok (.Ok (⟨narrowed, exponent⟩, negative))

private theorem stored_phase (remainder : I128) (exponent : U32) (negative : Bool)
    (nonnegative : 0 ≤ remainder.val) :
    storePhase remainder exponent negative ⦃ result =>
      toKernelPhaseResult result = RInfScalar.phaseFromRemainder remainder.val.toNat exponent.val negative ⦄ := by
  unfold storePhase RInfScalar.phaseFromRemainder
  simp only [lift, Std.bind_ok]
  have largest : (UScalar.hcast .I128 core.num.U64.MAX).val = (2 : Int) ^ 64 - 1 := by cbv
  have tooBig : (UScalar.hcast .I128 core.num.U64.MAX) < remainder ↔
      2 ^ 64 ≤ remainder.val.toNat := by
    change (UScalar.hcast .I128 core.num.U64.MAX).val < remainder.val ↔ _
    rw [largest]
    omega
  by_cases full : (UScalar.hcast .I128 core.num.U64.MAX) < remainder
  · rw [ite_eq_left full, spec_ok]
    change _ = if 2 ^ 64 ≤ remainder.val.toNat then _ else _
    rw [ite_eq_left (tooBig.mp full)]
    rfl
  · have fits : ¬ 2 ^ 64 ≤ remainder.val.toNat := fun tooLarge => full (tooBig.mpr tooLarge)
    rw [ite_eq_right full]
    change _ ⦃ result => toKernelPhaseResult result =
      if 2 ^ 64 ≤ remainder.val.toNat then _ else _ ⦄
    simp only [ite_eq_right fits]
    by_cases zero : remainder = 0#i128
    · have empty : remainder.val.toNat = 0 := by scalar_tac
      rw [ite_eq_left zero, spec_ok, ite_eq_left empty]
      simp only [toKernelPhaseResult, mapped_phase_zero, RInfScalar.phase_zero_coordinates]
    · have nonzero : remainder.val.toNat ≠ 0 := by
        have value : remainder.val ≠ 0 := by scalar_tac
        omega
      simp only [ite_eq_right zero, spec_ok, toKernelPhaseResult, ite_eq_right nonzero]
      have narrowed : (IScalar.hcast .U64 remainder).val = remainder.val.toNat := by
        rw [IScalar.hcast_val_eq]
        change (remainder.val % ((2 : Int) ^ 64)).toNat = remainder.val.toNat
        rw [Int.emod_eq_of_lt nonnegative (by omega)]
      simp only [toKernelPhase, narrowed]

private def reduceNormalized (numerator : I128) (exponent : U32) : Result PhaseAnswer := do
  if exponent = 0#u32 then .ok (.Ok (Phase.ZERO, false))
  else if exponent > MAX_EXPONENT then .ok (.Err .Capacity)
  else if exponent ≤ 128#u32 then
    let maskShift ← 128#u32 - exponent
    let mask ← core.num.I128.MAX >>> maskShift
    let remainder ← lift (numerator &&& mask)
    let width ← exponent - 1#u32
    let quotient ← numerator >>> width
    let parity ← quotient % 2#i128
    storePhase remainder exponent (parity != 0#i128)
  else if numerator < 0#i128 then .ok (.Err .Capacity)
  else storePhase numerator exponent false

private theorem normalized_phase_agrees (numerator : I128) (exponent : U32) :
    reduceNormalized numerator exponent ⦃ result =>
      toKernelPhaseResult result = RInfScalar.phaseReductionSpec numerator.val exponent.val ⦄ := by
  unfold reduceNormalized RInfScalar.phaseReductionSpec
  have exponentMax : MAX_EXPONENT.val = 1000000 := by cbv
  by_cases zero : exponent = 0#u32
  · have empty : exponent.val = 0 := by scalar_tac
    rw [ite_eq_left zero, spec_ok, ite_eq_left empty]
    simp only [toKernelPhaseResult, mapped_phase_zero, RInfScalar.phase_zero_coordinates]
  · have positive : 1 ≤ exponent.val := by scalar_tac
    rw [ite_eq_right zero, ite_eq_right (by omega : exponent.val ≠ 0)]
    by_cases tooLarge : MAX_EXPONENT < exponent
    · have tooLargeVal : 1000000 < exponent.val := by
        change MAX_EXPONENT.val < exponent.val at tooLarge
        simpa only [exponentMax] using tooLarge
      rw [ite_eq_left tooLarge, spec_ok]
      change _ = if 1000000 < exponent.val then _ else _
      rw [ite_eq_left tooLargeVal]
      rfl
    · have fits : ¬ 1000000 < exponent.val := by
        change ¬ MAX_EXPONENT.val < exponent.val at tooLarge
        simpa only [exponentMax] using tooLarge
      rw [ite_eq_right tooLarge]
      change _ ⦃ result => toKernelPhaseResult result =
        if 1000000 < exponent.val then _ else _ ⦄
      rw [ite_eq_right fits]
      by_cases short : exponent.val ≤ 128
      · rw [ite_eq_left (show exponent ≤ 128#u32 from short), ite_eq_left short]
        apply spec_bind (U32.sub_spec (x := 128#u32) (y := exponent) short)
        intro maskShift exactShift
        have shift : maskShift.val = 128 - exponent.val := exactShift.1
        apply spec_bind (phase_mask maskShift (by omega))
        intro mask maskBits
        have maskWidth : 127 - maskShift.val = exponent.val - 1 := by omega
        rw [maskWidth] at maskBits
        apply spec_bind (low_bits_are_remainder numerator mask (exponent.val - 1) (by omega) maskBits)
        intro remainder masked
        apply spec_bind (U32.sub_spec (x := exponent) (y := 1#u32) positive)
        intro width exactWidth
        have bits : width.val = exponent.val - 1 := exactWidth.1
        apply spec_bind (exact_quotient numerator width (by omega))
        intro quotient divided
        apply spec_bind (quotient_parity quotient)
        intro parity odd
        have remNonnegative : 0 ≤ remainder.val := by
          rw [masked]
          exact Int.emod_nonneg _ (by positivity)
        apply spec_mono (stored_phase remainder exponent (parity != 0#i128) remNonnegative)
        intro result stored
        rw [stored, masked, odd, divided, bits]
      · rw [ite_eq_right (show ¬ exponent ≤ 128#u32 from short), ite_eq_right short]
        by_cases negative : numerator < 0#i128
        · rw [ite_eq_left negative, ite_eq_left (show numerator.val < 0 from negative), spec_ok]
          rfl
        · rw [ite_eq_right negative, ite_eq_right (show ¬ numerator.val < 0 from negative)]
          exact stored_phase numerator exponent false (Int.not_lt.mp negative)

/-- Actual extracted signed phase reduction matches production Lean for every machine input. -/
theorem extracted_phase_reduction_agrees (numerator : I128) (exponent : U32) :
    Phase.reduce_signed numerator exponent ⦃ result =>
      toKernelPhaseResult result = RInfScalar.phaseReductionReference numerator.val exponent.val ⦄ := by
  unfold Phase.reduce_signed
  by_cases zero : numerator = 0#i128
  · have value : numerator.val = 0 := by scalar_tac
    rw [ite_eq_left zero, spec_ok, value, RInfScalar.phaseReductionReference_zero]
    simp only [toKernelPhaseResult, mapped_phase_zero]
  · rw [ite_eq_right zero]
    have nonzero : numerator.val ≠ 0 := by scalar_tac
    have normalization := extracted_normalize_denominator (numerator, exponent) nonzero
    change normalize_denominator numerator exponent ⦃ _ ⦄ at normalization
    apply spec_bind normalization
    intro reduced characterization
    rcases reduced with ⟨reducedNumerator, reducedExponent⟩
    obtain ⟨value, canonical⟩ := characterization
    have kernel := RInfScalar.phaseReductionReference_spec numerator.val exponent.val
      ⟨reducedNumerator.val, reducedExponent.val⟩ numerator.hBounds nonzero value canonical
    change reduceNormalized reducedNumerator reducedExponent ⦃ _ ⦄
    rw [kernel]
    exact normalized_phase_agrees reducedNumerator reducedExponent

private theorem phase_singleton (phase : Phase) (negative : Bool) :
    SparseScalar.phase_term phase negative ⦃ scalar =>
      scalar.val.map toKernelTerm = [⟨toKernelPhase phase, ⟨if negative then -1 else 1, 0⟩⟩] ⦄ := by
  let coefficient := if negative then (-1)#i64 else 1#i64
  have choose : (if negative then (.ok (-1)#i64 : Result I64) else .ok 1#i64) = .ok coefficient := by
    cases negative <;> rfl
  unfold SparseScalar.phase_term SparseScalar.zero
  rw [choose, Std.bind_ok, Std.bind_ok]
  have room : (Vec.new Term).length < Usize.max := by
    simp only [Vec.length, Vec.from_val, List.length_nil]
    scalar_tac
  apply spec_bind (Vec.push_spec _ _ room)
  intro scalar terms
  rw [spec_ok, terms]
  have value : coefficient.val = if negative then -1 else 1 := by
    cases negative <;> cbv
  have exponent : (0#u32 : U32).val = 0 := by scalar_tac
  simp only [Vec.from_val, List.nil_append, List.map_cons, List.map_nil, toKernelTerm,
    toKernelCoefficient, value, exponent]

/-- The public Rust zero constructor and production Lean zero have identical support. -/
theorem extracted_zero_agrees :
    SparseScalar.zero ⦃ result => result.val.map toKernelTerm = RInfScalar.zero.terms ⦄ := by
  simp only [SparseScalar.zero, spec_ok, Vec.from_val, List.map_nil, RInfScalar.zero]

/-- The public Rust one constructor and production Lean one have identical coordinates. -/
theorem extracted_one_agrees :
    SparseScalar.one ⦃ result => result.val.map toKernelTerm = RInfScalar.one.terms ⦄ := by
  simpa only [SparseScalar.one, RInfScalar.one_terms, mapped_phase_zero, Bool.false_eq_true, ite_false]
    using phase_singleton Phase.ZERO false

/-- Public construction returns the same canonical term or capacity error at every machine coordinate. -/
theorem extracted_checked_phase_agrees (numerator : I128) (exponent : U32) :
    SparseScalar.checked_phase numerator exponent ⦃ result =>
      toKernelResult result = (RInfScalar.checkedPhase numerator.val exponent.val).map RInfScalar.Scalar.terms ⦄ := by
  unfold SparseScalar.checked_phase
  apply spec_bind (extracted_phase_reduction_agrees numerator exponent)
  intro result reduced
  rw [RInfScalar.checkedPhase_terms, ← reduced]
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, toKernelResult, toKernelPhaseResult, Except.map]
  | Ok value =>
    rcases value with ⟨phase, negative⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    apply spec_bind (phase_singleton phase negative)
    intro scalar singleton
    simp only [spec_ok, toKernelResult, toKernelPhaseResult, Except.map, singleton]

#print axioms extracted_phase_reduction_agrees
#print axioms extracted_zero_agrees
#print axioms extracted_one_agrees
#print axioms extracted_checked_phase_agrees

end RInfScalarResearch
