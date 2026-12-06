import ExtractedScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

private def DecimalPlace (magnitude divisor : U64) : Prop :=
  (∃ exponent : Nat, divisor.val = 10 ^ exponent) ∧ divisor.val ≤ max 1 magnitude.val

/-- The first extracted decimal writer loop selects the greatest decimal
place that fits the magnitude, with a single units place for zero. -/
private theorem decimal_start_place (magnitude divisor : U64) (place : DecimalPlace magnitude divisor) :
    append_decimal_loop0 magnitude divisor ⦃ output =>
      DecimalPlace magnitude output ∧ magnitude.val < 10 * output.val ⦄ := by
  generalize measured : magnitude.val / divisor.val = measure
  induction measure using Nat.strongRecOn generalizing divisor with
  | ind measure ih =>
    obtain ⟨⟨exponent, power⟩, within⟩ := place
    have positive : 0 < divisor.val := by rw [power]; exact Nat.pow_pos (by decide)
    unfold append_decimal_loop0
    rw [loop.eq_def]
    simp only [append_decimal_loop0.body, Std.bind_assoc]
    apply spec_bind (U64.div_spec magnitude (Nat.ne_of_gt positive))
    intro quotient quot
    change quotient.val = magnitude.val / divisor.val at quot
    by_cases more : 10 ≤ quotient.val
    · have test : (10#u64 : U64) ≤ quotient := (UScalar.le_equiv _ _).mpr more
      rw [ite_eq_left test, Std.bind_assoc]
      have scaled := (Nat.le_div_iff_mul_le positive).mp (quot ▸ more)
      have productFits : divisor.val * (10#u64 : U64).val ≤ U64.max := by
        have maximum : magnitude.val ≤ U64.max := by scalar_tac
        change divisor.val * 10 ≤ U64.max
        simpa only [Nat.mul_comm divisor.val 10] using Nat.le_trans scaled maximum
      apply spec_bind (U64.mul_spec productFits)
      intro next product
      simp only [Std.bind_ok]
      change next.val = divisor.val * 10 at product
      have nextPlace : DecimalPlace magnitude next := by
        refine ⟨⟨exponent + 1, ?_⟩, ?_⟩
        · rw [product, power, Nat.pow_succ]
        · rw [product, Nat.mul_comm divisor.val 10]
          exact Nat.le_trans scaled (Nat.le_max_right _ _)
      have decreases : magnitude.val / next.val < measure := by
        rw [product, ← Nat.div_div_eq_div_mul, measured]
        have previous : 0 < measure := by omega
        exact Nat.div_lt_self previous (by decide)
      exact ih _ decreases next nextPlace rfl
    · have test : ¬ (10#u64 : U64) ≤ quotient := fun le => more ((UScalar.le_equiv _ _).mp le)
      rw [ite_eq_right test, Std.bind_ok, spec_ok]
      exact ⟨⟨⟨exponent, power⟩, within⟩, (Nat.div_lt_iff_lt_mul positive).mp (by omega)⟩

theorem extracted_select_decimal_place (magnitude : U64) :
    append_decimal_loop0 magnitude 1#u64 ⦃ output =>
      (∃ exponent : Nat, output.val = 10 ^ exponent) ∧
        output.val ≤ max 1 magnitude.val ∧ magnitude.val < 10 * output.val ⦄ := by
  apply spec_mono (decimal_start_place magnitude 1#u64 ?_)
  · rintro output ⟨⟨exponent, within⟩, bound⟩
    exact ⟨exponent, within, bound⟩
  · exact ⟨⟨0, rfl⟩, Nat.le_max_left _ _⟩

private def decimalAscii (magnitude : Nat) : Nat → List Nat
  | 0 => [48 + magnitude % 10]
  | exponent + 1 =>
    (48 + (magnitude / 10 ^ (exponent + 1)) % 10) :: decimalAscii magnitude exponent

private theorem decimalAscii_succ (magnitude : Nat) (exponent : Nat) :
    decimalAscii magnitude (exponent + 1) =
      decimalAscii (magnitude / 10) exponent ++ [48 + magnitude % 10] := by
  induction exponent with
  | zero => simp [decimalAscii]
  | succ exponent ih =>
    change (48 + (magnitude / 10 ^ (exponent + 1 + 1)) % 10) :: decimalAscii magnitude (exponent + 1) =
      ((48 + ((magnitude / 10) / 10 ^ (exponent + 1)) % 10) ::
        decimalAscii (magnitude / 10) exponent) ++ [48 + magnitude % 10]
    rw [List.cons_append, Nat.div_div_eq_div_mul, Nat.pow_succ 10 (exponent + 1),
      Nat.mul_comm 10 (10 ^ (exponent + 1)), ih]

private theorem decimalAscii_eq (magnitude exponent : Nat)
    (lower : 10 ^ exponent ≤ max 1 magnitude) (upper : magnitude < 10 ^ (exponent + 1)) :
    decimalAscii magnitude exponent = (Nat.toDigits 10 magnitude).map Char.toNat := by
  induction exponent generalizing magnitude with
  | zero =>
    have oneDigit : magnitude < 10 := upper
    rw [Nat.toDigits_eq_ite (by decide : 1 < 10), ite_eq_left oneDigit]
    simp [decimalAscii, Nat.mod_eq_of_lt oneDigit, Nat.toNat_digitChar_of_lt_ten oneDigit]
  | succ exponent ih =>
    have powerPos : 1 ≤ 10 ^ exponent := Nat.pow_pos (by decide)
    have twoDigits : 10 ≤ magnitude := by
      rw [Nat.pow_succ] at lower
      omega
    have lowerMag : 10 ^ exponent * 10 ≤ magnitude := by
      rw [Nat.pow_succ, Nat.max_eq_right (by omega : 1 ≤ magnitude)] at lower
      exact lower
    have quotientLower : 10 ^ exponent ≤ max 1 (magnitude / 10) :=
      Nat.le_trans ((Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr lowerMag) (Nat.le_max_right _ _)
    have quotientUpper : magnitude / 10 < 10 ^ (exponent + 1) :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rwa [← Nat.pow_succ])
    have readDigits : Nat.toDigits 10 magnitude =
        Nat.toDigits 10 (magnitude / 10) ++ [(magnitude % 10).digitChar] := by
      rw [Nat.toDigits_eq_ite (by decide : 1 < 10), ite_eq_right (Nat.not_lt_of_ge twoDigits)]
    rw [decimalAscii_succ, ih _ quotientLower quotientUpper, readDigits]
    simp [Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt magnitude (by decide : 0 < 10))]

open alloc.vec (Vec)

private def byteValues (wire : Vec U8) : List Nat :=
  wire.val.map fun byte => byte.val

private theorem append_digit_step (wire : Vec U8) (magnitude divisor : U64)
    (positive : 0 < divisor.val) (space : wire.val.length < Usize.max) :
    append_decimal_loop1.body magnitude wire divisor ⦃ result =>
      ∃ after remaining, result = .cont (after, remaining) ∧
        byteValues after = byteValues wire ++ [48 + (magnitude.val / divisor.val) % 10] ∧
        remaining.val = divisor.val / 10 ⦄ := by
  have nonzero : divisor ≠ 0#u64 := fun zero => by
    rw [zero] at positive
    exact Nat.lt_irrefl 0 positive
  simp only [append_decimal_loop1.body, bne_iff_ne]
  rw [ite_eq_left nonzero]
  apply spec_bind (U64.div_spec magnitude (Nat.ne_of_gt positive))
  intro quotient quotientVal
  apply spec_bind (U64.rem_spec quotient (show (10#u64 : U64).val ≠ 0 by decide))
  intro remainder remainderVal
  simp only [lift, Std.bind_ok]
  change remainder.val = quotient.val % 10 at remainderVal
  have oneDigit : remainder.val < 10 := by rw [remainderVal]; exact Nat.mod_lt _ (by decide)
  have castExact : (UScalar.cast .U8 remainder).val = remainder.val := by
    rw [UScalar.cast_val_eq, show 2 ^ UScalarTy.U8.numBits = 256 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  apply spec_bind (U8.add_spec (x := 48#u8) (y := UScalar.cast .U8 remainder)
    (by
      rw [castExact, show (48#u8 : U8).val = 48 by decide, show U8.max = 255 by scalar_tac]
      omega))
  intro digit digitVal
  apply spec_bind (Vec.push_spec wire digit space)
  intro after pushed
  apply spec_bind (U64.div_spec divisor (show (10#u64 : U64).val ≠ 0 by decide))
  intro remaining remainingVal
  have added : byteValues after = byteValues wire ++ [48 + (magnitude.val / divisor.val) % 10] := by
    unfold byteValues
    rw [pushed, List.map_append, List.map_singleton, digitVal, castExact, remainderVal, quotientVal]
    rfl
  exact (spec_ok _).mpr ⟨after, remaining, rfl, added, remainingVal⟩

private theorem append_digit_places (wire : Vec U8) (magnitude divisor : U64) (exponent : Nat)
    (power : divisor.val = 10 ^ exponent) (space : wire.val.length + (exponent + 1) ≤ Usize.max) :
    append_decimal_loop1 wire magnitude divisor ⦃ output =>
      byteValues output = byteValues wire ++ decimalAscii magnitude.val exponent ⦄ := by
  induction exponent generalizing wire divisor with
  | zero =>
    have positive : 0 < divisor.val := by rw [power]; decide
    unfold append_decimal_loop1
    rw [loop.eq_def]
    apply spec_bind (append_digit_step wire magnitude divisor positive (by omega))
    rintro state ⟨after, remaining, rfl, appended, next⟩
    have last : remaining = 0#u64 := (UScalar.eq_equiv _ _).mpr (by rw [next, power]; decide)
    subst remaining
    change loop (fun (state : Vec U8 × U64) =>
      append_decimal_loop1.body magnitude state.1 state.2) (after, 0#u64) ⦃ output =>
      byteValues output = byteValues wire ++ decimalAscii magnitude.val 0 ⦄
    rw [loop.eq_def]
    simp [append_decimal_loop1.body, spec_ok, decimalAscii, power, appended]
  | succ exponent ih =>
    have positive : 0 < divisor.val := by rw [power]; exact Nat.pow_pos (by decide)
    unfold append_decimal_loop1
    rw [loop.eq_def]
    apply spec_bind (append_digit_step wire magnitude divisor positive (by omega))
    rintro state ⟨after, remaining, rfl, appended, next⟩
    have afterLength : after.val.length = wire.val.length + 1 := by
      simpa [byteValues] using congrArg List.length appended
    have nextPower : remaining.val = 10 ^ exponent := by rw [next, power, Nat.pow_succ]; simp
    change append_decimal_loop1 after magnitude remaining ⦃ output =>
      byteValues output = byteValues wire ++ decimalAscii magnitude.val (exponent + 1) ⦄
    apply spec_mono (ih after remaining nextPower (by omega))
    intro output digits
    rw [digits, appended, power, decimalAscii, List.append_assoc]
    rfl

/-- The complete extracted field appender writes exactly the printed decimal
digits followed by the separator. The bound leaves room for a full u64 field. -/
theorem extracted_append_decimal (wire : Vec U8) (magnitude : U64) (separator : U8)
    (capacity : wire.val.length + 21 ≤ Usize.max) :
    append_decimal wire magnitude separator ⦃ output =>
      output.val.map (fun byte => byte.val) =
        wire.val.map (fun byte => byte.val) ++ (Nat.toDigits 10 magnitude.val).map Char.toNat ++ [separator.val] ⦄ := by
  unfold append_decimal
  apply spec_bind (extracted_select_decimal_place magnitude)
  rintro divisor ⟨⟨exponent, power⟩, lower, upper⟩
  have exponentBound : exponent < 20 := by
    have maximum : magnitude.val < 2 ^ 64 := by scalar_tac
    apply Nat.lt_of_not_ge
    intro tooLarge
    have tooHigh := Nat.pow_le_pow_right (by decide : 0 < 10) tooLarge
    rw [power] at lower
    omega
  apply spec_bind (append_digit_places wire magnitude divisor exponent power (by omega))
  intro withDigits appended
  have lengthBound : withDigits.val.length = wire.val.length + (decimalAscii magnitude.val exponent).length := by
    simpa [byteValues] using congrArg List.length appended
  have digitCount (k : Nat) : (decimalAscii magnitude.val k).length = k + 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [decimalAscii, List.length_cons, ih]
  apply spec_mono (Vec.push_spec withDigits separator (by rw [lengthBound, digitCount]; omega))
  intro output pushed
  have canonical := decimalAscii_eq magnitude.val exponent (by simpa only [power] using lower)
    (by simpa only [power, Nat.pow_succ, Nat.mul_comm 10] using upper)
  unfold byteValues at appended
  rw [pushed, List.map_append, List.map_singleton, appended, canonical]

#print axioms extracted_select_decimal_place
#print axioms extracted_append_decimal

end RInfScalarResearch
