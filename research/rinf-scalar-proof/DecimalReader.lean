import ExtractedScalar
import QleisliKernel.RInfScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

private def DecimalDigit (byte : U8) : Prop :=
  48 ≤ byte.val ∧ byte.val < 58

private instance (byte : U8) : Decidable (DecimalDigit byte) := by
  unfold DecimalDigit
  infer_instance

private theorem wrapping_check_digit (byte : U8) :
    core.num.U8.wrapping_sub byte 48#u8 < 10#u8 ↔ DecimalDigit byte := by
  unfold DecimalDigit
  rw [UScalar.lt_equiv, core.num.U8.wrapping_sub_val_eq]
  have size : UScalar.size .U8 = 256 := by scalar_tac
  have bounded : byte.val < 256 := byte.hmax
  change (byte.val + (UScalar.size .U8 - 48)) % UScalar.size .U8 < 10 ↔ _
  rw [size]
  omega

/-- The extracted spelling loop stops at the first byte outside ASCII digits,
or at the end of the slice when all remaining bytes are digits. -/
private theorem extracted_scan_decimal_digits (digits : Slice U8) (first last : Usize)
    (within : first.val ≤ last.val ∧ last.val ≤ digits.length)
    (before : ∀ j : Nat, first.val ≤ j → j < last.val →
      ∃ byte, digits.val[j]? = some byte ∧ DecimalDigit byte)
    (atLast : last.val < digits.length →
      ∃ byte, digits.val[last.val]? = some byte ∧ ¬ DecimalDigit byte) :
    decimal_loop0 digits first ⦃ stop => stop = last ⦄ := by
  unfold decimal_loop0
  apply loop.spec_decr_nat (fun j => last.val - j.val)
    (fun j => first.val ≤ j.val ∧ j.val ≤ last.val)
  · intro j bounds
    unfold decimal_loop0.body
    dsimp only
    split
    · rename_i canRead
      have inBounds : j.val < digits.length := by scalar_tac
      apply spec_bind (Slice.index_usize_spec digits j inBounds)
      intro byte read
      simp only [lift, Std.bind_ok]
      by_cases earlier : j.val < last.val
      · obtain ⟨expected, found, decimal⟩ := before j.val bounds.1 earlier
        rw [List.getElem?_eq_getElem inBounds, ← read, Option.some.injEq] at found
        subst expected
        rw [ite_eq_left ((wrapping_check_digit byte).mpr decimal)]
        apply spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
        intro next increased
        simp only [spec_ok]
        constructor
        · constructor <;> scalar_tac
        · scalar_tac
      · have lastIndex : j = last := by scalar_tac
        subst j
        obtain ⟨expected, found, invalid⟩ := atLast inBounds
        rw [List.getElem?_eq_getElem inBounds, ← read, Option.some.injEq] at found
        subst expected
        rw [ite_eq_right ((wrapping_check_digit byte).not.mpr invalid), spec_ok]
    · rename_i cannotRead
      simp only [spec_ok]
      scalar_tac
  · exact ⟨Nat.le_refl _, within.1⟩

private def decimalMagnitude (digits : List U8) : Int :=
  digits.foldl (fun magnitude byte => magnitude * 10 + ((byte.val : Int) - 48)) 0

private theorem magnitude_append (bytes : List U8) (byte : U8) :
    decimalMagnitude (bytes ++ [byte]) = decimalMagnitude bytes * 10 + ((byte.val : Int) - 48) := by
  simp [decimalMagnitude, List.foldl_append]

private theorem extracted_accumulate_decimal (digits : Slice U8)
    (bounded : digits.length ≤ 20) (valid : ∀ digit ∈ digits.val, DecimalDigit digit) :
    decimal_loop1 digits 0#i128 0#usize ⦃ result => result.val = decimalMagnitude digits.val ∧ 0 ≤ result.val ⦄ := by
  unfold decimal_loop1
  apply loop.spec_decr_nat (fun (_, index) => digits.length - index.val)
    (fun (magnitude, index) => index.val ≤ digits.length ∧
      magnitude.val = decimalMagnitude (digits.val.take index.val) ∧
      0 ≤ magnitude.val ∧ magnitude.val < (10 : Int) ^ index.val)
  · rintro ⟨magnitude, index⟩ ⟨inBounds, prefixValue, nonnegative, below⟩
    unfold decimal_loop1.body
    dsimp only
    split
    · rename_i continues
      have inside : index.val < digits.length := by scalar_tac
      have powerBound : (10 : Int) ^ (index.val + 1) ≤ 10 ^ 20 := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : index.val + 1 ≤ 20)
      rw [Int.pow_succ] at powerBound
      have ten : (10#i128 : I128).val = 10 := by scalar_tac
      apply spec_bind (I128.mul_spec (x := magnitude) (y := 10#i128)
        (by rw [I128.min_eq, ten]; omega) (by rw [I128.max_eq, ten]; omega))
      intro scaled scaledVal
      apply spec_bind (Slice.index_usize_spec digits index inside)
      intro byte read
      obtain ⟨lower, upper⟩ : 48 ≤ byte.val ∧ byte.val < 58 := by
        apply valid
        rw [read]
        exact List.getElem_mem _
      apply spec_bind (U8.sub_spec (x := byte) (y := 48#u8) (by scalar_tac))
      intro digit ⟨digitVal, _⟩
      change digit.val = byte.val - 48 at digitVal
      apply spec_bind (UScalar.hcast_inBounds_spec .I128 digit (by
        rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
        omega))
      intro wide wideVal
      have decoded : wide.val = (byte.val : Int) - 48 := by omega
      rw [ten] at scaledVal
      apply spec_bind (I128.add_spec (x := scaled) (y := wide)
        (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
      intro next nextVal
      apply spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      intro advanced advancedVal
      change advanced.val = index.val + 1 at advancedVal
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_, by omega, ?_⟩, by omega⟩
      · rw [advancedVal, List.take_succ_eq_append_getElem inside, ← read, magnitude_append, nextVal,
          scaledVal, prefixValue, decoded]
      · rw [advancedVal, Int.pow_succ]
        omega
    · rename_i exhausted
      have atEnd : index.val = digits.length := by scalar_tac
      simp only [spec_ok]
      refine ⟨?_, nonnegative⟩
      rw [prefixValue, atEnd]
      exact congrArg decimalMagnitude (List.take_length)
  · have zeroIndex : (0#usize : Usize).val = 0 := by scalar_tac
    have zeroMagnitude : (0#i128 : I128).val = 0 := by scalar_tac
    simp [zeroIndex, zeroMagnitude, decimalMagnitude]

private theorem scan_decimal_validity (digits : Slice U8) :
    decimal_loop0 digits 0#usize ⦃ stop =>
      stop = Slice.len digits ↔ ∀ byte ∈ digits.val, DecimalDigit byte ⦄ := by
  let invalid := fun byte : U8 => decide (¬ DecimalDigit byte)
  let offset := digits.val.findIdx invalid
  have within : offset ≤ digits.val.length := List.findIdx_le_length
  have lengthFits : digits.val.length < 2 ^ UScalarTy.Usize.numBits := by
    simpa only [Slice.len_val] using (Slice.len digits).hmax
  have fits := Nat.lt_of_le_of_lt within lengthFits
  let last : Usize := UScalar.ofNatCore offset fits
  have exactIndex : last.val = offset := rfl
  apply spec_mono (extracted_scan_decimal_digits digits 0#usize last
    ⟨by scalar_tac, by rw [exactIndex]; exact within⟩ ?_ ?_)
  · rintro stop rfl
    have complete : last = Slice.len digits ↔ offset = digits.length := by
      rw [UScalar.eq_equiv, exactIndex, Slice.len_val]
    rw [complete, List.findIdx_eq_length]
    simp [invalid]
  · intro index _ earlier
    rw [exactIndex] at earlier
    have inside : index < digits.val.length := by omega
    refine ⟨digits.val[index], List.getElem?_eq_getElem inside, ?_⟩
    simpa [invalid] using List.not_of_lt_findIdx earlier
  · intro stops
    rw [exactIndex] at stops
    have inside : offset < digits.val.length := stops
    refine ⟨digits.val[offset], by rw [exactIndex]; exact List.getElem?_eq_getElem inside, ?_⟩
    have fails : invalid digits.val[offset] = true := List.findIdx_getElem
    simpa [invalid] using fails

abbrev DecimalAnswer := core.result.Result I128 ScalarError

def mappedDecimalAnswer : DecimalAnswer → Except ScalarError Int
  | .Ok value => .ok value.val
  | .Err error => .error error

private def signedDecimalMagnitude (negative : Bool) (magnitude : Int) : Int :=
  if negative then -magnitude else magnitude

private def decimalInRange (minimum maximum value : Int) : Except ScalarError Int :=
  if value < minimum ∨ maximum < value then .error .Capacity else .ok value

private def readDecimalDigitsModel (negative : Bool) (digits : List U8) (minimum maximum : Int) :
    Except ScalarError Int :=
  if ¬ ∀ byte ∈ digits, DecimalDigit byte then .error .InvalidWire
  else if 20 < digits.length then .error .Capacity
  else decimalInRange minimum maximum (signedDecimalMagnitude negative (decimalMagnitude digits))

private def narrowDecimal (negative : Bool) (magnitude minimum maximum : I128) :
    Result DecimalAnswer := do
  let value ← if negative then -. magnitude else .ok magnitude
  if value < minimum then .ok (.Err .Capacity)
  else if value > maximum then .ok (.Err .Capacity)
  else .ok (.Ok value)

private def readDecimalDigits (negative : Bool) (digits : Slice U8) (minimum maximum : I128) :
    Result DecimalAnswer := do
  let stop ← decimal_loop0 digits 0#usize
  if stop != Slice.len digits then .ok (.Err .InvalidWire)
  else if Slice.len digits > 20#usize then .ok (.Err .Capacity)
  else
    let magnitude ← decimal_loop1 digits 0#i128 0#usize
    narrowDecimal negative magnitude minimum maximum

private theorem decimal_sign (negative : Bool) (magnitude : I128) (nonnegative : 0 ≤ magnitude.val) :
    (if negative then -. magnitude else .ok magnitude) ⦃ value =>
      value.val = signedDecimalMagnitude negative magnitude.val ⦄ := by
  cases negative with
  | false => simp [spec_ok, signedDecimalMagnitude]
  | true =>
    simp only [ite_true]
    have safe : magnitude.val ≠ IScalar.min .I128 := by
      rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq]
      omega
    apply spec_mono (HNeg.hNeg.step magnitude safe)
    intro value negated
    simpa [signedDecimalMagnitude] using negated

private theorem narrowDecimal_spec (negative : Bool) (magnitude minimum maximum : I128)
    (nonnegative : 0 ≤ magnitude.val) :
    narrowDecimal negative magnitude minimum maximum ⦃ result =>
      mappedDecimalAnswer result = decimalInRange minimum.val maximum.val
        (signedDecimalMagnitude negative magnitude.val) ⦄ := by
  unfold narrowDecimal
  apply spec_bind (decimal_sign negative magnitude nonnegative)
  intro value exactValue
  rw [← exactValue]
  change (if value < minimum then _ else _) ⦃ result =>
    mappedDecimalAnswer result = decimalInRange minimum.val maximum.val value.val ⦄
  simp only [IScalar.lt_equiv]
  by_cases below : value.val < minimum.val
  · simp [below, spec_ok, mappedDecimalAnswer, decimalInRange]
  · by_cases above : maximum.val < value.val
    · simp [below, above, spec_ok, mappedDecimalAnswer, decimalInRange]
    · simp [below, above, spec_ok, mappedDecimalAnswer, decimalInRange]

private theorem readDecimalDigits_spec (negative : Bool) (digits : Slice U8) (minimum maximum : I128) :
    readDecimalDigits negative digits minimum maximum ⦃ result =>
      mappedDecimalAnswer result = readDecimalDigitsModel negative digits.val minimum.val maximum.val ⦄ := by
  unfold readDecimalDigits readDecimalDigitsModel
  apply spec_bind (scan_decimal_validity digits)
  intro stop complete
  by_cases valid : ∀ byte ∈ digits.val, DecimalDigit byte
  · rw [complete.mpr valid, ite_eq_right (not_not_intro valid)]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    have lengthCheck : 20#usize < Slice.len digits ↔ 20 < digits.length := by
      rw [UScalar.lt_equiv, Slice.len_val]
      rfl
    by_cases long : 20 < digits.length
    · rw [ite_eq_left (lengthCheck.mpr long)]
      have longBytes : 20 < digits.val.length := long
      simp [longBytes, spec_ok, mappedDecimalAnswer]
    · rw [ite_eq_right (lengthCheck.not.mpr long)]
      have notLong : ¬20 < digits.val.length := long
      rw [ite_eq_right notLong]
      apply spec_bind (extracted_accumulate_decimal digits (Nat.ge_of_not_lt long) valid)
      intro magnitude ⟨exactMagnitude, nonnegative⟩
      rw [← exactMagnitude]
      exact narrowDecimal_spec negative magnitude minimum maximum nonnegative
  · rw [ite_eq_left (bne_iff_ne.mpr (complete.not.mpr valid))]
    simp [valid, spec_ok, mappedDecimalAnswer]

private def readDecimalBody (negative : Bool) (digits : Slice U8) (minimum maximum : I128) :
    Result DecimalAnswer := do
  let empty ← core.slice.Slice.is_empty digits
  if empty then .ok (.Err .InvalidWire)
  else
    let first ← Slice.index_usize digits 0#usize
    if first = 48#u8 then
      if negative then .ok (.Err .InvalidWire)
      else if Slice.len digits != 1#usize then .ok (.Err .InvalidWire)
      else readDecimalDigits negative digits minimum maximum
    else readDecimalDigits negative digits minimum maximum

private def readDecimalBodyModel (negative : Bool) (digits : List U8) (minimum maximum : Int) :
    Except ScalarError Int :=
  if digits = [] ∨ (digits.head? = some 48#u8 ∧ (negative = true ∨ digits.length ≠ 1))
  then .error .InvalidWire
  else readDecimalDigitsModel negative digits minimum maximum

private theorem readDecimalBody_spec (negative : Bool) (digits : Slice U8) (minimum maximum : I128) :
    readDecimalBody negative digits minimum maximum ⦃ result =>
      mappedDecimalAnswer result = readDecimalBodyModel negative digits.val minimum.val maximum.val ⦄ := by
  unfold readDecimalBody readDecimalBodyModel core.slice.Slice.is_empty
  simp only [Std.bind_ok, decide_eq_true_eq]
  by_cases empty : digits.val = []
  · have noDigits : digits.length = 0 := by simp [empty, Slice.length]
    rw [ite_eq_left noDigits]
    simp [empty, spec_ok, mappedDecimalAnswer]
  · have hasDigits : (0#usize : Usize).val < digits.length := by
      have nonzero : 0 < digits.val.length := List.length_pos_iff.mpr empty
      scalar_tac
    rw [ite_eq_right (by scalar_tac : digits.length ≠ 0)]
    apply spec_bind (Slice.index_usize_spec digits 0#usize hasDigits)
    intro first lookup
    have head : digits.val.head? = some first := by
      have found : digits.val[(0#usize : Usize).val]? = some first := by
        rw [List.getElem?_eq_getElem hasDigits, ← lookup]
      have index : (0#usize : Usize).val = 0 := by scalar_tac
      simpa only [List.head?_eq_getElem?, index] using found
    by_cases zero : first = 48#u8
    · rw [ite_eq_left zero]
      rw [zero] at head
      cases negative with
      | true => simp [empty, head, spec_ok, mappedDecimalAnswer]
      | false =>
        have lengthEq : Slice.len digits = 1#usize ↔ digits.val.length = 1 := by
          rw [UScalar.eq_equiv, Slice.len_val]
          rfl
        by_cases singleton : digits.val.length = 1
        · simp only [Bool.false_eq_true, ite_false, lengthEq.mpr singleton, bne_self_eq_false]
          simpa [empty, head, singleton] using readDecimalDigits_spec false digits minimum maximum
        · have tooLong : (Slice.len digits != 1#usize) = true := by simpa using lengthEq.not.mpr singleton
          simp [tooLong, empty, head, singleton, spec_ok, mappedDecimalAnswer]
    · rw [ite_eq_right zero]
      simpa [empty, head, zero] using readDecimalDigits_spec negative digits minimum maximum

private def decimalHasSign (field : Slice U8) (minimum : I128) : Result Bool :=
  if minimum < 0#i128 then do
    let empty ← core.slice.Slice.is_empty field
    if empty then .ok false
    else
      let first ← Slice.index_usize field 0#usize
      .ok (first = 45#u8)
  else .ok false

private def decimalAfterSign (field : Slice U8) (negative : Bool) : Result (Slice U8) :=
  if negative then core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := 1#usize } field
  else .ok field

private theorem decimal_rewrite (field : Slice U8) (minimum maximum : I128) :
    decimal (some field) minimum maximum = (do
      let negative ← decimalHasSign field minimum
      let digits ← decimalAfterSign field negative
      readDecimalBody negative digits minimum maximum) := by
  simp only [decimal, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_ok, decimalHasSign]
  rfl

private def decimalSignModel (field : List U8) (minimum : Int) : Bool :=
  decide (minimum < 0 ∧ field.head? = some 45#u8)

private theorem decimalHasSign_spec (field : Slice U8) (minimum : I128) :
    decimalHasSign field minimum ⦃ negative =>
      negative = decimalSignModel field.val minimum.val ⦄ := by
  unfold decimalHasSign decimalSignModel
  have zero : (0#i128 : I128).val = 0 := by scalar_tac
  have signTest : minimum < 0#i128 ↔ minimum.val < 0 := by simp only [IScalar.lt_equiv, zero]
  by_cases allowsNegative : minimum.val < 0
  · rw [ite_eq_left (signTest.mpr allowsNegative)]
    simp only [core.slice.Slice.is_empty, Std.bind_ok, decide_eq_true_eq, allowsNegative, true_and]
    by_cases empty : field.val = []
    · simp [empty, spec_ok]
    · have hasBytes : (0#usize : Usize).val < field.length := by
        have nonzero : 0 < field.val.length := List.length_pos_iff.mpr empty
        scalar_tac
      rw [ite_eq_right (by scalar_tac : field.length ≠ 0)]
      apply spec_bind (Slice.index_usize_spec field 0#usize hasBytes)
      intro first lookup
      have head : field.val.head? = some first := by
        have found : field.val[(0#usize : Usize).val]? = some first := by
          rw [List.getElem?_eq_getElem hasBytes, ← lookup]
        have index : (0#usize : Usize).val = 0 := by scalar_tac
        simpa only [List.head?_eq_getElem?, index] using found
      simp [head, spec_ok]
  · rw [ite_eq_right (signTest.not.mpr allowsNegative)]
    simp [allowsNegative, spec_ok]

private def stripDecimalSign (field : List U8) (negative : Bool) : List U8 :=
  if negative then field.drop 1 else field

private theorem decimalAfterSign_spec (field : Slice U8) (minimum : I128) :
    decimalAfterSign field (decimalSignModel field.val minimum.val) ⦃ digits =>
      digits.val = stripDecimalSign field.val (decimalSignModel field.val minimum.val) ⦄ := by
  unfold decimalAfterSign stripDecimalSign
  cases negative : decimalSignModel field.val minimum.val with
  | false => simp [spec_ok]
  | true =>
    simp only [ite_true]
    have startsWithMinus : field.val.head? = some 45#u8 :=
      (of_decide_eq_true negative).2
    have hasBytes : 1 ≤ field.length := by
      have nonempty : field.val ≠ [] := by
        intro empty
        simp [empty] at startsWithMinus
      exact List.length_pos_iff.mpr nonempty
    apply spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      { start := 1#usize } field (by scalar_tac))
    intro digits dropped
    exact dropped.1

def rustDecimalModel (field : Option (List U8)) (minimum maximum : Int) : Except ScalarError Int :=
  match field with
  | none => .error .InvalidWire
  | some bytes =>
    let negative := decimalSignModel bytes minimum
    readDecimalBodyModel negative (stripDecimalSign bytes negative) minimum maximum

/-- The actual Rust reader returns the exact signed decimal in range, or the
spelling/word-capacity error selected by the byte grammar. -/
theorem extracted_decimal_matches_model (field : Option (Slice U8)) (minimum maximum : I128) :
    decimal field minimum maximum ⦃ result =>
      mappedDecimalAnswer result = rustDecimalModel (field.map Slice.val) minimum.val maximum.val ⦄ := by
  cases field with
  | none =>
    simp [decimal, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok,
      rustDecimalModel, mappedDecimalAnswer]
  | some field =>
    rw [decimal_rewrite]
    apply spec_bind (decimalHasSign_spec field minimum)
    rintro negative rfl
    apply spec_bind (decimalAfterSign_spec field minimum)
    intro digits read
    simpa only [rustDecimalModel, Option.map_some, read] using
      readDecimalBody_spec (decimalSignModel field.val minimum.val) digits minimum maximum

/-- The canonical zero field is accepted for a nonnegative destination range. -/
theorem extracted_decimal_zero (field : Slice U8) (bytes : field.val = [48#u8])
    (maximum : I128) (nonnegative : 0 ≤ maximum.val) :
    decimal (some field) 0#i128 maximum = .ok (.Ok 0#i128) := by
  have accepted : rustDecimalModel (some field.val) 0 maximum.val = .ok 0 := by
    have isDigit : DecimalDigit 48#u8 := by decide
    have zero : (48#u8 : U8).val = 48 := by decide
    simp [rustDecimalModel, bytes, decimalSignModel, stripDecimalSign, readDecimalBodyModel,
      readDecimalDigitsModel, isDigit, decimalMagnitude, signedDecimalMagnitude, decimalInRange,
      zero, Int.not_lt_of_ge nonnegative]
  have proof := extracted_decimal_matches_model (some field) 0#i128 maximum
  change decimal (some field) 0#i128 maximum ⦃ result => mappedDecimalAnswer result =
    rustDecimalModel (some field.val) 0 maximum.val ⦄ at proof
  rw [accepted] at proof
  have exactZero : ∀ result : DecimalAnswer, mappedDecimalAnswer result = .ok 0 → result = .Ok 0#i128 := by
    intro result read
    cases result with
    | Err error => contradiction
    | Ok value =>
      have zero : value.val = 0 := Except.ok.inj read
      have equality : value = 0#i128 := (IScalar.eq_equiv _ _).mpr zero
      rw [equality]
  have result := spec_mono proof exactZero
  cases resultEq : decimal (some field) 0#i128 maximum <;> simp_all

/-- Every successful field value lies in its destination range. -/
theorem rustDecimalModel_inRange {field : Option (List U8)} {minimum maximum value : Int}
    (read : rustDecimalModel field minimum maximum = .ok value) :
    minimum ≤ value ∧ value ≤ maximum := by
  cases field with
  | none => simp [rustDecimalModel] at read
  | some bytes =>
    simp only [rustDecimalModel, readDecimalBodyModel, readDecimalDigitsModel, decimalInRange] at read
    split at read
    · cases read
    · split at read
      · cases read
      · split at read
        · cases read
        · split at read
          · cases read
          · rename_i within
            cases read
            omega

def wireByte (value : Nat) : U8 :=
  UScalar.ofNatCore (value % 256) (Nat.mod_lt _ (by decide))

theorem wire_byte_val (value : Nat) (fits : value < 256) :
    (wireByte value).val = value := by
  simp only [wireByte, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt fits]

private def byteChar (byte : U8) : Char :=
  let valid : Char.isValidCharNat byte.val := .inl (Nat.lt_trans (show byte.val < 256 from byte.hmax) (by decide))
  ⟨UInt32.ofNatLT byte.val (Char.isValidUInt32 _ valid), Char.isValidChar_of_isValidCharNat _ valid⟩

private theorem byte_char_val (byte : U8) : (byteChar byte).toNat = byte.val := by
  simp only [byteChar, ← Char.toNat_val, UInt32.toNat_ofNatLT]

private theorem byte_char_injective : Function.Injective byteChar := by
  intro a b equal
  apply (UScalar.eq_equiv _ _).mpr
  have values := congrArg Char.toNat equal
  rwa [byte_char_val, byte_char_val] at values

private theorem byte_char_digit (byte : U8) :
    (byteChar byte).isDigit = true ↔ DecimalDigit byte := by
  rw [Char.isDigit_iff_toNat, byte_char_val]
  change (48 ≤ byte.val ∧ byte.val ≤ 57) ↔ (48 ≤ byte.val ∧ byte.val < 58)
  omega

private theorem fold_chars (digits : List U8) (start : Nat)
    (valid : ∀ byte ∈ digits, DecimalDigit byte) :
    digits.foldl (fun sum byte => sum * 10 + ((byte.val : Int) - 48)) (start : Int) =
      (Nat.ofDigitChars 10 (digits.map byteChar) start : Int) := by
  induction digits generalizing start with
  | nil => simp [Nat.ofDigitChars_nil]
  | cons byte rest ih =>
    have lower : 48 ≤ byte.val := (valid byte (by simp)).1
    have converted :
        ((start : Int) * 10 + ((byte.val : Int) - 48)) =
          ((10 * start + (byte.val - 48) : Nat) : Int) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub lower]
      simp [Int.mul_comm]
    rw [List.foldl_cons, List.map_cons, Nat.ofDigitChars_cons, byte_char_val, converted]
    exact ih _ (fun other member => valid other (List.mem_cons_of_mem byte member))

private theorem decimal_magnitude_chars (digits : List U8)
    (valid : ∀ byte ∈ digits, DecimalDigit byte) :
    decimalMagnitude digits = (Nat.ofDigitChars 10 (digits.map byteChar) 0 : Int) :=
  fold_chars digits 0 valid

def naturalWireDigits (magnitude : Nat) : List U8 :=
  (Nat.toDigits 10 magnitude).map (wireByte ∘ Char.toNat)

private theorem digit_ascii (digit : Char) (valid : digit.isDigit = true) :
    digit.toNat < 256 := by
  have bound := (Char.isDigit_iff_toNat.mp valid).2
  change digit.toNat ≤ 57 at bound
  omega

private theorem natural_digits_chars (magnitude : Nat) :
    (naturalWireDigits magnitude).map byteChar = Nat.toDigits 10 magnitude := by
  unfold naturalWireDigits
  rw [List.map_map]
  trans (Nat.toDigits 10 magnitude).map id
  swap
  · simp
  apply List.map_congr_left
  intro digit member
  have valid := (QleisliKernel.RInfScalar.WireDecimal.decimal_print_canonical magnitude).valid digit member
  apply Char.toNat_inj.mp
  simp only [Function.comp_def, id, byte_char_val, wire_byte_val _ (digit_ascii digit valid)]

private theorem natural_digits_valid (magnitude : Nat) :
    ∀ byte ∈ naturalWireDigits magnitude, DecimalDigit byte := by
  intro byte member
  apply (byte_char_digit byte).mp
  apply (QleisliKernel.RInfScalar.WireDecimal.decimal_print_canonical magnitude).valid
  rw [← natural_digits_chars magnitude]
  exact List.mem_map_of_mem member

private theorem natural_digits_magnitude (magnitude : Nat) :
    decimalMagnitude (naturalWireDigits magnitude) = (magnitude : Int) := by
  rw [decimal_magnitude_chars _ (natural_digits_valid magnitude),
    natural_digits_chars magnitude, Nat.ofDigitChars_ten_toDigits]

private theorem natural_digits_zero (magnitude : Nat)
    (leading : (naturalWireDigits magnitude).head? = some 48#u8) : magnitude = 0 := by
  have leadingChar := congrArg (Option.map byteChar) leading
  rw [← List.head?_map, natural_digits_chars magnitude] at leadingChar
  have zeroChar : byteChar 48#u8 = '0' := by
    apply Char.toNat_inj.mp
    rw [byte_char_val]
    decide
  rw [Option.map_some, zeroChar] at leadingChar
  have justZero := (QleisliKernel.RInfScalar.WireDecimal.decimal_print_canonical magnitude).leadingZero leadingChar
  have evaluated := congrArg (fun digits => Nat.ofDigitChars 10 digits 0) justZero
  rwa [Nat.ofDigitChars_ten_toDigits] at evaluated

private theorem natural_digits_read (negative : Bool) (magnitude : Nat) (minimum maximum : Int)
    (positive : negative = true → 0 < magnitude) (fits : magnitude < 10 ^ 20)
    (range : minimum ≤ signedDecimalMagnitude negative magnitude ∧
      signedDecimalMagnitude negative magnitude ≤ maximum) :
    readDecimalBodyModel negative (naturalWireDigits magnitude) minimum maximum =
      .ok (signedDecimalMagnitude negative magnitude) := by
  have nonempty : naturalWireDigits magnitude ≠ [] := by
    intro empty
    have digits := natural_digits_chars magnitude
    rw [empty, List.map_nil] at digits
    exact Nat.toDigits_ne_nil digits.symm
  have spelling : ¬ (naturalWireDigits magnitude = [] ∨
      (naturalWireDigits magnitude).head? = some 48#u8 ∧ (negative = true ∨
        (naturalWireDigits magnitude).length ≠ 1)) := by
    rintro (empty | ⟨head, format⟩)
    · exact nonempty empty
    · have zero := natural_digits_zero magnitude head
      rcases format with includesSign | extra
      · exact Nat.ne_of_gt (positive includesSign) zero
      · apply extra
        simp [naturalWireDigits, zero, Nat.toDigits_zero]
  have width : (naturalWireDigits magnitude).length ≤ 20 := by
    rw [naturalWireDigits, List.length_map]
    exact (Nat.length_toDigits_le_iff (by decide : 1 < 10) (by decide : 0 < 20)).mpr fits
  unfold readDecimalBodyModel readDecimalDigitsModel
  rw [ite_eq_right spelling, ite_eq_right (not_not_intro (natural_digits_valid magnitude)),
    ite_eq_right (Nat.not_lt_of_ge width), natural_digits_magnitude, decimalInRange]
  exact ite_eq_right (by omega)

def decimalWireBytes (value : Int) : List U8 :=
  (if value < 0 then [45#u8] else []) ++ naturalWireDigits value.natAbs

/-- Compare the decimal field's byte values with the encoder's digit list. -/
theorem decimal_wire_values (value : Int) :
    (decimalWireBytes value).map (fun byte => byte.val) =
      (if value < 0 then [45] else []) ++ (Nat.toDigits 10 value.natAbs).map Char.toNat := by
  have digitValues (magnitude : Nat) :
      (naturalWireDigits magnitude).map (fun byte => byte.val) =
        (Nat.toDigits 10 magnitude).map Char.toNat := by
    rw [naturalWireDigits, List.map_map]
    apply List.map_congr_left
    intro digit member
    have canonical := QleisliKernel.RInfScalar.WireDecimal.decimal_print_canonical magnitude
    exact wire_byte_val digit.toNat (digit_ascii digit (canonical.valid digit member))
  unfold decimalWireBytes
  rw [List.map_append, digitValues]
  split <;> rfl

/-- The Rust decimal model reads every canonically printed signed or
unsigned field in range and within the decimal-width limit. -/
theorem rust_decimal_reads_printed (value minimum maximum : Int)
    (inRange : minimum ≤ value ∧ value ≤ maximum) (fits : value.natAbs < 10 ^ 20) :
    rustDecimalModel (some (decimalWireBytes value)) minimum maximum = .ok value := by
  cases value with
  | ofNat magnitude =>
    have positive : ¬ (magnitude : Int) < 0 := by omega
    have noMinus : (naturalWireDigits magnitude).head? ≠ some 45#u8 := by
      intro head
      have invalid := natural_digits_valid magnitude 45#u8 (List.mem_of_head? head)
      have lower : 48 ≤ (45#u8 : U8).val := invalid.1
      have value : (45#u8 : U8).val = 45 := by decide
      omega
    have read := natural_digits_read false magnitude minimum maximum (by simp) fits inRange
    simpa [rustDecimalModel, decimalWireBytes, decimalSignModel, stripDecimalSign,
      signedDecimalMagnitude, positive, noMinus] using read
  | negSucc predecessor =>
    have negative : Int.negSucc predecessor < 0 := by omega
    have allowed : minimum < 0 := by omega
    have magnitude : (Int.negSucc predecessor).natAbs = predecessor + 1 := rfl
    have value : signedDecimalMagnitude true (predecessor + 1 : Nat) = Int.negSucc predecessor := rfl
    have read := natural_digits_read true (predecessor + 1) minimum maximum (by omega)
      (by simpa only [magnitude] using fits) (by rw [value]; exact inRange)
    rw [value] at read
    simpa [rustDecimalModel, decimalWireBytes, decimalSignModel, stripDecimalSign,
      negative, allowed, magnitude] using read

theorem decimal_wire_excludes (value : Int) (separator : U8) (outside : separator.val < 45) :
    separator ∉ decimalWireBytes value := by
  have notDigit : separator ∉ naturalWireDigits value.natAbs := by
    intro member
    have digit := natural_digits_valid _ _ member
    change 48 ≤ separator.val ∧ separator.val < 58 at digit
    omega
  unfold decimalWireBytes
  split
  · simp only [List.cons_append, List.nil_append, List.mem_cons]
    rintro (equal | member)
    · have same : separator.val = 45 := congrArg (fun byte : U8 => byte.val) equal
      omega
    · exact notDigit member
  · simpa only [List.nil_append] using notDigit

private theorem byte_char_zero : byteChar 48#u8 = '0' := by
  apply Char.toNat_inj.mp
  rw [byte_char_val]
  decide

private theorem zero_wire_digits : naturalWireDigits 0 = [48#u8] := by
  rw [naturalWireDigits, Nat.toDigits_zero]
  rfl

private theorem canonical_digits_of_read (digits : List U8)
    (valid : ∀ byte ∈ digits, DecimalDigit byte)
    (nonempty : digits ≠ [])
    (noPadding : digits.head? = some 48#u8 → digits.length = 1) :
    QleisliKernel.RInfScalar.WireDecimal.CanonicalDecimal (digits.map byteChar) := by
  refine ⟨?_, ?_, ?_⟩
  · intro empty
    exact nonempty (List.map_eq_nil_iff.mp empty)
  · intro digit member
    obtain ⟨byte, inDigits, rfl⟩ := List.mem_map.mp member
    exact (byte_char_digit byte).mpr (valid byte inDigits)
  · intro leading
    cases digits with
    | nil => contradiction
    | cons first tail =>
      have zeroChar : byteChar first = '0' := by simpa using leading
      have zeroByte : first = 48#u8 := byte_char_injective (zeroChar.trans byte_char_zero.symm)
      have singleton : (first :: tail).length = 1 := noPadding (congrArg some zeroByte)
      have emptyTail : tail = [] := by
        apply List.length_eq_zero_iff.mp
        rw [List.length_cons] at singleton
        omega
      rw [zeroByte, emptyTail, List.map_cons, List.map_nil, byte_char_zero]

private theorem decimal_body_reprints (digits : List U8) (negative : Bool)
    (minimum maximum value : Int)
    (read : readDecimalBodyModel negative digits minimum maximum = .ok value) :
    ∃ magnitude : Nat, digits = naturalWireDigits magnitude ∧
      (negative = true → 0 < magnitude) ∧ magnitude < 10 ^ 20 ∧
      value = signedDecimalMagnitude negative magnitude := by
  unfold readDecimalBodyModel at read
  split at read
  · cases read
  rename_i goodHead
  unfold readDecimalDigitsModel at read
  split at read
  · cases read
  rename_i digitCheck
  split at read
  · cases read
  rename_i widthCheck
  have valid : ∀ byte ∈ digits, DecimalDigit byte := Classical.not_not.mp digitCheck
  have canonical := canonical_digits_of_read digits valid
    (fun empty => goodHead (.inl empty))
    (fun zero => Classical.not_not.mp (fun otherLength => goodHead (.inr ⟨zero, .inr otherLength⟩)))
  let magnitude := Nat.ofDigitChars 10 (digits.map byteChar) 0
  have parsed := QleisliKernel.RInfScalar.WireDecimal.decimal_digits_roundtrip _ canonical
  have reconstructed : digits = naturalWireDigits magnitude := by
    apply (List.map_injective_iff (f := byteChar)).mpr byte_char_injective
    rw [natural_digits_chars magnitude]
    exact parsed.symm
  have signAllows (minus : negative = true) : 0 < magnitude := by
    apply Nat.pos_of_ne_zero
    intro zero
    apply goodHead
    refine .inr ⟨?_, .inl minus⟩
    rw [reconstructed, zero, zero_wire_digits]
    rfl
  have magnitudeFits : magnitude < 10 ^ 20 := by
    have width := Nat.le_of_not_gt widthCheck
    rw [reconstructed, naturalWireDigits, List.length_map] at width
    exact (Nat.length_toDigits_le_iff (by decide : 1 < 10) (by decide : 0 < 20)).mp width
  have correctValue : value = signedDecimalMagnitude negative magnitude := by
    rw [decimal_magnitude_chars digits valid] at read
    unfold decimalInRange at read
    split at read
    · cases read
    · exact (Except.ok.inj read).symm
  exact ⟨magnitude, reconstructed, signAllows, magnitudeFits, correctValue⟩

/-- A successful Rust decimal field has exactly one spelling, with the
signed value and width allowed by the destination. -/
theorem rust_decimal_eq_ok_iff (field : Option (List U8)) (minimum maximum value : Int) :
    rustDecimalModel field minimum maximum = .ok value ↔
      field = some (decimalWireBytes value) ∧ minimum ≤ value ∧ value ≤ maximum ∧
        value.natAbs < 10 ^ 20 := by
  constructor
  · intro read
    obtain ⟨lower, upper⟩ := rustDecimalModel_inRange read
    cases field with
    | none => cases read
    | some bytes =>
      let negative := decimalSignModel bytes minimum
      change readDecimalBodyModel negative (stripDecimalSign bytes negative) minimum maximum =
          .ok value at read
      obtain ⟨magnitude, reprinted, signAllows, fits, parsed⟩ :=
        decimal_body_reprints _ _ _ _ _ read
      cases hasSign : negative with
      | false =>
        have same : value = (magnitude : Int) := by
          simpa only [hasSign, signedDecimalMagnitude, Bool.false_eq_true, ite_false] using parsed
        have bytesEq : bytes = naturalWireDigits magnitude := by
          simpa only [stripDecimalSign, hasSign, Bool.false_eq_true, ite_false] using reprinted
        have noMinus : ¬ value < 0 := by omega
        have natural : value.natAbs = magnitude := by rw [same]; rfl
        rw [decimalWireBytes, ite_eq_right noMinus, List.nil_append, natural, ← bytesEq]
        exact ⟨rfl, lower, upper, natural.symm ▸ fits⟩
      | true =>
        have same : value = -(magnitude : Int) := by
          simpa only [hasSign, signedDecimalMagnitude, ite_true] using parsed
        have positive := signAllows hasSign
        have isMinus : value < 0 := by omega
        have natural : value.natAbs = magnitude := by rw [same, Int.natAbs_neg]; rfl
        have bytesEq : bytes.drop 1 = naturalWireDigits magnitude := by
          simpa only [stripDecimalSign, hasSign, ite_true] using reprinted
        have leading : bytes.head? = some 45#u8 := (of_decide_eq_true hasSign).2
        have full : bytes = 45#u8 :: naturalWireDigits magnitude := by
          cases bytes with
          | nil => contradiction
          | cons first tail =>
            have firstMinus : first = 45#u8 := Option.some.inj leading
            exact congrArg₂ List.cons firstMinus bytesEq
        rw [decimalWireBytes, ite_eq_left isMinus, natural, full]
        exact ⟨rfl, lower, upper, natural.symm ▸ fits⟩
  · rintro ⟨rfl, lower, upper, magnitudeFits⟩
    exact rust_decimal_reads_printed value minimum maximum ⟨lower, upper⟩ magnitudeFits

#print axioms extracted_scan_decimal_digits
#print axioms extracted_accumulate_decimal
#print axioms extracted_decimal_matches_model
#print axioms extracted_decimal_zero
#print axioms rustDecimalModel_inRange
#print axioms rust_decimal_reads_printed
#print axioms rust_decimal_eq_ok_iff

end RInfScalarResearch
