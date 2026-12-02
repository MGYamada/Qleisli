import ExtractedScalar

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

#print axioms extracted_scan_decimal_digits
#print axioms extracted_accumulate_decimal
#print axioms extracted_decimal_matches_model
#print axioms extracted_decimal_zero
#print axioms rustDecimalModel_inRange

end RInfScalarResearch
