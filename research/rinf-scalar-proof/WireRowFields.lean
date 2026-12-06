import WirePayload
import WireRowValidation
import WireFieldRoundTrip

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

def wireDecimalFieldModel (wire : List U8) (cursor : Nat) (minimum maximum : Int) :
    Except ScalarError (Nat × Int) :=
  let (field, next) := takeWireFieldModel wire cursor 32#u8
  (rustDecimalModel field minimum maximum).map (Prod.mk next)

private def mappedWireDecimalField (cursor : Usize) (value : DecimalAnswer) :
    Except ScalarError (Nat × Int) :=
  (mappedDecimalAnswer value).map (Prod.mk cursor.val)

private theorem wire_decimal_continuation {α : Type} (wire : Slice U8) (cursor : Usize)
    (minimum maximum : I128) (room : wire.length < Usize.max) (resume : Usize → DecimalAnswer → Result α)
    (post : α → Prop)
    (onValue : ∀ next result, mappedWireDecimalField next result =
      wireDecimalFieldModel wire.val cursor.val minimum.val maximum.val → resume next result ⦃ post ⦄) :
    (do
      let (field, next) ← take_field wire cursor 32#u8
      let value ← decimal field minimum maximum
      resume next value) ⦃ post ⦄ := by
  apply spec_bind (extracted_take_wire_field wire cursor 32#u8 room)
  rintro ⟨field, next⟩ found
  change Std.bind (decimal field minimum maximum) (resume next) ⦃ post ⦄
  apply spec_bind (extracted_decimal_matches_model field minimum maximum)
  intro value parsed
  apply onValue next value
  change (field.map Slice.val, next.val) = takeWireFieldModel wire.val cursor.val 32#u8 at found
  simp only [mappedWireDecimalField, wireDecimalFieldModel, ← found, parsed]

private theorem wire_decimal_field_range {wire : List U8} {cursor next : Nat} {minimum maximum value : Int}
    (read : wireDecimalFieldModel wire cursor minimum maximum = .ok (next, value)) :
    minimum ≤ value ∧ value ≤ maximum := by
  unfold wireDecimalFieldModel at read
  cases field : takeWireFieldModel wire cursor 32#u8 with
  | mk decimal cursorNext =>
    rw [field] at read
    cases result : rustDecimalModel decimal minimum maximum with
    | error fault => simp [result, Except.map] at read
    | ok number =>
      have same : number = value := by simpa [result, Except.map] using congrArg (Except.map Prod.snd) read
      exact same ▸ rustDecimalModel_inRange result

private def readUnsignedWord (destination : UScalarTy) (value : Int) : UScalar destination :=
  UScalar.ofNatCore (value.toNat % (2 ^ destination.numBits))
    (Nat.mod_lt _ (Nat.two_pow_pos _))

private def readSignedNumerator (value : Int) : I64 :=
  ⟨BitVec.ofInt 64 value⟩

private theorem checked_unsigned_cast (destination : UScalarTy) (value : I128)
    (nonnegative : 0 ≤ value.val) (fits : value.val ≤ UScalar.max destination) :
    lift (IScalar.hcast destination value) ⦃ word =>
      word = readUnsignedWord destination value.val ⦄ := by
  apply spec_mono (IScalar.hcast_inBounds_spec destination value ⟨nonnegative, fits⟩)
  intro word exactValue
  apply (UScalar.eq_equiv _ _).mpr
  have below : value.val.toNat < 2 ^ destination.numBits := by
    have bound : value.val.toNat ≤ UScalar.max destination := by omega
    rw [UScalar.max] at bound
    have positive : 0 < (2 : Nat) ^ destination.numBits := Nat.two_pow_pos _
    omega
  simp only [readUnsignedWord, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt below]
  omega

private theorem checked_signed_cast (value : I128)
    (fits : -((2 : Int) ^ 63) ≤ value.val ∧ value.val < (2 : Int) ^ 63) :
    lift (IScalar.cast .I64 value) ⦃ word => word = readSignedNumerator value.val ⦄ := by
  have castable : IScalar.min .I64 ≤ value.val ∧ value.val ≤ IScalar.max .I64 := by
    rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq, IScalar.max_IScalarTy_I64_eq, I64.max_eq]
    omega
  apply spec_mono (IScalar.cast_inBounds_spec .I64 value castable)
  intro word exactValue
  apply (IScalar.eq_equiv _ _).mpr
  rw [exactValue]
  change value.val = (BitVec.ofInt 64 value.val).toInt
  rw [BitVec.toInt_ofInt]
  apply (Int.bmod_eq_of_le (by omega) (by omega)).symm

private def runModelWord {α : Type} (field : Except ScalarError (Nat × Int))
    (toWord : Int → α) (resume : Nat → α → Except ScalarError Term) :
    Except ScalarError Term :=
  field.bind fun (next, value) => resume next (toWord value)

private def finishWireTermModel (wire : List U8) (cursor : Nat) (previous : Option Phase)
    (term : Term) : Except ScalarError Term :=
  if cursor ≤ wire.length then .error .InvalidWire
  else mappedWireRow (wireTermCheckModel previous term)

def rustWireRowModel : WireRowModel
  | none, _ => .error .InvalidWire
  | some bytes, previous =>
    runModelWord (wireDecimalFieldModel bytes 0 0 (2 ^ 64 - 1)) (readUnsignedWord .U64)
      (fun phaseExponentAt phaseNumerator =>
        runModelWord (wireDecimalFieldModel bytes phaseExponentAt 0 (2 ^ 32 - 1)) (readUnsignedWord .U32)
          (fun numeratorAt phaseExponent =>
            runModelWord (wireDecimalFieldModel bytes numeratorAt (-(2 ^ 63)) (2 ^ 63 - 1)) readSignedNumerator
              (fun exponentAt numerator =>
                runModelWord (wireDecimalFieldModel bytes exponentAt 0 (2 ^ 32 - 1)) (readUnsignedWord .U32)
                  (fun ending exponent =>
                    finishWireTermModel bytes ending previous
                      ⟨⟨phaseNumerator, phaseExponent⟩, ⟨numerator, exponent⟩⟩))))

private theorem wordFromUnsignedValue (destination : UScalarTy) (word : UScalar destination) :
    readUnsignedWord destination (word.val : Int) = word := by
  apply (UScalar.eq_equiv _ _).mpr
  simp only [readUnsignedWord, UScalar.ofNatCore_val_eq]
  change word.val % (2 ^ destination.numBits) = word.val
  exact Nat.mod_eq_of_lt word.hmax

private theorem wordFromSignedValue (word : I64) : readSignedNumerator word.val = word := by
  apply (IScalar.eq_equiv _ _).mpr
  change (BitVec.ofInt 64 word.val).toInt = word.val
  rw [BitVec.toInt_ofInt]
  have lower : -((2 : Int) ^ 63) ≤ word.val := word.hmin
  have upper : word.val < (2 : Int) ^ 63 := word.hmax
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem decimal_unsigned_limits (bits : Nat) (atMost64 : bits ≤ 64)
    (value : Nat) (fits : value < 2 ^ bits) :
    (0 ≤ (value : Int) ∧ (value : Int) ≤ (2 : Int) ^ bits - 1) ∧
      (value : Int).natAbs < 10 ^ 20 := by
  have limit : (2 : Nat) ^ bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) atMost64
  constructor
  · constructor
    · exact Int.natCast_nonneg _
    · exact Int.le_sub_one_of_lt (by exact_mod_cast fits)
  · simp only [Int.natAbs_natCast]
    omega

private theorem decimal_signed_limits (word : I64) :
    (-((2 : Int) ^ 63) ≤ word.val ∧ word.val ≤ (2 : Int) ^ 63 - 1) ∧
      word.val.natAbs < 10 ^ 20 := by
  have lower : -((2 : Int) ^ 63) ≤ word.val := word.hmin
  have upper : word.val < (2 : Int) ^ 63 := word.hmax
  exact ⟨⟨lower, by omega⟩, by omega⟩

private theorem read_delimited_decimal (consumedBytes suffix : List U8) (value minimum maximum : Int)
    (inRange : minimum ≤ value ∧ value ≤ maximum) (fits : value.natAbs < 10 ^ 20) :
    wireDecimalFieldModel (consumedBytes ++ (decimalWireBytes value ++ 32#u8 :: suffix))
      consumedBytes.length minimum maximum = .ok (consumedBytes.length + (decimalWireBytes value).length + 1, value) := by
  unfold wireDecimalFieldModel
  rw [take_wire_delimited_field _ _ _ _ (decimal_wire_excludes value 32#u8 (by decide))]
  simp only [rust_decimal_reads_printed _ _ _ inRange fits, Except.map]

private theorem read_last_decimal (consumedBytes : List U8) (value minimum maximum : Int)
    (inRange : minimum ≤ value ∧ value ≤ maximum) (fits : value.natAbs < 10 ^ 20) :
    wireDecimalFieldModel (consumedBytes ++ decimalWireBytes value)
      consumedBytes.length minimum maximum = .ok (consumedBytes.length + (decimalWireBytes value).length + 1, value) := by
  unfold wireDecimalFieldModel
  rw [take_wire_last_field _ _ _ (decimal_wire_excludes value 32#u8 (by decide))]
  simp only [rust_decimal_reads_printed _ _ _ inRange fits, Except.map]

/-- A Rust wire row without its line terminator. -/
def printedRustRow (term : Term) : List U8 :=
  decimalWireBytes term.phase.numerator.val ++ 32#u8 ::
  (decimalWireBytes term.phase.exponent.val ++ 32#u8 ::
  (decimalWireBytes term.coefficient.numerator.val ++ 32#u8 ::
    decimalWireBytes term.coefficient.exponent.val))

/-- The byte-level row parser accepts the four printed fields and recovers their typed values. -/
theorem rustWireRowModel_printed (term : Term) (previous : Option Phase)
    (checked : wireTermCheckModel previous term = .Ok term) :
    rustWireRowModel (some (printedRustRow term)) previous = .ok term := by
  let a := decimalWireBytes term.phase.numerator.val
  let b := decimalWireBytes term.phase.exponent.val
  let c := decimalWireBytes term.coefficient.numerator.val
  let d := decimalWireBytes term.coefficient.exponent.val
  let first := a ++ [32#u8]
  let second := first ++ b ++ [32#u8]
  let third := second ++ c ++ [32#u8]
  have aFits := decimal_unsigned_limits 64 (by decide) term.phase.numerator.val term.phase.numerator.hmax
  have bFits := decimal_unsigned_limits 32 (by decide) term.phase.exponent.val term.phase.exponent.hmax
  have cFits := decimal_signed_limits term.coefficient.numerator
  have dFits := decimal_unsigned_limits 32 (by decide) term.coefficient.exponent.val term.coefficient.exponent.hmax
  have readA : wireDecimalFieldModel (printedRustRow term) 0 0 (2 ^ 64 - 1) =
      .ok (first.length, term.phase.numerator.val) := by
    simpa only [printedRustRow, first, a, List.nil_append, List.length_nil, Nat.zero_add,
      List.length_append, List.length_singleton] using
      read_delimited_decimal [] (b ++ 32#u8 :: (c ++ 32#u8 :: d)) _ _ _ aFits.1 aFits.2
  have readB : wireDecimalFieldModel (printedRustRow term) first.length 0 (2 ^ 32 - 1) =
      .ok (second.length, term.phase.exponent.val) := by
    simpa only [printedRustRow, first, second, a, b, c, d, List.append_assoc, List.singleton_append,
      List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      read_delimited_decimal first (c ++ 32#u8 :: d) _ _ _ bFits.1 bFits.2
  have readC : wireDecimalFieldModel (printedRustRow term) second.length (-(2 ^ 63)) (2 ^ 63 - 1) =
      .ok (third.length, term.coefficient.numerator.val) := by
    simpa only [printedRustRow, first, second, third, a, b, c, d, List.append_assoc, List.cons_append,
      List.nil_append, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      read_delimited_decimal second d _ _ _ cFits.1 cFits.2
  have readD : wireDecimalFieldModel (printedRustRow term) third.length 0 (2 ^ 32 - 1) =
      .ok ((printedRustRow term).length + 1, term.coefficient.exponent.val) := by
    simpa only [printedRustRow, first, second, third, a, b, c, d, List.append_assoc, List.cons_append,
      List.nil_append, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      read_last_decimal third _ _ _ dFits.1 dFits.2
  rw [rustWireRowModel]
  simp only [runModelWord, readA, Except.bind, wordFromUnsignedValue, readB, readC, wordFromSignedValue, readD]
  cases term with
  | mk phase coefficient =>
    simp only [finishWireTermModel, Nat.not_succ_le_self, ite_false, checked, mappedWireRow]

private abbrev RowAnswer := core.result.Result Term ScalarError

private def readWireWord {α : Type} (wire : Slice U8) (cursor : Usize)
    (minimum maximum : I128) (cast : I128 → Result α)
    (resume : Usize → α → Result RowAnswer) : Result RowAnswer := do
  let (field, next) ← take_field wire cursor 32#u8
  let value ← decimal field minimum maximum
  let branch ← core.result.Result.Insts.CoreOpsTry.branch value
  match branch with
  | core.ops.control_flow.ControlFlow.Continue number =>
    let word ← cast number
    resume next word
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Term (core.convert.FromSame ScalarError) residual

private theorem read_wire_word {α : Type} (wire : Slice U8) (cursor : Usize)
    (minimum maximum : I128) (room : wire.length < Usize.max)
    (cast : I128 → Result α) (toWord : Int → α)
    (checks : ∀ (value : I128), minimum.val ≤ value.val → value.val ≤ maximum.val →
      cast value ⦃ word => word = toWord value.val ⦄)
    (resume : Usize → α → Result RowAnswer) (continuation : Nat → α → Except ScalarError Term)
    (continues : ∀ next word, resume next word ⦃ answer =>
      mappedWireRow answer = continuation next.val word ⦄) :
    readWireWord wire cursor minimum maximum cast resume ⦃ answer =>
      mappedWireRow answer =
        runModelWord (wireDecimalFieldModel wire.val cursor.val minimum.val maximum.val) toWord continuation ⦄ := by
  unfold readWireWord runModelWord
  apply wire_decimal_continuation wire cursor minimum maximum room
  intro next result exactField
  cases result with
  | Err error =>
    have refused : Except.error error =
        wireDecimalFieldModel wire.val cursor.val minimum.val maximum.val := exactField
    simp [core.result.Result.Insts.CoreOpsTry.branch, spec_ok, mappedWireRow, ← refused, Except.bind,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok value =>
    have accepted : Except.ok (next.val, value.val) =
        wireDecimalFieldModel wire.val cursor.val minimum.val maximum.val := exactField
    obtain ⟨lower, upper⟩ := wire_decimal_field_range accepted.symm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    apply spec_bind (checks value lower upper)
    rintro word rfl
    simpa [← accepted, Except.bind] using continues next (toWord value.val)

private def u64Limit : I128 := UScalar.hcast .I128 core.num.U64.MAX
private def u32Limit : I128 := UScalar.hcast .I128 core.num.U32.MAX
private def i64Lower : I128 := IScalar.cast .I128 core.num.I64.MIN
private def i64Upper : I128 := IScalar.cast .I128 core.num.I64.MAX

private theorem u64_limit_value : u64Limit.val = (2 : Int) ^ 64 - 1 := by
  decide

private theorem u32_limit_value : u32Limit.val = (2 : Int) ^ 32 - 1 := by
  decide

private theorem i64_lower_value : i64Lower.val = -((2 : Int) ^ 63) := by
  decide

private theorem i64_upper_value : i64Upper.val = (2 : Int) ^ 63 - 1 := by
  decide

private theorem zero_i128_value : (0#i128 : I128).val = 0 := by decide

private def finishWireTerm (wire : Slice U8) (cursor : Usize) (previous : Option Phase)
    (term : Term) : Result RowAnswer :=
  if cursor ≤ Slice.len wire then .ok (.Err .InvalidWire)
  else checkRustWireTerm previous term

private theorem finish_wire_term (wire : Slice U8) (cursor : Usize) (previous : Option Phase)
    (term : Term) :
    finishWireTerm wire cursor previous term ⦃ answer =>
      mappedWireRow answer = finishWireTermModel wire.val cursor.val previous term ⦄ := by
  unfold finishWireTerm finishWireTermModel
  have limit : cursor ≤ Slice.len wire ↔ cursor.val ≤ wire.val.length := by
    rw [UScalar.le_equiv, Slice.len_val]
  by_cases extra : cursor.val ≤ wire.val.length
  · rw [ite_eq_left (limit.mpr extra), ite_eq_left extra, spec_ok]
    rfl
  · rw [ite_eq_right (limit.not.mpr extra), ite_eq_right extra]
    apply spec_mono (extracted_check_rust_wire_term previous term)
    intro answer agrees
    rw [agrees]

private def readWireFields (wire : Slice U8) (previous : Option Phase) : Result RowAnswer :=
  readWireWord wire 0#usize 0#i128 u64Limit (fun value => lift (IScalar.hcast .U64 value))
    (fun phaseExponentAt phaseNumerator =>
      readWireWord wire phaseExponentAt 0#i128 u32Limit (fun value => lift (IScalar.hcast .U32 value))
        (fun numeratorAt phaseExponent =>
          readWireWord wire numeratorAt i64Lower i64Upper (fun value => lift (IScalar.cast .I64 value))
            (fun exponentAt numerator =>
              readWireWord wire exponentAt 0#i128 u32Limit (fun value => lift (IScalar.hcast .U32 value))
                (fun ending exponent =>
                  finishWireTerm wire ending previous ⟨⟨phaseNumerator, phaseExponent⟩, ⟨numerator, exponent⟩⟩))))

private theorem read_wire_fields (wire : Slice U8) (previous : Option Phase) (room : wire.length < Usize.max) :
    readWireFields wire previous ⦃ answer => mappedWireRow answer = rustWireRowModel (some wire.val) previous ⦄ := by
  simp only [readWireFields, rustWireRowModel]
  have zeroCursor : (0#usize : Usize).val = 0 := by scalar_tac
  have firstField : wireDecimalFieldModel wire.val 0 0 (2 ^ 64 - 1) =
      wireDecimalFieldModel wire.val (0#usize : Usize).val (0#i128 : I128).val u64Limit.val := by
    rw [zeroCursor, zero_i128_value, u64_limit_value]
  have unsignedField (next : Nat) : wireDecimalFieldModel wire.val next 0 (2 ^ 32 - 1) =
      wireDecimalFieldModel wire.val next (0#i128 : I128).val u32Limit.val := by
    rw [zero_i128_value, u32_limit_value]
  have signedField (next : Nat) : wireDecimalFieldModel wire.val next (-(2 ^ 63)) (2 ^ 63 - 1) =
      wireDecimalFieldModel wire.val next i64Lower.val i64Upper.val := by
    rw [i64_lower_value, i64_upper_value]
  rw [firstField]
  apply read_wire_word (room := room) (toWord := readUnsignedWord .U64)
  · intro value nonnegative bounded
    apply checked_unsigned_cast .U64 value (by simpa only [zero_i128_value] using nonnegative)
    rw [u64_limit_value] at bounded
    rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
    omega
  · intro phaseExponentAt phaseNumerator
    rw [unsignedField phaseExponentAt.val]
    apply read_wire_word (room := room) (toWord := readUnsignedWord .U32)
    · intro value nonnegative bounded
      apply checked_unsigned_cast .U32 value (by simpa only [zero_i128_value] using nonnegative)
      rw [u32_limit_value] at bounded
      rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
      omega
    · intro numeratorAt phaseExponent
      rw [signedField numeratorAt.val]
      apply read_wire_word (room := room) (toWord := readSignedNumerator)
      · intro value lower upper
        apply checked_signed_cast value
        rw [i64_lower_value] at lower
        rw [i64_upper_value] at upper
        omega
      · intro exponentAt numerator
        rw [unsignedField exponentAt.val]
        apply read_wire_word (room := room) (toWord := readUnsignedWord .U32)
        · intro value nonnegative bounded
          apply checked_unsigned_cast .U32 value (by simpa only [zero_i128_value] using nonnegative)
          rw [u32_limit_value] at bounded
          rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
          omega
        · intro ending exponent
          exact finish_wire_term wire ending previous _

/-- The actual row parser agrees with the four-field model, including typed
capacity, canonical phase and coefficient rules, ordering and extra fields. -/
theorem extracted_wire_row_correct : wireRowModelCorrect rustWireRowModel := by
  intro field previous room
  cases field with
  | none =>
    simp [parse_wire_term, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      spec_ok, mappedWireRow, rustWireRowModel]
  | some wire =>
    change wire.length < Usize.max at room
    have source : parse_wire_term (some wire) previous = readWireFields wire previous := by
      simp [parse_wire_term, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        readWireFields, readWireWord, u64Limit, u32Limit, i64Lower, i64Upper, finishWireTerm,
        checkRustWireTerm, lift]
      rfl
    rw [source]
    exact read_wire_fields wire previous room

/-- The actual Rust decoder follows its complete wire model. -/
theorem extracted_rust_wire_decode (wire : Slice U8) :
    decode_wire wire ⦃ answer =>
      mappedRustScalar answer = rustWireDecodeModel rustWireRowModel wire.val ⦄ :=
  extracted_wire_decode_with_rows wire rustWireRowModel extracted_wire_row_correct

#print axioms wire_decimal_continuation
#print axioms wire_decimal_field_range
#print axioms checked_unsigned_cast
#print axioms checked_signed_cast
#print axioms rustWireRowModel_printed
#print axioms extracted_rust_wire_decode

end RInfScalarResearch
