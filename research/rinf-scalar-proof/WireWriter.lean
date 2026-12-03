import DecimalWriter
import SingletonAddition

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP
open alloc.vec (Vec)

namespace RInfScalarResearch

private def bytes (wire : Vec U8) : List Nat := wire.val.map (fun byte => byte.val)

private def fieldBytes (magnitude separator : Nat) : List Nat :=
  (Nat.toDigits 10 magnitude).map Char.toNat ++ [separator]

private def signBytes (value : Int) : List Nat :=
  if value < 0 then [45] else []

def termWireBytes (term : Term) : List Nat :=
  fieldBytes term.phase.numerator.val 32 ++ fieldBytes term.phase.exponent.val 32 ++
    signBytes term.coefficient.numerator.val ++ fieldBytes term.coefficient.numerator.val.natAbs 32 ++
      fieldBytes term.coefficient.exponent.val 10

private theorem append_field (wire : Vec U8) (magnitude : U64) (separator : U8)
    (room : wire.val.length + 21 ≤ Usize.max) :
    append_decimal wire magnitude separator ⦃ after =>
      bytes after = bytes wire ++ fieldBytes magnitude.val separator.val ∧
        after.val.length ≤ wire.val.length + 21 ⦄ := by
  apply spec_mono (extracted_append_decimal wire magnitude separator room)
  intro after appended
  have magnitudeFits : magnitude.val < 2 ^ 64 := magnitude.hmax
  have digitCount : (Nat.toDigits 10 magnitude.val).length ≤ 20 :=
    (Nat.length_toDigits_le_iff (by decide : 1 < 10) (by decide : 0 < 20)).mpr (by omega)
  have lengthEq := congrArg List.length appended
  simp only [List.length_append, List.length_map, List.length_singleton] at lengthEq
  refine ⟨?_, by omega⟩
  simpa only [bytes, fieldBytes, List.append_assoc] using appended

private theorem widen_exponent (exponent : U32) :
    lift (core.convert.num.FromU64U32.from exponent) ⦃ value => value.val = exponent.val ⦄ := by
  simp [lift, spec_ok, core.convert.num.FromU64U32.from_val_eq]

private def writeSignAndMagnitude (wire : Vec U8) (numerator : I64) : Result (Vec U8 × U64) := do
  if numerator < 0#i64 then
    let signedWire ← Vec.push wire 45#u8
    let widened ← lift (core.convert.num.FromI128I64.from numerator)
    let positive ← -. widened
    let magnitude ← lift (IScalar.hcast .U64 positive)
    .ok (signedWire, magnitude)
  else
    let magnitude ← lift (IScalar.hcast .U64 numerator)
    .ok (wire, magnitude)

private theorem write_sign (wire : Vec U8) (numerator : I64) (room : wire.val.length < Usize.max) :
    writeSignAndMagnitude wire numerator ⦃ result =>
      bytes result.1 = bytes wire ++ signBytes numerator.val ∧
        result.1.val.length ≤ wire.val.length + 1 ∧ result.2.val = numerator.val.natAbs ⦄ := by
  unfold writeSignAndMagnitude
  have negativeTest : numerator < 0#i64 ↔ numerator.val < 0 := by
    simp only [IScalar.lt_equiv]
    rfl
  have lower : -((2 : Int) ^ 63) ≤ numerator.val := numerator.hmin
  have upper : numerator.val < (2 : Int) ^ 63 := numerator.hmax
  by_cases negative : numerator.val < 0
  · rw [ite_eq_left (negativeTest.mpr negative)]
    apply spec_bind (Vec.push_spec wire 45#u8 room)
    intro signedWire pushed
    have widened : lift (core.convert.num.FromI128I64.from numerator) ⦃ value =>
        value = core.convert.num.FromI128I64.from numerator ⦄ := by simp [lift, spec_ok]
    apply spec_bind widened
    rintro value rfl
    have exactWidening : (core.convert.num.FromI128I64.from numerator).val = numerator.val :=
      core.convert.num.FromI128I64.from_val_eq _
    have safe : (core.convert.num.FromI128I64.from numerator).val ≠ IScalar.min .I128 := by
      rw [exactWidening, IScalar.min_IScalarTy_I128_eq, I128.min_eq]
      omega
    apply spec_bind (HNeg.hNeg.step _ safe)
    intro positive negated
    rw [exactWidening] at negated
    apply spec_bind (IScalar.hcast_inBounds_spec .U64 positive (by
      rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      constructor <;> omega))
    intro magnitude castValue
    have pushedByte := congrArg (List.map fun b : U8 => b.val) pushed
    have pushedLength := congrArg List.length pushed
    simp only [List.length_append, List.length_singleton] at pushedLength
    simp only [spec_ok, signBytes, negative, ite_true]
    refine ⟨?_, by omega, by omega⟩
    simpa only [bytes, List.map_append, List.map_singleton, show (45#u8 : U8).val = 45 by decide]
      using pushedByte
  · rw [ite_eq_right (negativeTest.not.mpr negative)]
    apply spec_bind (IScalar.hcast_inBounds_spec .U64 numerator (by
      rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      constructor <;> omega))
    intro magnitude castValue
    simp only [spec_ok, signBytes, negative, ite_false, List.append_nil]
    exact ⟨trivial, by omega, by omega⟩

private theorem append_term_step (terms : Slice Term) (wire : Vec U8) (index : Usize)
    (inside : index.val < terms.length) (room : wire.val.length + 85 ≤ Usize.max) :
    append_terms_loop.body terms wire index ⦃ result =>
      ∃ after next, result = .cont (after, next) ∧ next.val = index.val + 1 ∧
        bytes after = bytes wire ++ termWireBytes terms.val[index.val] ∧
        after.val.length ≤ wire.val.length + 85 ⦄ := by
  unfold append_terms_loop.body
  dsimp only
  have canRead : index < Slice.len terms := by scalar_tac
  rw [ite_eq_left canRead]
  apply spec_bind (Slice.index_usize_spec terms index inside)
  intro term selected
  apply spec_bind (append_field wire term.phase.numerator 32#u8 (by omega))
  intro phaseWire ⟨phaseWritten, phaseLength⟩
  apply spec_bind (widen_exponent term.phase.exponent)
  intro phaseExponent exactPhaseExponent
  apply spec_bind (append_field phaseWire phaseExponent 32#u8 (by omega))
  intro phaseExponentWire ⟨phaseExponentWritten, phaseExponentLength⟩
  change (do
    let (signedWire, magnitude) ← writeSignAndMagnitude phaseExponentWire term.coefficient.numerator
    let magnitudeWire ← append_decimal signedWire magnitude 32#u8
    let exponent ← lift (core.convert.num.FromU64U32.from term.coefficient.exponent)
    let final ← append_decimal magnitudeWire exponent 10#u8
    let next ← index + 1#usize
    Result.ok (ControlFlow.cont (final, next))) ⦃ _ ⦄
  apply spec_bind (write_sign phaseExponentWire term.coefficient.numerator (by omega))
  rintro ⟨signedWire, magnitude⟩ ⟨signWritten, signLength, exactMagnitude⟩
  change signedWire.val.length ≤ phaseExponentWire.val.length + 1 at signLength
  change bytes signedWire = bytes phaseExponentWire ++ signBytes term.coefficient.numerator.val at signWritten
  change magnitude.val = term.coefficient.numerator.val.natAbs at exactMagnitude
  apply spec_bind (append_field signedWire magnitude 32#u8 (by omega))
  intro coefficientWire ⟨coefficientWritten, coefficientLength⟩
  apply spec_bind (widen_exponent term.coefficient.exponent)
  intro coefficientExponent exactCoefficientExponent
  apply spec_bind (append_field coefficientWire coefficientExponent 10#u8 (by omega))
  intro final ⟨coefficientExponentWritten, coefficientExponentLength⟩
  apply spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  intro next advanced
  apply (spec_ok _).mpr
  refine ⟨final, next, rfl, advanced, ?_, by omega⟩
  rw [← selected, termWireBytes, coefficientExponentWritten, coefficientWritten, signWritten,
    phaseExponentWritten, phaseWritten, exactMagnitude, exactPhaseExponent, exactCoefficientExponent]
  simp only [List.append_assoc]
  rfl

private theorem append_terms_bytes (wire : Vec U8) (terms : Slice Term)
    (room : wire.val.length + 85 * terms.length ≤ Usize.max) :
    append_terms wire terms ⦃ output =>
      bytes output = bytes wire ++ terms.val.flatMap termWireBytes ⦄ := by
  unfold append_terms append_terms_loop
  apply loop.spec_decr_nat (fun (_, index) => terms.length - index.val)
    (fun (output, index) => index.val ≤ terms.length ∧
      bytes output = bytes wire ++ (terms.val.take index.val).flatMap termWireBytes ∧
      output.val.length ≤ wire.val.length + 85 * index.val)
  · rintro ⟨current, index⟩ ⟨bounded, prefixValue, lengthBound⟩
    by_cases inside : index.val < terms.length
    · have space : current.val.length + 85 ≤ Usize.max := by omega
      apply spec_mono (append_term_step terms current index inside space)
      rintro result ⟨after, next, rfl, advanced, appended, lengthAfter⟩
      refine ⟨⟨by omega, ?_, by omega⟩, ?_⟩
      · rw [appended, prefixValue, advanced, List.take_succ_eq_append_getElem inside, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      · change terms.length - next.val < terms.length - index.val
        omega
    · have atEnd : index.val = terms.length := by omega
      have canRead : ¬ index < Slice.len terms := by scalar_tac
      simp only [append_terms_loop.body, canRead, ite_false, spec_ok]
      simpa only [atEnd, List.take_length] using prefixValue
  · have zero : (0#usize : Usize).val = 0 := by scalar_tac
    simp [zero]

def wireBytes (terms : List Term) : List Nat :=
  VERSION_BYTES.val.map (fun byte => byte.val) ++ [10] ++
    fieldBytes terms.length 10 ++ terms.flatMap termWireBytes

private theorem fieldBytes_length (magnitude separator digits : Nat) (positive : 0 < digits)
    (fits : magnitude < 10 ^ digits) : (fieldBytes magnitude separator).length ≤ digits + 1 := by
  have count := (Nat.length_toDigits_le_iff (by decide : 1 < 10) positive).mpr fits
  simpa only [fieldBytes, List.length_append, List.length_map, List.length_singleton] using
    Nat.add_le_add_right count 1

private theorem termWireBytes_length (term : Term)
    (fits : max term.phase.exponent.val term.coefficient.exponent.val ≤ 1000000) :
    (termWireBytes term).length ≤ 59 := by
  have exponents := Nat.max_le.mp fits
  have phaseBound : term.phase.numerator.val < 2 ^ 64 := term.phase.numerator.hmax
  have positive : term.coefficient.numerator.val < (2 : Int) ^ 63 := term.coefficient.numerator.hmax
  have negative : -((2 : Int) ^ 63) ≤ term.coefficient.numerator.val := term.coefficient.numerator.hmin
  have a := fieldBytes_length term.phase.numerator.val 32 20 (by decide) (by omega)
  have b := fieldBytes_length term.phase.exponent.val 32 7 (by decide) (by omega)
  have c := fieldBytes_length term.coefficient.numerator.val.natAbs 32 20 (by decide) (by omega)
  have d := fieldBytes_length term.coefficient.exponent.val 10 7 (by decide) (by omega)
  have sign : (signBytes term.coefficient.numerator.val).length ≤ 1 := by
    unfold signBytes
    split <;> decide
  simp only [termWireBytes, List.length_append]
  omega

/-- The canonical executable profile fits the Rust wire-byte budget. -/
theorem wireBytes_length (terms : List Term) (bounded : terms.length ≤ 4096)
    (exponents : ∀ term ∈ terms, max term.phase.exponent.val term.coefficient.exponent.val ≤ 1000000) :
    (wireBytes terms).length ≤ 262144 := by
  have rows : (terms.flatMap termWireBytes).length ≤ 59 * terms.length := by
    clear bounded
    induction terms with
    | nil => decide
    | cons term rest ih =>
      have first := termWireBytes_length term (exponents _ (by simp))
      have tail := ih (fun entry member => exponents entry (List.mem_cons_of_mem _ member))
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have version : VERSION_BYTES.val.length = 16 := by
    unfold VERSION_BYTES
    decide
  have count := fieldBytes_length terms.length 10 4 (by decide) (by omega)
  simp only [wireBytes, List.length_append, List.length_map, List.length_singleton, version]
  omega

private theorem version_size : VERSION_BYTES.length = 16 := by
  unfold VERSION_BYTES
  rfl

private theorem extend_version :
    Vec.extend_from_slice core.clone.CloneU8 (Vec.new U8) VERSION_BYTES
       ⦃ wire => wire.val = VERSION_BYTES.val ⦄ := by
  unfold Vec.extend_from_slice
  have fits : (Vec.new U8).length + VERSION_BYTES.length ≤ Usize.max := by
    simpa [version_size] using (show 16 ≤ Usize.max by scalar_tac)
  rw [dite_eq_left fits]
  apply spec_bind (List.clone_spec (by intros; rfl))
  intro copied facts
  simpa using facts.1

/-- The extracted encoder writes exact header and term bytes for every vector
in the executable support profile. Each row preserves the four stored fields
and the coefficient sign, including the minimum signed numerator. -/
theorem extracted_encode_wire (terms : Slice Term) (bounded : terms.length ≤ 4096) :
    encode_wire terms ⦃ output => output.val.map (fun byte => byte.val) = wireBytes terms.val ⦄ := by
  unfold encode_wire
  apply spec_bind extend_version
  intro initial version
  apply spec_bind (Vec.push_spec initial 10#u8 (by
    simpa [version, version_size] using (show 16 < Usize.max by scalar_tac)))
  intro first newline
  have lengthFirst : first.val.length = 17 := by
    simp [newline, version, version_size]
  have countFits : (Slice.len terms).val ≤ UScalar.max .U64 := by
    rw [Slice.len_val, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
    omega
  apply spec_bind (UScalar.cast_inBounds_spec .U64 (Slice.len terms) countFits)
  intro count counted
  rw [Slice.len_val] at counted
  apply spec_bind (append_field first count 10#u8 (by rw [lengthFirst]; scalar_tac))
  intro header ⟨headerBytes, headerLength⟩
  have room : header.val.length + 85 * terms.length ≤ Usize.max := by
    have minimum : 38 + 85 * 4096 ≤ Usize.max := by scalar_tac
    omega
  apply spec_mono (append_terms_bytes header terms room)
  intro output finished
  change bytes output = wireBytes terms.val
  rw [finished, headerBytes, counted]
  simp only [bytes, newline, version, wireBytes, List.map_append, List.map_singleton]
  rfl

def utf8Values (text : String) : List Nat :=
  text.toUTF8.data.toList.map UInt8.toNat

private theorem utf8_ascii (characters : List Char) (allAscii : ∀ c ∈ characters, c.toNat < 128) :
    characters.utf8Encode.data.toList.map UInt8.toNat = characters.map Char.toNat := by
  induction characters with
  | nil => rfl
  | cons char rest ih =>
    have small := allAscii char (by simp)
    have characterSize : char.utf8Size = 1 := by
      have bits : char.val ≤ 0x7f := by rw [UInt32.le_iff_toNat_le]; exact Nat.le_of_lt_succ small
      simp [Char.utf8Size, bits]
    have encoded := String.utf8EncodeChar_eq_singleton characterSize
    have value : char.val.toUInt8.toNat = char.toNat := by
      rw [UInt32.toNat_toUInt8]
      exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
    have remainder := ih (fun c member => allAscii c (List.mem_cons_of_mem char member))
    simp only [List.utf8Encode, List.flatMap_cons, encoded, List.toList_data_toByteArray,
      List.singleton_append, List.map_cons, value]
    exact congrArg (List.cons char.toNat)
      (by simpa only [List.utf8Encode, List.toList_data_toByteArray] using remainder)

private theorem utf8_unsigned_decimal (magnitude : Nat) :
    utf8Values (toString magnitude) = (Nat.toDigits 10 magnitude).map Char.toNat := by
  rw [Nat.toString_eq_ofList_toDigits]
  change (Nat.toDigits 10 magnitude).utf8Encode.data.toList.map UInt8.toNat = _
  apply utf8_ascii
  intro c member
  have decimal := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) member
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at decimal
  change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at decimal
  omega

private theorem utf8_values_append (left right : String) :
    utf8Values (left ++ right) = utf8Values left ++ utf8Values right := by
  simp only [utf8Values, String.toUTF8_eq_toByteArray, String.toByteArray_append,
    ByteArray.toList_data_append, List.map_append]

private theorem utf8_signed_decimal (value : Int) :
    utf8Values (toString value) =
      signBytes value ++ (Nat.toDigits 10 value.natAbs).map Char.toNat := by
  cases value with
  | ofNat magnitude =>
    change utf8Values (toString magnitude) =
      (if (magnitude : Int) < 0 then [45] else []) ++ (Nat.toDigits 10 magnitude).map Char.toNat
    rw [ite_eq_right (by omega), List.nil_append]
    exact utf8_unsigned_decimal magnitude
  | negSucc predecessor =>
    change utf8Values ("-" ++ toString (predecessor + 1)) =
      (if Int.negSucc predecessor < 0 then [45] else []) ++ (Nat.toDigits 10 (predecessor + 1)).map Char.toNat
    rw [ite_eq_left (by omega), utf8_values_append, utf8_unsigned_decimal (predecessor + 1)]
    rfl

private def termText (term : QleisliKernel.RInfScalar.Term) : String :=
  String.intercalate (String.singleton ' ')
    [toString term.phase.numerator, toString term.phase.exponent,
      toString term.coefficient.numerator, toString term.coefficient.exponent]

private theorem term_bytes_eq_lean (term : Term) :
    termWireBytes term = utf8Values (termText (toKernelTerm term) ++ "\n") := by
  simp only [termText, String.intercalate_cons_cons, String.intercalate_singleton, utf8_values_append,
    toKernelTerm, toKernelPhase, toKernelCoefficient, utf8_signed_decimal, termWireBytes, fieldBytes]
  rw [show utf8Values (String.singleton ' ') = [32] by rfl,
    show utf8Values "\n" = [10] by rfl]
  simp only [utf8_unsigned_decimal, List.append_assoc]

private theorem term_lines_eq_lean (terms : List Term) :
    terms.flatMap termWireBytes =
      utf8Values (String.join (terms.map (fun term => termText (toKernelTerm term) ++ "\n"))) := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    rw [List.flatMap_cons, List.map_cons, String.join_cons, utf8_values_append, ← ih, term_bytes_eq_lean]

/-- The canonical encoder model writes exactly the UTF-8 bytes of the actual
Lean encoder applied to the same Rust term fields. -/
theorem rust_wire_bytes_eq_lean (terms : List Term) (scalar : QleisliKernel.RInfScalar.Scalar)
    (sameTerms : scalar.terms = terms.map toKernelTerm) :
    wireBytes terms = utf8Values (QleisliKernel.RInfScalar.encode scalar) := by
  change wireBytes terms = utf8Values (String.join
    (("rinfty-sparse-v1" :: toString scalar.terms.length :: scalar.terms.map termText).map (· ++ "\n")))
  rw [sameTerms]
  simp only [List.length_map, List.map_cons, List.map_map, Function.comp_def,
    String.join_cons, utf8_values_append]
  rw [← term_lines_eq_lean]
  unfold wireBytes fieldBytes
  rw [show utf8Values "rinfty-sparse-v1" = VERSION_BYTES.val.map (fun byte => byte.val) by
    unfold VERSION_BYTES
    rfl,
    show utf8Values "\n" = [10] by rfl, utf8_unsigned_decimal]
  simp only [List.append_assoc]

theorem extracted_encode_matches_lean (terms : Slice Term) (bounded : terms.length ≤ 4096)
    (scalar : QleisliKernel.RInfScalar.Scalar) (sameTerms : scalar.terms = terms.val.map toKernelTerm) :
    encode_wire terms ⦃ bytes => bytes.val.map (fun byte => byte.val) =
      utf8Values (QleisliKernel.RInfScalar.encode scalar) ⦄ := by
  apply spec_mono (extracted_encode_wire terms bounded)
  intro bytes written
  rw [written, rust_wire_bytes_eq_lean terms.val scalar sameTerms]

def rustWireByteArray (bytes : Vec U8) : ByteArray :=
  (bytes.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray

private theorem rust_wire_array_eq (bytes : Vec U8) (text : String)
    (same : bytes.val.map (fun byte => byte.val) = utf8Values text) :
    rustWireByteArray bytes = text.toUTF8 := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [rustWireByteArray, List.toList_data_toByteArray]
  apply (List.map_injective_iff (f := UInt8.toNat)).2 (fun _ _ => UInt8.toNat_inj.mp)
  unfold utf8Values at same
  rw [← same]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro byte _
  change byte.val % 256 = byte.val
  exact Nat.mod_eq_of_lt byte.hmax

/-- Rust's public byte encoder produces the canonical Lean bytes, and Lean's public
byte decoder recovers the corresponding canonical scalar. -/
theorem extracted_rust_encode_lean_decode (rust : SparseScalar) (scalar : QleisliKernel.RInfScalar.Scalar)
    (sameTerms : scalar.terms = rust.val.map toKernelTerm)
    (bounded : scalar.terms.length ≤ QleisliKernel.RInfScalar.maxTerms) (canonical : scalar.Canonical)
    (valid : ∀ term ∈ scalar.terms, QleisliKernel.RInfScalar.WireTermValid term) :
    SparseScalar.encode_bytes rust ⦃ bytes =>
      rustWireByteArray bytes = QleisliKernel.RInfScalar.encodeBytes scalar ∧
      QleisliKernel.RInfScalar.decodeBytes (rustWireByteArray bytes) = .ok scalar ⦄ := by
  have view : (Vec.deref rust).val = rust.val := by
    simp only [Vec.deref, Slice.from_val]
  have within : (Vec.deref rust).length ≤ 4096 := by
    simpa only [Slice.length, view, sameTerms, List.length_map,
      QleisliKernel.RInfScalar.maxTerms] using bounded
  have mapped : scalar.terms = (Vec.deref rust).val.map toKernelTerm := by
    rw [view, sameTerms]
  unfold SparseScalar.encode_bytes
  apply spec_mono (extracted_encode_matches_lean (Vec.deref rust) within scalar mapped)
  intro bytes written
  have exactBytes : rustWireByteArray bytes = QleisliKernel.RInfScalar.encodeBytes scalar :=
    rust_wire_array_eq bytes _ written
  refine ⟨exactBytes, ?_⟩
  rw [exactBytes]
  exact QleisliKernel.RInfScalar.decodeBytes_encodeBytes scalar bounded valid canonical

#print axioms extracted_encode_wire
#print axioms extracted_encode_matches_lean
#print axioms extracted_rust_encode_lean_decode

end RInfScalarResearch
