import WireDecode
import QleisliKernel.RInfScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

private def zeroWire : String := "rinfty-sparse-v1\n0\n"

/-- The production Lean codec accepts and reproduces the canonical zero wire. -/
theorem lean_roundtrips_zero_wire :
    (QleisliKernel.RInfScalar.decode zeroWire).toOption.map
      (fun scalar => (scalar.terms, QleisliKernel.RInfScalar.encode scalar)) =
      some ([], zeroWire) := by
  cbv

private theorem zero_division : (0#u64 / 1#u64 : Result U64) = .ok 0#u64 := rfl
private theorem zero_mod : (0#u64 % 10#u64 : Result U64) = .ok 0#u64 := rfl
private theorem zero_cast : UScalar.cast .U8 0#u64 = 0#u8 := rfl
private theorem digit_zero : (48#u8 + 0#u8 : Result U8) = .ok 48#u8 := rfl
private theorem final_division : (1#u64 / 10#u64 : Result U64) = .ok 0#u64 := rfl

private theorem loop_zero_divisor :
    append_decimal_loop0 0#u64 1#u64 = .ok 1#u64 := by
  unfold append_decimal_loop0
  rw [loop.eq_def]
  simp [append_decimal_loop0.body, zero_division]

private def zeroDigitBody : alloc.vec.Vec U8 × U64 →
    Result (ControlFlow (alloc.vec.Vec U8 × U64) (alloc.vec.Vec U8)) :=
  fun (wire, divisor) => append_decimal_loop1.body 0#u64 wire divisor

private theorem decimal_last_step (wire : alloc.vec.Vec U8) :
    loop zeroDigitBody (wire, 0#u64) = .ok wire := by
  rw [loop.eq_def]
  simp [zeroDigitBody, append_decimal_loop1.body]

private theorem decimal_zero_step (wire : alloc.vec.Vec U8) :
    append_decimal_loop1 wire 0#u64 1#u64 = wire.push 48#u8 := by
  have first : zeroDigitBody (wire, 1#u64) =
      (do let next ← wire.push 48#u8; .ok (.cont (next, 0#u64))) := by
    simp [zeroDigitBody, append_decimal_loop1.body, zero_division, zero_mod, zero_cast,
      digit_zero, final_division, lift]
  change loop zeroDigitBody (wire, 1#u64) = _
  rw [loop.eq_def, first, Std.bind_assoc]
  simp only [Std.bind_ok, decimal_last_step, Std.bind_pure]

private theorem append_empty (wire : alloc.vec.Vec U8) :
    append_terms wire (Slice.new Term) = .ok wire := by
  unfold append_terms append_terms_loop
  rw [loop.eq_def]
  simp [append_terms_loop.body]

private theorem version_size : VERSION_BYTES.length = 16 := by
  unfold VERSION_BYTES
  rfl

private theorem header_bytes :
    VERSION_BYTES.val.map (fun b => (b : U8).val) =
      ("rinfty-sparse-v1" : String).toUTF8.data.toList.map UInt8.toNat := by
  unfold VERSION_BYTES
  rfl

private theorem extend_version :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new U8) VERSION_BYTES
       ⦃ wire => wire.val = VERSION_BYTES.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have fits : (alloc.vec.Vec.new U8).length + VERSION_BYTES.length ≤ Usize.max := by
    simpa [version_size] using (show 16 ≤ Usize.max by scalar_tac)
  rw [dite_eq_left fits]
  apply spec_bind (List.clone_spec (by intros; rfl))
  intro bytes facts
  simpa using facts.1

private theorem cast_empty_length :
    UScalar.cast .U64 (Slice.len (Slice.new Term)) = 0#u64 := by
  scalar_tac

/-- The extracted Rust encoder succeeds and emits the canonical zero wire. -/
theorem extracted_encodes_zero_wire :
    encode_wire (Slice.new Term) ⦃ bytes =>
      bytes.val.map (fun b => (b : U8).val) = zeroWire.toUTF8.data.toList.map UInt8.toNat ⦄ := by
  unfold encode_wire
  apply spec_bind extend_version
  intro initial start
  apply spec_bind (alloc.vec.Vec.push_spec initial 10#u8 (by
    simpa [start, version_size] using (show 16 < Usize.max by scalar_tac)))
  intro first first_bytes
  change (Std.bind (lift (UScalar.cast .U64 (Slice.len (Slice.new Term)))) fun length =>
    Std.bind (append_decimal first length 10#u8) fun wire => append_terms wire (Slice.new Term)) ⦃ _ ⦄
  rw [cast_empty_length]
  simp only [lift, Std.bind_ok]
  have appended : append_decimal first 0#u64 10#u8 =
      Std.bind (first.push 48#u8) (fun wire => wire.push 10#u8) := by
    unfold append_decimal
    rw [loop_zero_divisor]
    simp only [Std.bind_ok, decimal_zero_step]
  rw [appended, Std.bind_assoc]
  apply spec_bind (alloc.vec.Vec.push_spec first 48#u8 (by
    simp [first_bytes, start, version_size]
    scalar_tac))
  intro second second_bytes
  apply spec_bind (alloc.vec.Vec.push_spec second 10#u8 (by
    simp [second_bytes, first_bytes, start, version_size]
    scalar_tac))
  intro third third_bytes
  rw [append_empty]
  simp [third_bytes, second_bytes, first_bytes, start, header_bytes]
  cbv

/-- The extracted Rust codec round-trips empty support using the actual wire bytes. -/
theorem extracted_roundtrips_zero_wire :
    (do
      let bytes ← encode_wire (Slice.new Term)
      decode_wire bytes.deref) ⦃ scalar => scalar = .Ok (alloc.vec.Vec.new Term) ⦄ := by
  apply spec_bind extracted_encodes_zero_wire
  intro bytes canonical
  have agreed : bytes.deref = zeroWireBytes := by
    apply Slice.ext
    simp only [alloc.vec.Vec.deref, Slice.from_val]
    apply (List.map_injective_iff (f := fun (byte : U8) => byte.val)).2
    · intro a b same
      exact (UScalar.eq_equiv a b).2 same
    · exact canonical.trans zero_wire_bytes_agree.symm
  rw [agreed, extracted_decodes_zero_wire]
  simp only [spec_ok]

#print axioms extracted_roundtrips_zero_wire
#print axioms extracted_encodes_zero_wire
#print axioms lean_roundtrips_zero_wire
