import WireWriter
import WireDecode
import QleisliKernel.RInfScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP RInfScalarResearch

private def zeroWire : String := "rinfty-sparse-v1\n0\n"

/-- The production Lean codec accepts and reproduces the canonical zero wire. -/
theorem lean_roundtrips_zero_wire :
    (QleisliKernel.RInfScalar.decode zeroWire).toOption.map
      (fun scalar => (scalar.terms, QleisliKernel.RInfScalar.encode scalar)) =
      some ([], zeroWire) := by
  cbv

/-- The extracted Rust encoder succeeds and emits the canonical zero wire. -/
theorem extracted_encodes_zero_wire :
    encode_wire (Slice.new Term) ⦃ bytes =>
      bytes.val.map (fun b => (b : U8).val) = zeroWire.toUTF8.data.toList.map UInt8.toNat ⦄ := by
  apply spec_mono (extracted_encode_wire (Slice.new Term) (by scalar_tac))
  intro bytes encoded
  rw [encoded]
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
