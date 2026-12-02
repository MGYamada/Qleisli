import ExtractedScalar
import QleisliKernel.RInfScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar

private theorem maxWireBytes : MAX_WIRE_BYTES = .ok 262144#usize := by
  unfold MAX_WIRE_BYTES
  have fits : 262144 < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  change UScalar.tryMk .Usize ((256#usize).val * (1024#usize).val) = _
  have value : (256#usize).val * (1024#usize).val = 262144 := by scalar_tac
  rw [value]
  simp [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption, fits]

/-- Both actual readers refuse every input above the byte budget before parsing. -/
theorem extracted_and_lean_refuse_oversized_wire (wire : Slice U8) (text : String)
    (sameSize : wire.length = text.utf8ByteSize) (oversized : 262144 < text.utf8ByteSize) :
    decode_wire wire = .ok (.Err .Capacity) ∧
      QleisliKernel.RInfScalar.decode text = .error .capacity := by
  refine ⟨?_, ?_⟩
  · have large : 262144 < wire.length := sameSize ▸ oversized
    simp [decode_wire, maxWireBytes, large]
  · unfold QleisliKernel.RInfScalar.decode
    rw (config := { transparency := .all }) [ite_eq_left oversized]
    rfl

/-- The extracted reader rejects missing framing as an ordinary Rust error. -/
theorem extracted_decode_refuses_empty_wire :
    decode_wire (Slice.new U8) = .ok (.Err .InvalidWire) := by
  simp [decode_wire, maxWireBytes]

#print axioms extracted_and_lean_refuse_oversized_wire
#print axioms extracted_decode_refuses_empty_wire
