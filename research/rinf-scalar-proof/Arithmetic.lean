import ExtractedScalar
import QleisliKernel.RInfScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar

private def constantWire (numerator : Int) (exponent : Nat) : String :=
  s!"rinfty-sparse-v1\n1\n0 0 {numerator} {exponent}\n"

private def addConstantWires (left right : String) :
    Except QleisliKernel.RInfScalar.Error (List QleisliKernel.RInfScalar.Term × String) := do
  let a ← QleisliKernel.RInfScalar.decode left
  let b ← QleisliKernel.RInfScalar.decode right
  let sum ← QleisliKernel.RInfScalar.checkedAdd a b
  return (sum.terms, QleisliKernel.RInfScalar.encode sum)

/-- Three halves plus one half gives an even integer in both implementations. -/
theorem add_reaches_even_integer :
    add_coefficients ⟨3#i64, 1#u32⟩ ⟨1#i64, 1#u32⟩ =
      .ok (.Ok (some ⟨2#i64, 0#u32⟩)) ∧
    addConstantWires (constantWire 3 1) (constantWire 1 1) =
      .ok ([⟨⟨0, 0⟩, ⟨2, 0⟩⟩], constantWire 2 0) := by
  constructor <;> cbv

/-- Both implementations normalize an oversized intermediate before narrowing. -/
theorem add_normalizes_before_narrowing :
    add_coefficients ⟨9223372036854775807#i64, 1#u32⟩ ⟨9223372036854775807#i64, 1#u32⟩ =
      .ok (.Ok (some ⟨9223372036854775807#i64, 0#u32⟩)) ∧
    addConstantWires (constantWire 9223372036854775807 1) (constantWire 9223372036854775807 1) =
      .ok ([⟨⟨0, 0⟩, ⟨9223372036854775807, 0⟩⟩], constantWire 9223372036854775807 0) := by
  constructor <;> cbv

/-- Both implementations refuse a canonical sum whose numerator exceeds signed 64 bits. -/
theorem add_refuses_numerator_overflow :
    add_coefficients ⟨9223372036854775807#i64, 0#u32⟩ ⟨1#i64, 0#u32⟩ =
      .ok (.Err .Capacity) ∧
    addConstantWires (constantWire 9223372036854775807 0) (constantWire 1 0) =
      .error .capacity := by
  constructor <;> cbv

#print axioms add_reaches_even_integer
#print axioms add_normalizes_before_narrowing
#print axioms add_refuses_numerator_overflow
