import WideWire

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

open QleisliKernel.RInfScalar
open QleisliKernel.RInfScalar.WideWire

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def requireOk {α : Type} (result : Except Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"Unexpected scalar error: {repr error}")

private def expectError {α : Type} (result : Except Error α) (expected : Error) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError "Scalar operation unexpectedly succeeded")
  | .error error => require (error == expected) s!"Unexpected scalar error: {repr error}"

private def checkWideByteTransport (fixtures : System.FilePath) : IO Unit := do
  let historical := ["conjugation-input", "conjugation-output", "left", "left-minus-right", "legacy-r3",
    "legacy-r3-wide", "negative-left", "normalized-support", "phase-negative", "product", "product-left",
    "product-right", "right", "sum"]
  for name in historical do
    let wire ← IO.FS.readBinFile (fixtures / (name ++ ".wire"))
    let narrow ← requireOk (decodeBytes wire)
    let wide ← requireOk (decodeWideBytes wire)
    require (wide.terms == narrow.terms && (encodeWideBytes wide).data == wire.data) s!"Changed historical wire {name}"
  let row (numerator exponent : Nat) (coefficient : Int) := s!"{numerator} {exponent} {coefficient} 0\n"
  let oneRow (line : String) := ("rinfty-sparse-v1\n1\n" ++ line).toUTF8
  let wideTerms : List (Nat × Nat × Int) :=
    [(2 ^ 65 - 1, 66, -1), (10 ^ 36 + 1, 123, 1), (2 ^ 129 + 1, 131, 1), (2 ^ 2047 - 1, 2048, -1)]
  for (numerator, exponent, coefficient) in wideTerms do
    let wire := oneRow (row numerator exponent coefficient)
    let scalar ← requireOk (decodeWideBytes wire)
    require (scalar.terms == [⟨⟨numerator, exponent⟩, ⟨coefficient, 0⟩⟩]) "Wrong wide term"
    require ((encodeWideBytes scalar).data == wire.data) "Changed wide scalar bytes"
    expectError (decodeBytes wire) .capacity
  let small := row (2 ^ 64 - 1) 66 1
  let large := row (2 ^ 64 + 1) 66 (-1)
  let twoRows (a b : String) := ("rinfty-sparse-v1\n2\n" ++ a ++ b).toUTF8
  let mixed := twoRows small large
  require ((encodeWideBytes (← requireOk (decodeWideBytes mixed))).data == mixed.data) "Wrong mixed phase order"
  expectError (decodeWideBytes (twoRows large small)) .invalidWire
  expectError (decodeWideBytes (twoRows large large)) .invalidWire
  for malformed in ["036893488147419103231 66 -1 0\n", "+36893488147419103231 66 -1 0\n",
      "36893488147419103231 66 -0 0\n", row (2 ^ 65 + 1) 66 1, row (2 ^ 64) 66 1] do
    expectError (decodeWideBytes (oneRow malformed)) .invalidWire
  expectError (decodeWideBytes (oneRow (row (2 ^ 64 + 1) 1000001 1))) .capacity
  expectError (decodeWideBytes (oneRow (row (2 ^ 64 + 1) 66 (2 ^ 63)))) .capacity
  expectError (decodeWideBytes "rinfty-sparse-v1\n4097\n".toUTF8) .capacity
  expectError (decodeWideBytes ⟨#[255, 10]⟩) .invalidWire
  expectError (decodeWideBytes ⟨Array.replicate (256 * 1024 + 1) 255⟩) .capacity

def main : IO Unit :=
  checkWideByteTransport "../tests/fixtures/rinf_scalar"
