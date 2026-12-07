import WidePhase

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

private def term (numerator exponent : Nat) (coefficient : Int) : Term := ⟨⟨numerator, exponent⟩, ⟨coefficient, 0⟩⟩

private def exercise : IO Unit := do
  let z ← requireOk (WidePhase.checkedPhase 1 66)
  let conjugated ← requireOk (WidePhase.checkedConj z)
  require (conjugated.terms == [term (2 ^ 65 - 1) 66 (-1)]) "Wrong 65-bit reflected phase"
  require ((← requireOk (WidePhase.checkedConj conjugated)) == z) "Double reflection changed the word key"
  let huge ← requireOk (WidePhase.checkedPhase (-(2 ^ 130 + 1)) 133)
  require (huge.terms == [term (2 ^ 132 - 2 ^ 130 - 1) 133 (-1)]) "Wrong signed wide residue"
  let reducible ← requireOk (WidePhase.checkedPhase (3 <<< 65536) (maxExponent + 65536))
  require (reducible.terms == [term 3 maxExponent 1]) "Checked the exponent before exact cancellation"
  let maxWide ← requireOk (WidePhase.checkedPhase 1 2048)
  let inverse ← requireOk (WidePhase.checkedConj maxWide)
  require (inverse.terms == [term (2 ^ 2047 - 1) 2048 (-1)]) "Wrong 2,047-bit inverse phase"
  require ((← requireOk (WidePhase.checkedConj inverse)) == maxWide) "Changed the 2,047-bit inverse after recovery"

  for exponent in [0, 1, 3, 9, 63, 65, 66, 128] do
    for numerator in [-1024, -17, -2, -1, 0, 1, 2, 17, 1024] do
      if let .ok word := checkedPhase numerator exponent then
        let scalar ← requireOk (WidePhase.checkedPhase numerator exponent)
        require (scalar.terms == word.terms) s!"Changed the word result at {numerator}/{exponent}"

  let mixed ← requireOk (checkedTerms [term 0 0 7, term 1 4 5, term (2 ^ 65 + 1) 67 (-3)])
  let mixedConj ← requireOk (WidePhase.checkedConj mixed)
  require (mixedConj.terms == [term 0 0 7, term (2 ^ 65 - 1) 67 3, term 7 4 (-5)]) "Wrong mixed conjugation"
  require ((← requireOk (WidePhase.checkedConj mixedConj)) == mixed) "Changed mixed terms after recovery"

  expectError (WidePhase.checkedPhase 1 (maxExponent + 1)) .capacity
  expectError (WidePhase.checkedPhase ((2 : Int) ^ (4 * (256 * 1024))) maxExponent) .capacity
  let heavy ← requireOk (checkedTerms ((List.range 40).map fun index => term (2 * index + 1) maxExponent 1))
  expectError (WidePhase.checkedConj heavy) .capacity
  let minimum ← requireOk (checkedTerms [term 1 66 (-(2 ^ 63))])
  expectError (WidePhase.checkedConj minimum) .capacity
  let integer ← requireOk (checkedTerms [term 0 0 (-(2 ^ 63))])
  require ((← requireOk (WidePhase.checkedConj integer)) == integer) "Changed the minimum real coefficient"
  let long ← requireOk (WidePhase.checkedPhase 1 maxExponent)
  expectError (encodeWideBytesChecked (← requireOk (WidePhase.checkedConj long))) .capacity
  expectError (decodeSignedNumerator "-0") .invalidWire
  expectError (decodeSignedNumerator (String.ofList (List.replicate (256 * 1024 + 1) '9'))) .capacity

private def construct (rawExponent digits : String) : Except Error WideScalar := do
  let some exponent := rawExponent.toNat? | throw .invalidWire
  if exponent ≥ 2 ^ 32 || toString exponent != rawExponent then throw .invalidWire
  WidePhase.checkedPhase (← decodeSignedNumerator digits) exponent

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    exercise
    return 0
  let result ← match args with
    | ["construct", exponent, digits] => pure (construct exponent digits)
    | ["conjugate", path] => do
      let bytes ← IO.FS.withFile path .read fun handle => handle.read (256 * 1024 + 1)
      pure ((decodeWideBytes bytes).bind WidePhase.checkedConj)
    | _ => pure (.error .invalidWire)
  match result.bind encodeWideBytesChecked with
  | .ok bytes =>
    (← IO.getStdout).write bytes
    return 0
  | .error failure =>
    IO.eprintln (repr failure)
    return 1
