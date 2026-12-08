import WideResult
import WideMerge
import PeerWire
import WideRequest
import WideCoefficient

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

open QleisliKernel.RInfScalar
open QleisliKernel.RInfScalar.WideWire
open PeerWire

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

private def exerciseMerge : IO Unit := do
  let zero ← requireOk (checkedTerms [])
  let tiny ← requireOk (checkedTerms [term 1 maxExponent 1])
  let wide ← requireOk (checkedTerms [term (2 ^ 65 + 1) 67 1])
  let left ← requireOk (checkedTerms [term 1 maxExponent 1, term (2 ^ 65 + 1) 67 1])
  require ((← requireOk (WideMerge.checkedAdd wide tiny)) == left) "Wrong order across wide phase scales"
  require ((← requireOk (WideMerge.checkedSub left wide)) == tiny) "Failed to cancel the shared wide phase"
  require ((← requireOk (WideMerge.checkedSub left left)) == zero) "Failed to cancel all shared phases"
  let minimum ← requireOk (checkedTerms [term 1 66 (-(2 ^ 63))])
  require ((← requireOk (WideMerge.checkedSub minimum minimum)) == zero)
    "Subtraction narrowed the minimum coefficient before cancellation"
  expectError (WideMerge.checkedSub zero minimum) .capacity
  expectError (WideMerge.checkedAdd minimum minimum) .capacity
  let fine ← requireOk (checkedTerms [⟨⟨1, 66⟩, ⟨1, 64⟩⟩])
  let integer ← requireOk (checkedTerms [term 1 66 1])
  expectError (WideMerge.checkedAdd integer fine) .capacity
  expectError (WideMerge.checkedSub integer fine) .capacity
  let full ← requireOk (checkedTerms ((List.range maxTerms).map fun index => term (2 * index + 1) 14 1))
  let newKey ← requireOk (checkedTerms [term 0 0 1])
  let cancelOne ← requireOk (checkedTerms [term 0 0 1, term 1 14 (-1)])
  expectError (WideMerge.checkedAdd full newKey) .capacity
  expectError (WideMerge.checkedSub full newKey) .capacity
  let replaced ← requireOk (WideMerge.checkedAdd full cancelOne)
  require (replaced.terms == term 0 0 1 :: full.terms.drop 1) "Term limit was applied before cancellation"

private def exercise : IO Unit := do
  exerciseMerge
  let z ← requireOk (WidePhase.checkedPhase 1 66)
  let conjugated ← requireOk (WidePhase.checkedConj z)
  require (conjugated.terms == [term (2 ^ 65 - 1) 66 (-1)]) "Wrong 65-bit reflected phase"
  require ((← requireOk (WidePhase.checkedConj conjugated)) == z) "Double reflection changed the word key"
  let verified ← requireOk (WideResult.checkOutput (WidePhase.checkedConj z) (encodeWideBytes conjugated))
  require (verified == conjugated) "Rejected the exact proposed reflection"
  expectError (WideResult.checkOutput (.ok conjugated) (encodeWideBytes z)) .invalidWire
  expectError (WideResult.checkOutput (.error .capacity) (encodeWideBytes conjugated)) .capacity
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

  let coarse ← requireOk (checkedTerms [term (2 ^ 64 - 1) 65 1])
  let fine ← requireOk (checkedTerms [term (2 ^ 64 - 1) 128 1])
  let crossed ← requireOk (WidePhase.checkedMul coarse fine)
  require (crossed.terms == [term (2 ^ 63 - 1) 128 (-1)]) "Changed signed word carry across a half turn"
  let wordCoordinates : List (Int × Nat) := [(0, 0), (1, 2), (3, 3), (-1, 5), (1, 64),
    (2 ^ 64 - 1, 65), (1, 66), (2 ^ 64 - 1, 128), (1, maxExponent)]
  for (leftNumerator, leftExponent) in wordCoordinates do
    let left ← requireOk (checkedPhase leftNumerator leftExponent)
    for (rightNumerator, rightExponent) in wordCoordinates do
      let right ← requireOk (checkedPhase rightNumerator rightExponent)
      if let .ok word := checkedMul left right then
        let wide ← requireOk (WidePhase.checkedMul (ofWord left) (ofWord right))
        require (wide.terms == word.terms)
          s!"Changed the word product of {leftNumerator}/{leftExponent} and {rightNumerator}/{rightExponent}"
  let plus ← requireOk (checkedTerms [term 0 0 1, term 1 66 1])
  let minus ← requireOk (checkedTerms [term 0 0 (-1), term 1 66 1])
  require ((← requireOk (WidePhase.checkedMul plus minus)).terms == [term 0 0 (-1), term 1 65 1])
    "Failed to remove the cancelled equal-phase coefficient"
  let almostHalf ← requireOk (checkedTerms [term 3 3 (-(2 ^ 62))])
  let negative ← requireOk (checkedTerms [term 3 3 (-2)])
  require ((← requireOk (WidePhase.checkedMul almostHalf negative)).terms == [term 1 2 (-(2 ^ 63))])
    "Checked the coefficient before applying the half-turn sign"

  expectError (WidePhase.checkedPhase 1 (maxExponent + 1)) .capacity
  expectError (WidePhase.checkedPhase ((2 : Int) ^ (4 * (256 * 1024))) maxExponent) .capacity
  let heavy ← requireOk (checkedTerms ((List.range 40).map fun index => term (2 * index + 1) maxExponent 1))
  expectError (WidePhase.checkedConj heavy) .capacity
  expectError (WidePhase.checkedMul (← requireOk (WidePhase.checkedPhase 1 2)) heavy) .capacity
  let many ← requireOk (checkedTerms ((List.range 1001).map fun index => term (2 * index + 1) 13 1))
  expectError (WidePhase.checkedMul many many) .capacity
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

private def runOperation : List String → IO (Except Error WideScalar)
  | ["construct", exponent, digits] => pure (construct exponent digits)
  | ["conjugate", path] => do
    let bytes ← readBytes path
    pure ((decodeWideBytes bytes).bind WidePhase.checkedConj)
  | [operation, left, right] => do
    let perform := match operation with
      | "multiply" => some WidePhase.checkedMul
      | "add" => some WideMerge.checkedAdd
      | "subtract" => some WideMerge.checkedSub
      | _ => none
    let some combine := perform | return .error .invalidWire
    let leftScalar := decodeWideBytes (← readBytes left)
    let rightScalar := decodeWideBytes (← readBytes right)
    pure (do combine (← leftScalar) (← rightScalar))
  | _ => pure (.error .invalidWire)

def main : List String → IO UInt32
  | [] => do
    exercise
    return 0
  | ["wire-profile"] => advertise "wide"
  | ["--verify-request"] => do
    let input ← readStdin QleisliKernel.Protocol.VerificationRequest.maxInputBytes
    let reply := WideCoefficient.reply input
    IO.println (String.intercalate "\n" reply.lines)
    return if reply.success then 0 else 1
  | ["verify-frame", product] => do
    if product != QleisliKernel.Protocol.productVersion then
      return ← writeResult (.error Error.invalidWire)
    writeResult (WideRequest.acknowledge (← readStdin WideRequest.maxFrameBytes))
  | ["round-trip", path] => do
    writeResult ((checkPeerProfile .wide (← readBytes path)).map encodeWideBytes)
  | ["round-trip", peer, path] => do
    let profile := match peer with
      | "word" => some PeerProfile.word
      | "wide" => some PeerProfile.wide
      | _ => none
    let some selected := profile | writeResult (.error (ProfileError.wire .invalidWire))
    writeResult ((checkPeerProfile selected (← readBytes path)).map encodeWideBytes)
  | "verify" :: proposed :: operation => do
    let bytes ← readBytes proposed
    let expected ← runOperation operation
    writeResult ((WideResult.checkOutput expected bytes).bind encodeWideBytesChecked)
  | operation => do
    writeResult ((← runOperation operation).bind encodeWideBytesChecked)
