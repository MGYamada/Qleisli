import QleisliKernel.RInfScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

open QleisliKernel.RInfScalar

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

private def checkSignedPhaseAndConjugation (fixtures : System.FilePath) : IO Unit := do
  let phaseWire ← IO.FS.readFile (fixtures / "phase-negative.wire")
  require (encode zero == "rinfty-sparse-v1\n0\n") "Wrong constructed zero"
  require (encode one == "rinfty-sparse-v1\n1\n0 0 1 0\n") "Wrong constructed one"
  require ((← requireOk (checkedPhase 0 4294967295)) == one) "Wrong zero phase"
  require ((← requireOk (checkedPhase (-(2 ^ 127)) 127)) == one) "Wrong signed integer phase"
  require ((← requireOk (checkedPhase (-1) 0)) == one) "Wrong integral turn"
  require ((← requireOk (checkedPhase (-1) 1)) == (← requireOk (checkedNeg one))) "Wrong half turn"
  for (numerator, exponent) in [(-3, 5), (-6, 6), (29, 5), (-35, 5)] do
    require (encode (← requireOk (checkedPhase numerator exponent)) == phaseWire) "Wrong signed phase"
  require (encode (← requireOk (checkedPhase (-(2 ^ 127) + 1) 128)) == "rinfty-sparse-v1\n1\n1 128 -1 0\n")
    "Wrong phase at the signed input limit"
  require (encode (← requireOk (checkedPhase 2 1000001)) == "rinfty-sparse-v1\n1\n1 1000000 1 0\n")
    "Phase exponent checked before reduction"
  expectError (checkedPhase (-1) 4096) .capacity
  expectError (checkedPhase 1 1000001) .capacity
  expectError (checkedPhase (-(2 ^ 127) + 1) 129) .capacity
  expectError (checkedPhase (2 ^ 127) 128) .capacity
  let input ← IO.FS.readFile (fixtures / "conjugation-input.wire")
  let expected ← IO.FS.readFile (fixtures / "conjugation-output.wire")
  let original ← requireOk (decode input)
  let conjugate ← requireOk (checkedConj original)
  require (encode conjugate == expected) "Wrong canonical conjugation"
  require ((← requireOk (checkedConj conjugate)) == original) "Double conjugation changed the input"
  require ((← requireOk (checkedConj zero)) == zero) "Conjugation changed empty support"
  for wire in ["rinfty-sparse-v1\n1\n1 4096 1 0\n", "rinfty-sparse-v1\n1\n1 3 -9223372036854775808 0\n"] do
    let scalar ← requireOk (decode wire)
    expectError (checkedConj scalar) .capacity

private def checkMultiplication (fixtures : System.FilePath) : IO Unit := do
  let a ← requireOk (decode (← IO.FS.readFile (fixtures / "product-left.wire")))
  let b ← requireOk (decode (← IO.FS.readFile (fixtures / "product-right.wire")))
  let product ← IO.FS.readFile (fixtures / "product.wire")
  require (encode (← requireOk (checkedMul a b)) == product) "Wrong canonical product"
  require (encode (← requireOk (checkedMul b a)) == product) "Wrong reversed product"
  require ((← requireOk (checkedMul a one)) == a) "Product with one changed the operand"
  require ((← requireOk (checkedMul zero a)) == zero) "Wrong left zero product"
  require ((← requireOk (checkedMul a zero)) == zero) "Wrong right zero product"
  let root ← requireOk (checkedPhase 1 4096)
  let rootSquared ← requireOk (checkedPhase 1 4095)
  require ((← requireOk (checkedMul root root)) == rootSquared) "Wrong square of the large root"
  let coarse ← requireOk (checkedPhase 1 3)
  expectError (checkedMul root coarse) .capacity
  let nearHalf ← requireOk (checkedPhase 18446744073709551615 65)
  let fine ← requireOk (checkedPhase 18446744073709551615 128)
  let tooFine ← requireOk (checkedPhase 18446744073709551615 129)
  require (encode (← requireOk (checkedMul nearHalf fine)) == "rinfty-sparse-v1\n1\n9223372036854775807 128 -1 0\n")
    "Wrong exact half-turn reduction at the signed-width boundary"
  expectError (checkedMul nearHalf tooFine) .capacity
  let half ← requireOk (decode "rinfty-sparse-v1\n1\n0 0 9223372036854775807 1\n")
  let two ← requireOk (decode "rinfty-sparse-v1\n1\n0 0 2 0\n")
  require (encode (← requireOk (checkedMul half two)) == "rinfty-sparse-v1\n1\n0 0 9223372036854775807 0\n")
    "Product was narrowed before denominator reduction"
  let quarter ← requireOk (decode "rinfty-sparse-v1\n1\n1 2 4611686018427387904 0\n")
  let twiceI ← requireOk (decode "rinfty-sparse-v1\n1\n1 2 2 0\n")
  require (encode (← requireOk (checkedMul quarter twiceI)) == "rinfty-sparse-v1\n1\n0 0 -9223372036854775808 0\n")
    "Product was narrowed before applying the half-turn sign"
  let smallest ← requireOk (decode "rinfty-sparse-v1\n1\n0 0 1 1000000\n")
  let oneHalf ← requireOk (decode "rinfty-sparse-v1\n1\n0 0 1 1\n")
  expectError (checkedMul smallest oneHalf) .capacity
  require (encode (← requireOk (checkedMul smallest two)) == "rinfty-sparse-v1\n1\n0 0 1 999999\n")
    "Wrong product at the coefficient exponent limit"

private def checkLegacyBridge (fixtures : System.FilePath) : IO Unit := do
  let sample : LegacyCoordinates := ⟨⟨-3, 2⟩, ⟨5, 1⟩, ⟨7, 3⟩, ⟨-1, 2⟩⟩
  let midpoint : Int := 2 ^ 126
  let wide : LegacyCoordinates := ⟨⟨0, 0⟩, ⟨midpoint - 1, 126⟩, ⟨0, 0⟩, ⟨midpoint + 1, 126⟩⟩
  for (legacy, file) in [(sample, "legacy-r3.wire"), (wide, "legacy-r3-wide.wire")] do
    let wire ← IO.FS.readFile (fixtures / file)
    let converted ← requireOk (checkedFromLegacy legacy)
    require (encode converted == wire) "Wrong exact legacy change of basis"
    let decoded ← requireOk (decode wire)
    require ((← requireOk (checkedToLegacy decoded)) == some legacy) "Legacy coordinates failed to round trip"
    let opposite : LegacyCoordinates :=
      { a := { legacy.a with numerator := -legacy.a.numerator }
        b := { legacy.b with numerator := -legacy.b.numerator }
        c := { legacy.c with numerator := -legacy.c.numerator }
        d := { legacy.d with numerator := -legacy.d.numerator } }
    require ((← requireOk (checkedFromLegacy opposite)) == (← requireOk (checkedNeg converted)))
      "Legacy change of basis lost its exact sign"
  let reduced : LegacyCoordinates := ⟨⟨1, 126⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  let reducible ← requireOk (checkedFromLegacy { reduced with a := ⟨2, 127⟩ })
  require ((← requireOk (checkedToLegacy reducible)) == some reduced) "Legacy input was checked before reduction"
  let shared ← requireOk (decode "rinfty-sparse-v1\n2\n1 3 1 126\n3 3 1 126\n")
  require ((← requireOk (checkedToLegacy shared)) == some ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 126⟩⟩)
    "Legacy output was checked before reduction"
  expectError (checkedFromLegacy { reduced with a := ⟨2 ^ 63, 0⟩ }) .capacity
  for wire in ["rinfty-sparse-v1\n1\n1 3 1 126\n", "rinfty-sparse-v1\n1\n0 0 1 1000000\n",
      "rinfty-sparse-v1\n2\n1 3 4611686018427387904 0\n3 3 1 125\n"] do
    let sparse ← requireOk (decode wire)
    expectError (checkedToLegacy sparse) .capacity
  let outside ← requireOk (checkedPhase 1 4)
  require ((← requireOk (checkedToLegacy outside)).isNone) "Accepted a phase outside the legacy basis"

private def checkByteTransport (fixtures : System.FilePath) : IO Unit := do
  let left ← IO.FS.readBinFile (fixtures / "left.wire")
  let right ← IO.FS.readBinFile (fixtures / "right.wire")
  let sum ← IO.FS.readBinFile (fixtures / "sum.wire")
  let a ← requireOk (decodeBytes left)
  let b ← requireOk (decodeBytes right)
  require ((encodeBytes a).data == left.data) "Wrong left fixture bytes"
  require ((encodeBytes b).data == right.data) "Wrong right fixture bytes"
  require ((encodeBytes (← requireOk (checkedAdd a b))).data == sum.data) "Wrong sum fixture bytes"
  expectError (decodeBytes ⟨#[255, 10]⟩) .invalidWire
  expectError (decodeBytes ⟨Array.replicate (256 * 1024 + 1) 255⟩) .capacity

private def checkNormalizationBoundaries : IO Unit := do
  let coefficientWire (numerator : Int) (exponent : Nat) :=
    s!"rinfty-sparse-v1\n1\n0 0 {numerator} {exponent}\n".toUTF8
  let coefficient (numerator : Int) (exponent : Nat) := requireOk (decodeBytes (coefficientWire numerator exponent))
  let coefficients : List (Int × Nat × Int × Nat) :=
    [(0, 5, 0, 0), (2, 0, 2, 0), (8, 2, 2, 0), (6, 2, 3, 1), (-8, 2, -2, 0), (-6, 2, -3, 1)]
  for (numerator, exponent, reduced, reducedExponent) in coefficients do
    let label := s!"coefficient ({numerator}, {exponent})"
    require (numerator * 2 ^ reducedExponent == reduced * 2 ^ exponent) s!"Wrong value for {label}"
    let normalized ← if numerator == 0 then
      requireOk (checkedAdd (← coefficient 1 exponent) (← coefficient (-1) exponent))
    else
      requireOk (checkedMul (← coefficient numerator 0) (← coefficient 1 exponent))
    let expected := if reduced == 0 then "rinfty-sparse-v1\n0\n".toUTF8 else coefficientWire reduced reducedExponent
    require ((encodeBytes normalized).data == expected.data) s!"Wrong canonical bytes for {label}"
    require ((← requireOk (decodeBytes expected)) == normalized) s!"Wrong byte round trip for {label}"
    require ((← requireOk (checkedMul normalized one)) == normalized) s!"Normalization changed {label}"
    if numerator == 0 || (numerator, exponent) != (reduced, reducedExponent) then
      expectError (decodeBytes (coefficientWire numerator exponent)) .invalidWire
  let phaseWire (numerator : Int) (exponent : Nat) := s!"rinfty-sparse-v1\n1\n{numerator} {exponent} 1 0\n".toUTF8
  let phases : List (Int × Nat × Int × Nat) :=
    [(0, 4096, 0, 0), (2, 4, 1, 3), (1, 2, 1, 2), (1, 4096, 1, 4096)]
  for (numerator, exponent, reduced, reducedExponent) in phases do
    let label := s!"phase ({numerator}, {exponent})"
    require (reducedExponent ≤ exponent) s!"Increased the exponent for {label}"
    if numerator == 0 then
      require (reduced == 0) s!"Changed zero for {label}"
    else
      require (numerator == reduced * 2 ^ (exponent - reducedExponent)) s!"Wrong value for {label}"
    let expected := phaseWire reduced reducedExponent
    let normalized ← requireOk (checkedPhase numerator exponent)
    require ((encodeBytes normalized).data == expected.data) s!"Wrong canonical bytes for {label}"
    require ((← requireOk (checkedPhase reduced reducedExponent)) == normalized) s!"Normalization changed {label}"
    require ((← requireOk (decodeBytes expected)) == normalized) s!"Wrong byte round trip for {label}"
    if (numerator, exponent) != (reduced, reducedExponent) then
      expectError (decodeBytes (phaseWire numerator exponent)) .invalidWire
  expectError (decodeBytes (phaseWire 1 1)) .invalidWire

private def checkSupportNormalization (fixtures : System.FilePath) : IO Unit := do
  let raw (p e : Nat) (n : Int) (k : Nat) : Term := ⟨⟨p, e⟩, ⟨n, k⟩⟩
  let input := [raw 1 2 2 1, raw 2 4 (-4) 2, raw 0 4096 (-6) 2, raw 1 3 1 0,
    raw 1 4096 8 2, raw 3 3 0 5, raw 1 2 6 2]
  let expected ← IO.FS.readBinFile (fixtures / "normalized-support.wire")
  let scalar ← requireOk (decodeBytes expected)
  let some result ← requireOk (checkedNormalize input) | throw (IO.userError "Refused a valid raw list")
  require ((encodeBytes result).data == expected.data) "Wrong normalized sparse bytes"
  require (result == scalar) "Normalized sparse support failed the byte round trip"
  require ((← requireOk (checkedNormalize result.terms)) == some result) "Support normalization changed a canonical list"
  require ((← requireOk (checkedNormalize [raw 1 1 0 0])).isNone) "Accepted an invalid zero-coefficient key"
  expectError (checkedNormalize [raw 0 0 1 1000001]) .capacity

def main : IO Unit := do
  let fixtures : System.FilePath := "../tests/fixtures/rinf_scalar"
  checkByteTransport fixtures
  checkNormalizationBoundaries
  checkSupportNormalization fixtures
  checkSignedPhaseAndConjugation fixtures
  checkMultiplication fixtures
  checkLegacyBridge fixtures
  let left ← IO.FS.readFile (fixtures / "left.wire")
  let right ← IO.FS.readFile (fixtures / "right.wire")
  let expected ← IO.FS.readFile (fixtures / "sum.wire")
  let a ← requireOk (decode left)
  let b ← requireOk (decode right)
  require (encode a == left && encode b == right) "Wrong wire round trip"
  let sum ← requireOk (checkedAdd a b)
  let rev ← requireOk (checkedAdd b a)
  require (encode sum == expected && encode rev == expected) "Wrong canonical sum"
  let negativeWire ← IO.FS.readFile (fixtures / "negative-left.wire")
  let differenceWire ← IO.FS.readFile (fixtures / "left-minus-right.wire")
  let negative ← requireOk (checkedNeg a)
  let difference ← requireOk (checkedSub a b)
  require (encode negative == negativeWire) "Wrong canonical negation"
  require (encode difference == differenceWire) "Wrong canonical difference"
  require ((← requireOk (checkedNeg negative)) == a) "Double negation changed the operand"
  require ((← requireOk (checkedSub b a)) == (← requireOk (checkedNeg difference))) "Wrong reverse difference"
  let last ← requireOk (decode "rinfty-sparse-v1\n1\n0 0 9223372036854775807 1\n")
  let twice ← requireOk (checkedAdd last last)
  require (encode twice == "rinfty-sparse-v1\n1\n0 0 9223372036854775807 0\n") "Wrong normalization"
  let one ← requireOk (decode "rinfty-sparse-v1\n1\n0 0 1 0\n")
  expectError (checkedAdd twice one) .capacity
  let tiny ← requireOk (decode "rinfty-sparse-v1\n1\n0 0 1 4096\n")
  expectError (checkedAdd one tiny) .capacity
  let smallest ← requireOk (decode "rinfty-sparse-v1\n1\n0 0 1 1000000\n")
  let doubled ← requireOk (checkedAdd smallest smallest)
  require (encode doubled == "rinfty-sparse-v1\n1\n0 0 1 999999\n") "Wrong large-exponent sum"
  let minimum ← requireOk (decode "rinfty-sparse-v1\n1\n0 0 -9223372036854775808 0\n")
  expectError (checkedAdd minimum minimum) .capacity
  let zero ← requireOk (decode "rinfty-sparse-v1\n0\n")
  require ((← requireOk (checkedNeg zero)) == zero) "Negation changed empty support"
  expectError (checkedNeg minimum) .capacity
  expectError (checkedSub zero minimum) .capacity
  expectError (checkedSub one tiny) .capacity
  require ((← requireOk (checkedSub minimum minimum)) == zero) "Minimum difference must cancel"
  require ((← requireOk (checkedSub minimum zero)) == minimum) "Subtracting zero changed the operand"
  let negativeLast ← requireOk (checkedNeg last)
  require ((← requireOk (checkedSub last negativeLast)) == twice) "Narrowing preceded normalization"
  let support (coefficient : Nat) := String.join
    ("rinfty-sparse-v1\n4096\n" :: (List.range 4096).map (fun index =>
      s!"{index * 2 + 1} 14 {coefficient} 0\n"))
  let full ← requireOk (decode (support 1))
  let fullSum ← requireOk (checkedAdd full full)
  require (encode fullSum == support 2) "Wrong sum at the support limit"
  expectError (checkedSub full one) .capacity
  let update ← requireOk (decode "rinfty-sparse-v1\n2\n0 0 -1 0\n8191 14 1 0\n")
  let updated ← requireOk (checkedSub full update)
  let updatedWire := String.join ("rinfty-sparse-v1\n4096\n0 0 1 0\n" ::
    (List.range 4095).map (fun index => s!"{index * 2 + 1} 14 1 0\n"))
  require (encode updated == updatedWire) "Wrong difference at the support limit"
  require ((← requireOk (checkedMul full one)) == full) "Wrong product at the support limit"
  let distinct ← requireOk (decode "rinfty-sparse-v1\n2\n0 0 1 0\n1 15 1 0\n")
  expectError (checkedMul full distinct) .capacity
  expectError (checkedMul full full) .capacity
  for wire in ["rinfty-sparse-v1\n0", "rinfty-sparse-v1\n0\r\n", "rinfty-sparse-v1\n00\n",
      "rinfty-sparse-v1\n0\n\n", "rinfty-sparse-v1\n1\n", "rinfty-sparse-v1\n1\n0 0 -0 0\n",
      "rinfty-sparse-v1\n1\n 0 0 1 0\n", "rinfty-sparse-v1\n1\n0  0 1 0\n",
      "rinfty-sparse-v1\n1\n0 0 1 0 \n", "rinfty-sparse-v1\n1\n0 0 1\t0\n",
      "rinfty-sparse-v1\n1\n0 0 2 1\n", "rinfty-sparse-v1\n1\n0 2 1 0\n",
      "rinfty-sparse-v1\n1\n1 1 1 0\n", "rinfty-sparse-v1\n1\n2 4 1 0\n",
      "rinfty-sparse-v1\n2\n3 4 1 0\n5 5 1 0\n", "rinfty-sparse-v1\n2\n1 3 1 0\n1 3 -1 0\n"] do
    expectError (decode wire) .invalidWire
  for wire in ["rinfty-sparse-v1\n4097\n", "rinfty-sparse-v1\n1\n1 1000001 1 0\n",
      "rinfty-sparse-v1\n1\n0 0 9223372036854775808 0\n"] do
    expectError (decode wire) .capacity
