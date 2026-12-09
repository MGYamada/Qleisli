import QleisliKernel.RInfScalar.PhaseComputation

/-! Wide scalar conformance (#823): the production `RInfScalar.Wide` decoder, phase arithmetic and
phase-computation check against the historical wires and the research wide-wire and wide-phase
expectations. Nothing here adds a wire fixture.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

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

private def term (numerator exponent : Nat) (coefficient : Int) : Term :=
  ⟨⟨numerator, exponent⟩, ⟨coefficient, 0⟩⟩

private def row (numerator exponent : Nat) (coefficient : Int) : String :=
  s!"{numerator} {exponent} {coefficient} 0\n"

private def oneRow (line : String) : ByteArray := ("rinfty-sparse-v1\n1\n" ++ line).toUTF8

private def twoRows (first second : String) : ByteArray := ("rinfty-sparse-v1\n2\n" ++ first ++ second).toUTF8

/-- The wide decoder refuses `wire` with `expected`; the word decoder refuses it too, with the same
code unless it reports `capacity` (`Wide.decodeWideBytes_eq_decodeBytes`). -/
private def expectWideError (wire : ByteArray) (expected : Error) : IO Unit := do
  expectError (Wide.decodeWideBytes wire) expected
  match decodeBytes wire with
  | .ok _ => throw (IO.userError "The word decoder accepted a wire that the wide decoder refuses")
  | .error .capacity => pure ()
  | .error error => require (error == expected) s!"The decoders disagree: {repr error}"

private def checkHistoricalWires (fixtures : System.FilePath) : IO Unit := do
  let historical := ["conjugation-input", "conjugation-output", "left", "left-minus-right", "legacy-r3",
    "legacy-r3-wide", "negative-left", "normalized-support", "phase-negative", "product", "product-left",
    "product-right", "right", "sum"]
  -- A wire added to the directory fails here until it is listed, so every wire reaches the comparison.
  let present := (← fixtures.readDir).toList.filterMap fun entry =>
    if entry.path.extension == some "wire" then entry.path.fileStem else none
  require (present.length == historical.length && present.all historical.contains)
    "The historical wire list differs from the fixture directory"
  for name in historical do
    let wire ← IO.FS.readBinFile (fixtures / (name ++ ".wire"))
    let word ← requireOk (decodeBytes wire)
    let wide ← requireOk (Wide.decodeWideBytes wire)
    require (wide.terms == word.terms && (encodeBytes wide).data == wire.data) s!"Changed historical wire {name}"

private def checkWideWire : IO Unit := do
  let wideTerms : List (Nat × Nat × Int) :=
    [(2 ^ 65 - 1, 66, -1), (10 ^ 36 + 1, 123, 1), (2 ^ 129 + 1, 131, 1), (2 ^ 2047 - 1, 2048, -1)]
  for (numerator, exponent, coefficient) in wideTerms do
    let wire := oneRow (row numerator exponent coefficient)
    let scalar ← requireOk (Wide.decodeWideBytes wire)
    require (scalar.terms == [term numerator exponent coefficient]) "Wrong wide term"
    require ((encodeBytes scalar).data == wire.data) "Changed wide scalar bytes"
    expectError (decodeBytes wire) .capacity
  let small := row (2 ^ 64 - 1) 66 1
  let large := row (2 ^ 64 + 1) 66 (-1)
  let mixed := twoRows small large
  require ((encodeBytes (← requireOk (Wide.decodeWideBytes mixed))).data == mixed.data) "Wrong mixed phase order"
  expectError (decodeBytes mixed) .capacity
  expectWideError (twoRows large small) .invalidWire
  expectWideError (twoRows large large) .invalidWire
  for malformed in ["036893488147419103231 66 -1 0\n", "+36893488147419103231 66 -1 0\n",
      "36893488147419103231 66 -0 0\n", row (2 ^ 65 + 1) 66 1, row (2 ^ 64) 66 1] do
    expectWideError (oneRow malformed) .invalidWire
  expectWideError (oneRow (row (2 ^ 64 + 1) 1000001 1)) .capacity
  expectWideError (oneRow (row (2 ^ 64 + 1) 66 (2 ^ 63))) .capacity
  expectWideError "rinfty-sparse-v1\n4097\n".toUTF8 .capacity
  expectWideError ⟨#[255, 10]⟩ .invalidWire
  expectWideError ⟨Array.replicate (256 * 1024 + 1) 255⟩ .capacity
  -- The even key 2^64 is beyond the word range but not canonical.
  expectError (decodeBytes (oneRow "18446744073709551616 66 1 0\n")) .capacity
  expectError (Wide.decodeWideBytes (oneRow "18446744073709551616 66 1 0\n")) .invalidWire
  -- Rows are read in order, so the first row's refusal wins in both decoders.
  expectWideError (twoRows "2 66 1 0\n" "1 1000001 1 0\n") .invalidWire
  expectError (decodeBytes (twoRows "2 66 1 0\n" "1 1000001 1 0\n")) .invalidWire
  expectWideError (twoRows "1 2 9223372036854775808 0\n" "garbage\n") .capacity
  expectError (decodeBytes (twoRows "1 2 9223372036854775808 0\n" "garbage\n")) .capacity

private def checkPhaseComputation : IO Unit := do
  let z ← requireOk (Wide.checkedPhase 1 66)
  let conjugated ← requireOk (Wide.checkedConj z)
  require (conjugated.terms == [term (2 ^ 65 - 1) 66 (-1)]) "Wrong 65-bit reflected phase"
  require ((← requireOk (Wide.checkedConj conjugated)) == z) "Double reflection changed the word key"
  require ((← requireOk (Wide.checkedMul z conjugated)) == one) "A phase times its conjugate is not one"
  let proposal := encodeBytes conjugated
  require (proposal.data == (oneRow (row (2 ^ 65 - 1) 66 (-1))).data) "Wrong reflected phase bytes"
  require ((← requireOk (Wide.decodeWideBytes proposal)).terms == conjugated.terms)
    "Rejected the exact proposed reflection"
  require ((← requireOk (Wide.decodeWideBytes (encodeBytes z))).terms != conjugated.terms)
    "The unreflected phase decoded to the reflection"
  let verified ← requireOk (Wide.PhaseComputation.verify ⟨true, 1, 66, proposal⟩)
  require (verified.scalar.terms == conjugated.terms) "Rejected the exact proposed inverse phase"
  let direct ← requireOk (Wide.PhaseComputation.verify ⟨false, 1, 66, encodeBytes z⟩)
  require (direct.scalar == z) "Rejected the exact proposed phase"
  expectError (Wide.PhaseComputation.verify ⟨true, 1, 66, encodeBytes z⟩) .invalidWire
  -- Recomputation is checked first: the empty proposal alone would be refused with invalidWire.
  expectError (Wide.PhaseComputation.verify ⟨false, 1, maxExponent + 1, ByteArray.empty⟩) .capacity
  -- Then the proposal's length is checked before UTF-8: these bytes are not UTF-8.
  expectError (Wide.PhaseComputation.verify ⟨false, 1, 66, ⟨Array.replicate (256 * 1024 + 1) 255⟩⟩) .capacity

private def checkPhaseArithmetic : IO Unit := do
  let huge ← requireOk (Wide.checkedPhase (-(2 ^ 130 + 1)) 133)
  require (huge.terms == [term (2 ^ 132 - 2 ^ 130 - 1) 133 (-1)]) "Wrong signed wide residue"
  let reducible ← requireOk (Wide.checkedPhase (3 <<< 65536) (maxExponent + 65536))
  require (reducible.terms == [term 3 maxExponent 1]) "Checked the exponent before exact cancellation"
  let maxWide ← requireOk (Wide.checkedPhase 1 2048)
  let inverse ← requireOk (Wide.checkedConj maxWide)
  require (inverse.terms == [term (2 ^ 2047 - 1) 2048 (-1)]) "Wrong 2,047-bit inverse phase"
  require ((← requireOk (Wide.checkedConj inverse)) == maxWide) "Changed the 2,047-bit inverse after recovery"

  -- The word constructor refuses six of these: negative numerators whose reflected keys reach 2^64
  -- at exponents 66 and 128. The wide constructor accepts all of them.
  let mut compared := 0
  for exponent in [0, 1, 3, 9, 63, 65, 66, 128] do
    for numerator in [-1024, -17, -2, -1, 0, 1, 2, 17, 1024] do
      let scalar ← requireOk (Wide.checkedPhase numerator exponent)
      match checkedPhase numerator exponent with
      | .ok word =>
        require (scalar.terms == word.terms) s!"Changed the word result at {numerator}/{exponent}"
        compared := compared + 1
      | .error error => require (error == .capacity) s!"Unexpected word refusal at {numerator}/{exponent}"
  require (compared == 66) s!"Compared {compared} word phases, not 66"

  let mixed ← requireOk (Wide.checkedTerms [term 0 0 7, term 1 4 5, term (2 ^ 65 + 1) 67 (-3)])
  let mixedConj ← requireOk (Wide.checkedConj mixed)
  require (mixedConj.terms == [term 0 0 7, term (2 ^ 65 - 1) 67 3, term 7 4 (-5)]) "Wrong mixed conjugation"
  require ((← requireOk (Wide.checkedConj mixedConj)) == mixed) "Changed mixed terms after recovery"

  let coarse ← requireOk (Wide.checkedTerms [term (2 ^ 64 - 1) 65 1])
  let fine ← requireOk (Wide.checkedTerms [term (2 ^ 64 - 1) 128 1])
  let crossed ← requireOk (Wide.checkedMul coarse fine)
  require (crossed.terms == [term (2 ^ 63 - 1) 128 (-1)]) "Changed signed word carry across a half turn"
  let wordCoordinates : List (Int × Nat) := [(0, 0), (1, 2), (3, 3), (-1, 5), (1, 64),
    (2 ^ 64 - 1, 65), (1, 66), (2 ^ 64 - 1, 128), (1, maxExponent)]
  -- The word product refuses 32 of these 81 pairs with `capacity`. The wide product accepts all 81
  -- and agrees with the word product on the other 49.
  let mut multiplied := 0
  for (leftNumerator, leftExponent) in wordCoordinates do
    let left ← requireOk (checkedPhase leftNumerator leftExponent)
    for (rightNumerator, rightExponent) in wordCoordinates do
      let right ← requireOk (checkedPhase rightNumerator rightExponent)
      let wide ← requireOk (Wide.checkedMul left right)
      match checkedMul left right with
      | .ok word =>
        require (wide.terms == word.terms)
          s!"Changed the word product of {leftNumerator}/{leftExponent} and {rightNumerator}/{rightExponent}"
        multiplied := multiplied + 1
      | .error error =>
        require (error == .capacity)
          s!"Unexpected word refusal of {leftNumerator}/{leftExponent} and {rightNumerator}/{rightExponent}"
  require (multiplied == 49) s!"Compared {multiplied} word products, not 49"
  let plus ← requireOk (Wide.checkedTerms [term 0 0 1, term 1 66 1])
  let minus ← requireOk (Wide.checkedTerms [term 0 0 (-1), term 1 66 1])
  require ((← requireOk (Wide.checkedMul plus minus)).terms == [term 0 0 (-1), term 1 65 1])
    "Failed to remove the cancelled equal-phase coefficient"
  let almostHalf ← requireOk (Wide.checkedTerms [term 3 3 (-(2 ^ 62))])
  let negative ← requireOk (Wide.checkedTerms [term 3 3 (-2)])
  require ((← requireOk (Wide.checkedMul almostHalf negative)).terms == [term 1 2 (-(2 ^ 63))])
    "Checked the coefficient before applying the half-turn sign"

  expectError (Wide.checkedPhase 1 (maxExponent + 1)) .capacity
  expectError (Wide.checkedPhase ((2 : Int) ^ (4 * (256 * 1024))) maxExponent) .capacity
  let heavy ← requireOk (Wide.checkedTerms ((List.range 40).map fun index => term (2 * index + 1) maxExponent 1))
  expectError (Wide.checkedConj heavy) .capacity
  expectError (Wide.checkedMul (← requireOk (Wide.checkedPhase 1 2)) heavy) .capacity
  let many ← requireOk (Wide.checkedTerms ((List.range 1001).map fun index => term (2 * index + 1) 13 1))
  expectError (Wide.checkedMul many many) .capacity
  let minimum ← requireOk (Wide.checkedTerms [term 1 66 (-(2 ^ 63))])
  expectError (Wide.checkedConj minimum) .capacity
  let integer ← requireOk (Wide.checkedTerms [term 0 0 (-(2 ^ 63))])
  require ((← requireOk (Wide.checkedConj integer)) == integer) "Changed the minimum real coefficient"
  -- The reflection at the exponent limit is computed but never encoded: its key has more than
  -- 256 * 1024 decimal digits, so no accepted wire carries it, and printing it is quadratic.
  let long ← requireOk (Wide.checkedPhase 1 maxExponent)
  let longInverse ← requireOk (Wide.checkedConj long)
  require (longInverse.terms == [term (2 ^ (maxExponent - 1) - 1) maxExponent (-1)])
    "Wrong inverse phase at the exponent limit"
  require (longInverse.terms.all fun item => 10 ^ (256 * 1024) ≤ item.phase.numerator)
    "The inverse phase at the exponent limit fits the wire"

private def checkWordMerge : IO Unit := do
  let zero ← requireOk (Wide.checkedTerms [])
  let tiny ← requireOk (Wide.checkedTerms [term 1 maxExponent 1])
  let wide ← requireOk (Wide.checkedTerms [term (2 ^ 65 + 1) 67 1])
  let left ← requireOk (Wide.checkedTerms [term 1 maxExponent 1, term (2 ^ 65 + 1) 67 1])
  require ((← requireOk (checkedAdd wide tiny)) == left) "Wrong order across wide phase scales"
  require ((← requireOk (checkedSub left wide)) == tiny) "Failed to cancel the shared wide phase"
  require ((← requireOk (checkedSub left left)) == zero) "Failed to cancel all shared phases"
  let opposite ← requireOk (Wide.checkedTerms [term (2 ^ 65 + 1) 67 (-1)])
  require ((← requireOk (checkedNeg wide)) == opposite) "Changed the wide key under negation"
  require ((← requireOk (checkedAdd wide opposite)) == zero) "Failed to cancel opposite wide terms"
  let minimum ← requireOk (Wide.checkedTerms [term 1 66 (-(2 ^ 63))])
  require ((← requireOk (checkedSub minimum minimum)) == zero)
    "Subtraction narrowed the minimum coefficient before cancellation"
  expectError (checkedSub zero minimum) .capacity
  expectError (checkedAdd minimum minimum) .capacity
  let fine ← requireOk (Wide.checkedTerms [⟨⟨1, 66⟩, ⟨1, 64⟩⟩])
  let integer ← requireOk (Wide.checkedTerms [term 1 66 1])
  expectError (checkedAdd integer fine) .capacity
  expectError (checkedSub integer fine) .capacity
  let full ← requireOk (Wide.checkedTerms ((List.range maxTerms).map fun index => term (2 * index + 1) 14 1))
  let newKey ← requireOk (Wide.checkedTerms [term 0 0 1])
  let cancelOne ← requireOk (Wide.checkedTerms [term 0 0 1, term 1 14 (-1)])
  expectError (checkedAdd full newKey) .capacity
  expectError (checkedSub full newKey) .capacity
  let replaced ← requireOk (checkedAdd full cancelOne)
  require (replaced.terms == term 0 0 1 :: full.terms.drop 1) "Term limit was applied before cancellation"

def main : IO Unit := do
  let fixtures : System.FilePath := "../tests/fixtures/rinf_scalar"
  checkHistoricalWires fixtures
  checkWideWire
  checkPhaseComputation
  checkPhaseArithmetic
  checkWordMerge
