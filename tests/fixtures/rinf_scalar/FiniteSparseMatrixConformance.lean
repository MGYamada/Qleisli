import Protocol.FiniteCodec
import Lean.Data.Json
import QleisliKernel.RInfScalar

/-! Executable conformance for the candidate version-2 finite matrix input (#458).
The envelope uses sparse dyadics in canonical cyclotomic phase order.
This fixture reads its R₃ restriction under the existing work bound.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0. -/
namespace QleisliKernel.Protocol.SparseMatrixCodec

open Lean QleisliKernel
open Semantics.Exact
open QleisliKernel.Finite (WorkM guard lift readOption exactWork arithmetic)

private def adapt {α : Type} (result : Except String α) : WorkM α :=
  lift (result.mapError fun _ => .invalid)

private def field (value : Json) (name : String) : WorkM Json :=
  adapt (value.getObjVal? name)

private def fields (value : Json) (names : List String) : WorkM Unit := do
  let obj ← adapt value.getObj?
  guard (obj.toList.length == names.length && obj.toList.all (fun item => names.contains item.1))

/-- Entry numerators are needed at most 255 bits for the exact basis change of
two signed i128 dyadics whose denominators differ by at most 126 bits. -/
private def readNumerator (text : String) : WorkM Int := do
  guard (text.utf8ByteSize ≤ 78) .limit
  let digits := if text.startsWith "-" then (text.drop 1).toString else text
  guard (!digits.isEmpty && digits.toList.all Char.isDigit && !digits.startsWith "0")
  let value ← lift (readOption text.toInt?)
  guard (value.natAbs < 2^255) .limit
  return value

private def readTerm (value : Json) :
    WorkM (Nat × RInfScalar.Term) := do
  let values ← adapt value.getArr?
  guard (values.size == 4)
  let [phaseNumerator, phaseExponent, coefficient, denominator] := values.toList | throw .invalid
  let num ← adapt phaseNumerator.getStr?
  let exp ← adapt phaseExponent.getNat?
  let phase : RInfScalar.Phase ← match num, exp with
    | "0", 0 => pure ⟨0,0⟩
    | "1", 3 => pure ⟨1,3⟩
    | "1", 2 => pure ⟨1,2⟩
    | "3", 3 => pure ⟨3,3⟩
    | _, _ => throw .invalid
  let numerator ← readNumerator (← adapt coefficient.getStr?)
  let exponent ← adapt denominator.getNat?
  guard (exponent ≤ Exact.maxExponent) .limit
  guard (exponent == 0 || numerator % 2 != 0)
  return (RInfScalar.legacyPhases.toList.idxOf phase, ⟨phase,⟨numerator,exponent⟩⟩)

private def readScalar (value : Json) : WorkM Scalar := do
  let values ← adapt value.getArr?
  guard (values.size ≤ 4)
  let indexed ← values.toList.mapM readTerm
  let keys := indexed.map Prod.fst
  guard ((keys.zipWith (fun a b => decide (a < b)) keys.tail).all id)
  let terms := indexed.map Prod.snd
  let coefficient := RInfScalar.legacyBasisCoefficient terms
  -- This reference inverse accepts wider sparse inputs than checkedToLegacy's
  -- word wire and still checks every resulting executable coordinate.
  let mapped ← lift ((RInfScalar.legacyInverseReference
    (coefficient 0) (coefficient 1) (coefficient 2) (coefficient 3)).mapError fun _ => .limit)
  let coordinate (entry : RInfScalar.Coefficient) : Coefficient :=
    ⟨entry.numerator,entry.exponent⟩
  let scalar : Scalar := ⟨coordinate mapped.a,coordinate mapped.b,coordinate mapped.c,coordinate mapped.d⟩
  guard (Exact.Scalar.valid scalar) .limit
  return scalar

def readMatrixValue (value : Json) : WorkM Matrix := do
  guard ((← get) ≤ exactWorkLimit) .limit
  fields value ["format","version","domain","rows","cols","entries"]
  guard ((← adapt ((← field value "format").getStr?)) == "qleisli.finite-matrix" &&
    (← adapt ((← field value "version").getNat?)) == 2 &&
    (← adapt ((← field value "domain").getStr?)) == "rinfty-dyadic")
  let rows ← adapt ((← field value "rows").getNat?)
  let cols ← adapt ((← field value "cols").getNat?)
  guard (Exact.matrixValid rows cols) .limit
  let entries ← adapt ((← field value "entries").getArr?)
  guard (entries.size == rows * cols)
  exactWork (Exact.charge (4 * entries.size))
  let decoded ← entries.toList.mapM readScalar
  lift (arithmetic (Exact.Matrix.make rows cols decoded))

def readMatrix (text : String) : WorkM Matrix := do
  guard ((← get) ≤ exactWorkLimit) .limit
  readMatrixValue (← adapt (FiniteCodec.parse text))

private def matrix (entries : List Json) (cols : Nat := 1) : Json :=
  Json.mkObj [("format",toJson "qleisli.finite-matrix"),("version",toJson (2 : Nat)),
    ("domain",toJson "rinfty-dyadic"),("rows",toJson (1 : Nat)),("cols",toJson cols),
    ("entries",toJson entries)]

private def term (phaseNumerator : String) (phaseExponent : Nat)
    (numerator : String) (denominator : Nat) : Json :=
  toJson [toJson phaseNumerator,toJson phaseExponent,toJson numerator,toJson denominator]

private def observed (terms : List Json) : Option (List Scalar) :=
  ((readMatrix (matrix [toJson terms]).compress).run 4).1.toOption.map (·.entries)

private def errorOf (result : Except Finite.Error Matrix) : Option Finite.Error :=
  match result with
  | .error error => some error
  | .ok _ => none

private def refusal (terms : List Json) : Option Finite.Error :=
  errorOf ((readMatrix (matrix [toJson terms]).compress).run 4).1

private def one := term "0" 0 "1" 0
private def eighth := term "1" 3 "1" 0
private def hadamard := [term "1" 3 "1" 1,term "3" 3 "-1" 1]

#guard observed [] == some [Scalar.zero]
#guard observed [one] == some [Scalar.one]
#guard observed hadamard == some [⟨.integer 0,⟨1,1⟩,.integer 0,.integer 0⟩]
#guard (((readMatrix (matrix [toJson hadamard,Json.arr #[]] 2).compress).run 8).1.toOption.map
    (·.entries)) == some [⟨.integer 0,⟨1,1⟩,.integer 0,.integer 0⟩,Scalar.zero]
#guard ((readMatrix (matrix [toJson hadamard,Json.arr #[]] 2).compress).run 8).2 == 0

private def oppositeScale : List Json :=
  [term "0" 0 (toString Exact.minNumerator) 0,
   term "1" 3 (toString (1 - (2 : Int)^253)) 126,
   term "1" 2 (toString Exact.maxNumerator) 0,
   term "3" 3 (toString (1 + (2 : Int)^253)) 126]

-- The old finite profile can express all four coordinates. An i128 or
-- i64 bound on intermediate sparse numerators would refuse this matrix.
def boundaryValue : Scalar :=
  ⟨.integer Exact.minNumerator,.integer Exact.minNumerator,
    .integer Exact.maxNumerator,⟨1,126⟩⟩

#guard observed oppositeScale == some [boundaryValue]

#guard refusal [one,one] == some .invalid
#guard refusal [eighth,one] == some .invalid
#guard refusal [term "1" 4 "1" 0] == some .invalid
#guard refusal [term "01" 3 "1" 0] == some .invalid
#guard refusal [term "0" 0 "-0" 0] == some .invalid
#guard refusal [term "0" 0 "0" 0] == some .invalid
#guard refusal [term "0" 0 "01" 0] == some .invalid
#guard refusal [term "0" 0 "+1" 0] == some .invalid
#guard refusal [term "0" 0 "2" 1] == some .invalid
#guard refusal [term "0" 0 (toString ((2 : Nat)^255)) 0] == some .limit
#guard refusal [term "0" 0 (toString ((2 : Nat)^127)) 0] == some .limit
#guard refusal [term "0" 0 "1" 127] == some .limit
#guard refusal [term "1" 3 "1" 126] == some .limit
#guard errorOf ((readMatrix (matrix [toJson [one]] 2).compress).run 8).1 == some .invalid
#guard errorOf ((readMatrix (matrix [] 0).compress).run 8).1 == some .limit
#guard errorOf ((readMatrix (matrix [toJson [one]]).compress).run 3).1 == some (.arithmetic .workLimit)
#guard errorOf ((readMatrix (matrix [toJson [one]]).compress).run (exactWorkLimit + 1)).1 == some .limit

private def oldWire :=
  let one := Json.mkObj [("numerator",toJson "1"),("denominator_bits",toJson (0 : Nat))]
  let zero := Json.mkObj [("numerator",toJson "0"),("denominator_bits",toJson (0 : Nat))]
  (Json.mkObj [("format",toJson "qleisli.finite-matrix"),("version",toJson (1 : Nat)),
    ("domain",toJson "zeta8-dyadic-v1"),("rows",toJson (1 : Nat)),("cols",toJson (1 : Nat)),
    ("entries",toJson [[one,zero,zero,zero]])]).compress

#guard ((FiniteCodec.readMatrix oldWire).run 4).1.toOption.map (·.entries) == some [Scalar.one]
#guard errorOf ((readMatrix oldWire).run 4).1 == some .invalid
#guard errorOf ((readMatrix ("{\"cols\":1," ++ (matrix [toJson [one]]).compress.drop 1)).run 4).1 ==
  some .invalid
#guard errorOf ((readMatrix ((matrix [toJson [one]]).compress ++ "null")).run 4).1 == some .invalid

#print axioms readMatrix

end QleisliKernel.Protocol.SparseMatrixCodec


/-- The same checked-in bytes are required by the Rust codec and read here.
The expected coordinates are independent of the sparse basis conversion. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected the shared sparse matrix fixture")
  let input ← IO.FS.readFile path
  let coords : List QleisliKernel.Semantics.Exact.Coefficient :=
    [⟨QleisliKernel.Exact.minNumerator,0⟩,⟨QleisliKernel.Exact.maxNumerator,0⟩,
      ⟨QleisliKernel.Exact.maxNumerator,126⟩,⟨1,126⟩,⟨-5,125⟩,⟨3,1⟩,⟨0,0⟩]
  let mixed : List QleisliKernel.Semantics.Exact.Scalar :=
    coords.flatMap fun b => coords.map fun d =>
      ⟨⟨QleisliKernel.Exact.maxNumerator,50⟩,b,⟨QleisliKernel.Exact.minNumerator,0⟩,d⟩
  let entries := QleisliKernel.Protocol.SparseMatrixCodec.boundaryValue :: .zero :: mixed
  let expected : QleisliKernel.Semantics.Exact.Matrix := ⟨1,entries.length,entries⟩
  let (result,left) := (QleisliKernel.Protocol.SparseMatrixCodec.readMatrix input).run (4 * entries.length)
  if result.toOption == some expected && left == 0 then return 0
  throw (IO.userError "sparse matrix fixture changed its exact value, shape or work")
