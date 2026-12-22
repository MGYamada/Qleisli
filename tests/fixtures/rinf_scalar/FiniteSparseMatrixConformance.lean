import Protocol.FiniteCodec
import Lean.Data.Json
import QleisliKernel.RInfScalar

/-! Executable conformance for the version-2 finite matrix input (#458).
The envelope uses sparse dyadics in canonical cyclotomic phase order.
This fixture reads its R₃ restriction under the existing work bound.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0. -/
namespace QleisliKernel.Protocol.SparseMatrixCodec

open Lean QleisliKernel
open Semantics.Exact
open QleisliKernel.Finite (WorkM guard lift readOption exactWork arithmetic)

open QleisliKernel.Protocol.FiniteCodec (readMatrix)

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
#guard errorOf ((readMatrix (matrix [toJson [one]]).compress).run 3).1 == some (.arithmetic (.workLimit 4))
#guard errorOf ((readMatrix (matrix [toJson [one]]).compress).run (exactWorkLimit + 1)).1 == some .limit

private def oldWire :=
  let one := Json.mkObj [("numerator",toJson "1"),("denominator_bits",toJson (0 : Nat))]
  let zero := Json.mkObj [("numerator",toJson "0"),("denominator_bits",toJson (0 : Nat))]
  (Json.mkObj [("format",toJson "qleisli.finite-matrix"),("version",toJson (1 : Nat)),
    ("domain",toJson "zeta8-dyadic-v1"),("rows",toJson (1 : Nat)),("cols",toJson (1 : Nat)),
    ("entries",toJson [[one,zero,zero,zero]])]).compress

#guard errorOf ((readMatrix oldWire).run 4).1 == some .invalid
#guard errorOf ((readMatrix ("{\"cols\":1," ++ (matrix [toJson [one]]).compress.drop 1)).run 4).1 ==
  some .invalid
#guard errorOf ((readMatrix ((matrix [toJson [one]]).compress ++ "null")).run 4).1 == some .invalid

#print axioms QleisliKernel.Protocol.FiniteCodec.readMatrix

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
  let (result,left) := (QleisliKernel.Protocol.FiniteCodec.readMatrix input).run (4 * entries.length)
  unless result.toOption == some expected && left == 0 do
    throw (IO.userError "sparse matrix fixture changed its exact value, shape or work")
  let size := QleisliKernel.Exact.maxDimension
  let denseEntry := Lean.Json.parse "[[\"0\",0,\"1\",0],[\"1\",3,\"3\",0],[\"1\",2,\"1\",0],[\"3\",3,\"1\",0]]"
  let .ok denseEntry := denseEntry | throw (IO.userError "malformed dense entry")
  let dense := Lean.Json.mkObj
    [("format", Lean.toJson "qleisli.finite-matrix"), ("version", Lean.toJson (2 : Nat)),
     ("domain", Lean.toJson "rinfty-dyadic"), ("rows", Lean.toJson size),
     ("cols", Lean.toJson size), ("entries", .arr (Array.replicate (size * size) denseEntry))]
  let scalar : QleisliKernel.Semantics.Exact.Scalar := ⟨.integer 1,.integer 1,.integer 1,.integer 2⟩
  let (checked, remaining) :=
    (QleisliKernel.Protocol.FiniteCodec.readMatrix dense.compress).run (4 * size * size)
  let .ok result := checked | throw (IO.userError "maximum dense sparse matrix was refused")
  unless result.rows == size && result.cols == size && result.entries.length == size * size &&
      result.entries.all (· == scalar) && remaining == 0 do
    throw (IO.userError "maximum dense sparse matrix changed its exact value, shape or work")
  return 0
