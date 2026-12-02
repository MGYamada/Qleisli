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

def main : IO Unit := do
  let fixtures : System.FilePath := "../tests/fixtures/rinf_scalar"
  let left ← IO.FS.readFile (fixtures / "left.wire")
  let right ← IO.FS.readFile (fixtures / "right.wire")
  let expected ← IO.FS.readFile (fixtures / "sum.wire")
  let a ← requireOk (decode left)
  let b ← requireOk (decode right)
  require (encode a == left && encode b == right) "Wrong wire round trip"
  let sum ← requireOk (checkedAdd a b)
  let rev ← requireOk (checkedAdd b a)
  require (encode sum == expected && encode rev == expected) "Wrong canonical sum"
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
  let support (coefficient : Nat) := String.join
    ("rinfty-sparse-v1\n4096\n" :: (List.range 4096).map (fun index =>
      s!"{index * 2 + 1} 14 {coefficient} 0\n"))
  let full ← requireOk (decode (support 1))
  let fullSum ← requireOk (checkedAdd full full)
  require (encode fullSum == support 2) "Wrong sum at the support limit"
  for wire in ["rinfty-sparse-v1\n0", "rinfty-sparse-v1\n0\r\n", "rinfty-sparse-v1\n00\n",
      "rinfty-sparse-v1\n0\n\n", "rinfty-sparse-v1\n1\n", "rinfty-sparse-v1\n1\n0 0 -0 0\n",
      "rinfty-sparse-v1\n1\n0 0 2 1\n", "rinfty-sparse-v1\n1\n0 2 1 0\n",
      "rinfty-sparse-v1\n1\n1 1 1 0\n", "rinfty-sparse-v1\n1\n2 4 1 0\n",
      "rinfty-sparse-v1\n2\n3 4 1 0\n5 5 1 0\n", "rinfty-sparse-v1\n2\n1 3 1 0\n1 3 -1 0\n"] do
    expectError (decode wire) .invalidWire
  for wire in ["rinfty-sparse-v1\n4097\n", "rinfty-sparse-v1\n1\n1 1000001 1 0\n",
      "rinfty-sparse-v1\n1\n0 0 9223372036854775808 0\n"] do
    expectError (decode wire) .capacity
