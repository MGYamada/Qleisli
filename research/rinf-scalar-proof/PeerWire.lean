import QleisliKernel.RInfScalar
import Protocol.Product

/-! Shared transport for the native scalar compatibility experiments.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace PeerWire

def readBytes (path : String) : IO ByteArray :=
  IO.FS.withFile path .read fun handle => handle.read (256 * 1024 + 1)

def readStdin (maximum : Nat) : IO ByteArray := do
  let input ← IO.getStdin
  let mut bytes := ByteArray.empty
  for _ in [:maximum + 1] do
    let chunk ← input.read (min 4096 (maximum + 1 - bytes.size)).toUSize
    if chunk.isEmpty then return bytes
    bytes := bytes ++ chunk
    if bytes.size > maximum then return bytes
  return bytes

def writeResult {ε : Type} [Repr ε] : Except ε ByteArray → IO UInt32
  | .ok bytes => do
    (← IO.getStdout).write bytes
    return 0
  | .error failure => do
    IO.eprintln (repr failure)
    return 1

def advertise (profile : String) : IO UInt32 := do
  (← IO.getStdout).putStr s!"{QleisliKernel.Protocol.productVersion}\n{profile}\n"
  return 0

end PeerWire
