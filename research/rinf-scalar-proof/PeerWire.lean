import QleisliKernel.RInfScalar
import Protocol.Product

/-! Shared transport for the native scalar compatibility experiments.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace PeerWire

def readBytes (path : String) : IO ByteArray :=
  IO.FS.withFile path .read fun handle => handle.read (256 * 1024 + 1)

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
