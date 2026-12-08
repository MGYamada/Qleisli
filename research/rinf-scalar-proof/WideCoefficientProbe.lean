import WideCoefficient
import PeerWire

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0. -/

open QleisliKernel.Protocol
open QleisliKernel.RInfScalar

def main (arguments : List String) : IO UInt32 := do
  let dispatch ← match arguments with
    | ["--verify-request"] => pure WideCoefficient.reply
    | ["--verify-retained-request"] => pure VerificationRequest.reply
    | _ => return 2
  let input ← PeerWire.readStdin VerificationRequest.maxInputBytes
  let result := dispatch input
  IO.println (String.intercalate "\n" result.lines)
  return if result.success then 0 else 1
