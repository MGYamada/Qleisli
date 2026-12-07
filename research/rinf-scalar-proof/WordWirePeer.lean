import PeerWire

/-! A native peer that uses the existing word-profile scalar reader.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

open QleisliKernel.RInfScalar

def main : List String → IO UInt32
  | ["wire-profile"] => PeerWire.advertise "word"
  | ["round-trip", path] => do
    PeerWire.writeResult ((decodeBytes (← PeerWire.readBytes path)).map encodeBytes)
  | _ => PeerWire.writeResult (.error Error.invalidWire)
