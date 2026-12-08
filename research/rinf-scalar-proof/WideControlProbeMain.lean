import WideControlProbe

/-! Standalone entry point for the matrix replay.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

open QleisliKernel in
def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["--report-matrices"] =>
    let bytes ← PeerWire.readStdin Protocol.VerificationRequest.maxInputBytes
    Hierarchical.WideControlProbe.reportMatrices bytes
  | _ => Cli.runWith Hierarchical.WideControlProbe.reply arguments
