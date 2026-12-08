import Protocol.ExecutionView.CheckedContract
import Protocol.ExecutionView.CheckedCaller
import Protocol.ExecutionView.CheckedHierarchy
import Protocol.ExecutionView.Contracts
import Cli.NativeContext
import Cli.Validity
import Cli.Hierarchical
import Cli.EngineeringPure
import Cli.EngineeringPureTensor
import Cli.EngineeringInstrument
import Cli.EngineeringOpenQasm
import Protocol.Product
import Protocol.ExecutionView.CheckedFinite
import Protocol.ExecutionView.CheckedQmatch
import Protocol.ExecutionView.QmatchV5
import Protocol.NativeContext.Bindings

/-! Unproved transport adapter for the existing experimental profiles.
Inputs remain untrusted until checked by the independently specified pure kernel.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

open QleisliKernel in
def main (args : List String) : IO UInt32 :=
  Cli.runWith Protocol.VerificationRequest.reply args
