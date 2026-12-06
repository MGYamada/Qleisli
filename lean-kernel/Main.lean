import Protocol.ExecutionView.CheckedContract
import Protocol.ExecutionView.CheckedCaller
import Protocol.ExecutionView.CheckedHierarchy
import Protocol.ExecutionView.Contracts
import Cli.Finite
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

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--verify-request"] => QleisliKernel.Cli.runVerificationRequest
  | ["--verify-request-stream"] => QleisliKernel.Cli.runVerificationStream
  | [artifact, requirement] =>
    if (QleisliKernel.Protocol.NativeContext.Mode.parse artifact).isSome then
      QleisliKernel.Cli.usage
    else QleisliKernel.Cli.run artifact requirement
  | ["--phase-layout", artifact, requirement] => QleisliKernel.Cli.runPhaseLayout artifact requirement
  | ["--layout-dag", artifact, requirement] => QleisliKernel.Cli.runLayoutDag artifact requirement
  | ["--layout", artifact, requirement] => QleisliKernel.Cli.runLayout artifact requirement
  | ["--phase-dag", artifact, requirement] => QleisliKernel.Cli.runDag artifact requirement
  | _ => QleisliKernel.Cli.usage
