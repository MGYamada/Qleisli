import WideControlProbe

/-! Paired-package rehearsal entry point for the wide dispatcher.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

open QleisliKernel in
def main (arguments : List String) : IO UInt32 :=
  Cli.runWith Hierarchical.WideControlProbe.reply arguments
