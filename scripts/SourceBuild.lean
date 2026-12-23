import Lake
import Lake.CLI.Build
import Lake.Load.Workspace

/-!
Run Lake's own workspace build with the audited command frontend at the
module-compilation boundary. The Lean installation and project stay intact.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/

open Lean Lake

def main (args : List String) : IO Unit := do
  let tool :: targets := args | throw <| IO.userError "missing audited frontend"
  let install ← LeanInstall.get (← findSysroot)
  unless install.githash == Lean.githash && !install.customCc &&
      install.cc == install.binDir / "clang" do
    throw <| IO.userError "unexpected toolchain or C compiler"
  let env ← IO.ofExcept (← (Lake.Env.compute (LakeInstall.ofLean install)
    {install with lean := tool} none (some true)).toBaseIO)
  let some ws ← (loadWorkspace {
    lakeEnv := env, wsDir := ← IO.currentDir, updateToolchain := false
  }).toBaseIO | throw <| IO.userError "invalid kernel workspace"
  let specs ← IO.ofExcept (← (parseTargetSpecs ws targets).toBaseIO)
  unless !specs.isEmpty && specs.all (·.buildable) do
    throw <| IO.userError "invalid kernel build targets"
  ws.runBuild (buildSpecs specs) { showSuccess := true, failFast := true }
