/- Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
import RuntimeTapeDirectSum
import ProtectedClean
import ProtectedProgram
import StructuralComputedResources
import WorkspaceTargetAction
import RuntimeWorkspaceRestoration
import ControlledWorkspace
import ProtectedObserving
import TerminalPlacement
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.CSimpAttr
import Lean.Elab.Command

/-!
Audit the compiled modules in this package. Their declarations live in
multiple namespaces, including Qleisli namespaces shared with the parent
package. Module ownership also identifies private and generated helpers.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[`RuntimeTapeDirectSum, `ProtectedClean, `ProtectedProgram,
    `StructuralComputedResources, `WorkspaceTargetAction, `RuntimeWorkspaceRestoration,
    `ControlledWorkspace, `ProtectedObserving, `TerminalPlacement]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut seen : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless roots.any (·.isPrefixOf owner) do continue
    seen := seen.insert owner
    checked := checked + 1
    if info.isUnsafe then throwError "{name}: unsafe application declaration"
    if info.isPartial then throwError "{name}: partial application declaration"
    if (Compiler.getImplementedBy? env name).isSome then
      throwError "{name}: implemented_by replacement"
    if (getExternAttrData? env name).isSome then
      throwError "{name}: extern implementation"
    if Compiler.hasCSimpAttribute env name then
      throwError "{name}: compiler-simplification replacement"
    if let .axiomInfo _ := info then throwError "{name}: application project axiom"
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on forbidden axiom {axiomName}"
  for root in roots do
    unless seen.contains root do throwError "No declarations audited for {root}"
  for moduleName in env.header.moduleNames do
    if roots.any (·.isPrefixOf moduleName) then
      IO.println s!"application-module {moduleName}"
  logInfo m!"Audited {checked} QPTL application declarations"
