import FamilyReplay
import CheckProposals
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.CSimpAttr
import Lean.Compiler.NoncomputableAttr
import Lean.Elab.Command

/-! Build-time audit of the prototype's compiled declarations, including
private/generated helpers. The production kernel keeps its own audit.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

open Lean

namespace FamilyAudit

def check : CoreM Unit := do
  let env ← getEnv
  let some root := env.getModuleIdx? `FamilyReplay | throwError "missing replay root"
  let names := (env.header.moduleData[root]!.imports.map (·.module)).filter (· != `Init)
  let required := #[`FamilyInduction, `RegisterAction, `InitZero, `FlipAll, `FamilyTests,
    `SurfaceFixture, `SurfaceCircuit, `SurfaceProjector, `SurfaceWord, `SurfaceHistory,
    `SurfaceSpace, `SurfaceTime, `SurfacePublic, `SurfaceCode, `SurfaceWitness,
    `SurfaceLogical, `SurfaceMutations, `SurfaceProof]
  for name in required do
    unless names.contains name do throwError "missing required proof module {name}"
  let modules := names.push `CheckProposals
  for name in modules do
    let some idx := env.getModuleIdx? name | throwError "missing module {name}"
    for dep in env.header.moduleData[idx]!.imports do
      let allowed := if name == `CheckProposals then
        #[`Init, `FamilyTests, `Protocol.Qirf].contains dep.module
      else
        names.contains dep.module || (`Init).isPrefixOf dep.module ||
          (`Std).isPrefixOf dep.module || (`QleisliKernel).isPrefixOf dep.module
      unless allowed do
        throwError "{name}: unexpected proof dependency {dep.module}"
  for name in #[``FamilyInduction.recursion, ``FamilyInduction.fold, ``FamilyInduction.runFold_spec,
      ``FamilyInduction.IsInstance.transfer, ``FamilyInduction.squarePower_meaning,
      ``FamilyInduction.Register.init_zero, ``FamilyInduction.Register.flip_all,
      ``FamilyInduction.Tests.zero_bound, ``FamilyInduction.Tests.flip_bound,
      ``FamilyInduction.Tests.unchanged_fails,
      ``FamilyInduction.Surface.circuit_layout, ``FamilyInduction.Surface.normalized_readout,
      ``FamilyInduction.Surface.local_instrument, ``FamilyInduction.Surface.P_mul,
      ``FamilyInduction.Surface.P_complete, ``FamilyInduction.Surface.one_round,
      ``FamilyInduction.Surface.run_invariant, ``FamilyInduction.Surface.nonzero_history,
      ``FamilyInduction.Surface.step_flag, ``FamilyInduction.Surface.complete_instrument,
      ``FamilyInduction.Surface.unbound,
      ``FamilyInduction.Surface.public_instrument, ``FamilyInduction.Surface.instance_instrument,
      ``FamilyInduction.Surface.code_space, ``FamilyInduction.Surface.encoded_instrument,
      ``FamilyInduction.Surface.nonzero_first, ``FamilyInduction.Surface.Tests.single_bound,
      ``FamilyInduction.Surface.Tests.reject_X, ``FamilyInduction.Surface.Tests.reject_Z,
      ``FamilyInduction.Surface.Tests.reject_forget_Z] do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing family theorem {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut seen : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[idx]!
    unless modules.contains origin do continue
    seen := seen.insert origin
    count := count + 1
    if hasInitAttr env name || isIOUnitInitFn env name || info.isUnsafe ||
        info.isPartial || isNoncomputable env name || Compiler.hasCSimpAttribute env name ||
        (Compiler.getImplementedBy? env name).isSome || (getExternAttrData? env name).isSome then
      throwError "{name}: unsupported executable declaration"
    if let .axiomInfo _ := info then throwError "{name}: project axiom"
    for dep in ← collectAxioms name do
      unless allowed.contains dep do throwError "{name}: forbidden axiom {dep}"
  for name in modules do
    unless seen.contains name do throwError "no declarations audited for {name}"
  logInfo m!"Audited {count} family declarations in {seen.size} modules"

end FamilyAudit

run_cmd Lean.Elab.Command.liftCoreM FamilyAudit.check
