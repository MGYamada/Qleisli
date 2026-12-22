import Protocol.StructuralLowering
import QleisliKernel.SourceTypes.OwnerFlow

/-! Ordered logical owner paths and the effects of the literal instructions
in each validated occurrence. A quantum port is present even when its basis
has no axes. Classical slots never stand in for a quantum port.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.SourceUsage
open SourceTypes SourceEffectClosure GenericValues Semantics.SymbolicBasis
open StructuralLowering

inductive LinkFailure where
  | shape | access | effect | provider | interval | unsupported | capacity
  deriving BEq, DecidableEq, Repr

structure Owner where
  path : List Nat
  basis : Code
  token : Nat
  deriving BEq, DecidableEq, Repr

private def slots (value : Value) (root : List Nat) : Except LinkFailure (List (List Nat × Code)) := do
  let mut pending := [root]
  let mut result := []
  for atom in value do
    let path :: tail := pending | throw .shape
    pending := tail
    match atom with
    | .tuple n =>
      if n > 64 then throw .capacity
      pending := ((List.range n).map fun i => path ++ [i]) ++ tail
    | .owner basis => result := (path,basis) :: result
    | .ordinary _ => pure ()
  if !pending.isEmpty then throw .shape
  return result.reverse

private def attach (paths : List (List Nat × Code)) (ports : Ports) :
    Except LinkFailure (List Owner) := do
  let tokens := ports.filterMap fun
    | .classical _ => none
    | .quantum token => some token
  if paths.length != tokens.length || !decide tokens.Nodup then throw .shape
  return (paths.zip tokens).map fun ((path,basis),token) => ⟨path,basis,token⟩

def inputs (values : List Value) (ports : Ports) : Except LinkFailure (List Owner) := do
  let paths ← values.zipIdx.mapM fun (value,i) => slots value [i]
  attach paths.flatten ports

def outputs (value : Value) (ports : Ports) : Except LinkFailure (List Owner) := do
  attach (← slots value []) ports

theorem zero_width_input (token : Nat) :
    inputs [SourceOwners.quantumUnit] [.quantum token] = .ok [⟨[0],[.fixed .unit],token⟩] := by
  rfl

theorem missing_unit_owner : outputs SourceOwners.quantumUnit [] = .error .shape := by rfl

private def shape (trace : SourceOwners.Trace) (site : Site) (suffix : List Nat := []) :
    Except LinkFailure Value := do
  let some row := trace.shapes.find? (fun row =>
    row.declaration == site.frame.declaration && row.path == site.path ++ suffix) | throw .shape
  return row.value

private def loan (trace : SourceOwners.Trace) (site : Site) (name : String) (ctrl : Bool) :
    Except LinkFailure Value := do
  let actions := trace.events.filter (fun e =>
    e.declaration == site.frame.declaration && e.path == site.path)
  let [start,stop] := actions | throw .access
  if start.cell.name != name || start.cell != stop.cell ||
      start.action != .suspend ctrl || stop.action != .resume ctrl then throw .access
  return start.cell.value

private def primitive (trace : SourceOwners.Trace) (site : Site) (name : String) :
    Except LinkFailure (List Value) := do
  match name with
  | "bit" | "unit" => return []
  | "finish" | "basis" =>
    if (← shape trace site [0]) != SourceOwners.quantumUnit then throw .shape
    return [SourceOwners.quantumUnit]
  | "h" | "measure_z" | "discard" | "global_phase_eighth" => return [← shape trace site [0]]
  | "cnot" | "join" => return [← shape trace site [0],← shape trace site [1]]
  | _ => throw .unsupported

/-- Calls keep original parameter order. A transform adds its control at
the front. A dirty workspace's internal step acts on the joined owner,
while both owners remain distinct in the enclosing interface. -/
def owners (trace : SourceOwners.Trace) (events : List Event) (event : Event)
    (callee : Option Judgment.Signature) : Except LinkFailure (List Owner × List Owner) := do
  let bit := SourceOwners.quantumBit
  let site := event.site
  let result ← match event.kind with
    | .arm .. => pure SourceOwners.ordinaryUnit
    | _ => shape trace site
  let (arguments,returned) ← match event.kind with
    | .primitive name => pure (← primitive trace site name,result)
    | .invoke .. | .provider .. | .inversePhase .. => do
      let some target := callee | throw .provider
      if target.result != result then throw .shape
      pure (target.ports,result)
    | .transformed mode .. => do
      let some target := callee | throw .provider
      let ctrl := mode == .controlled
      if result != (if ctrl then .tuple 2 :: bit ++ target.result else target.result) then throw .shape
      pure (if ctrl then bit :: target.ports else target.ports,result)
    | .access _ owner ctrl => do
      let value ← loan trace site owner ctrl
      pure ([value],value)
    | .coherent _ => do
      let [.tuple 2,.owner [.fixed .bit],.owner basis] := result | throw .shape
      pure ([bit,[.owner basis]],result)
    | .arm .. | .conditional | .staticChoice .. => pure ([],result)
    | .fold .. => pure ([← shape trace site [0]],result)
    | .workspace dirty => pure (if dirty then [bit,bit] else [bit],result)
    | .workspaceUse _ => do
      let some parent := site.frame.caller.bind (events[·]?) | throw .interval
      let .workspace dirty := parent.kind | throw .interval
      let value := if dirty then [.owner [.fixed .pair,.fixed .bit,.fixed .bit]] else bit
      pure ([value],value)
  return (← inputs arguments event.inputs,← outputs returned event.outputs)

def interval {s} (d : SourceJudgment.Derivation s) (event : Event) :
    Except LinkFailure (List Semantics.Observation.Op) := do
  let some program := d.input.value.artifact.programs[event.block.program]? | throw .interval
  let mut block := program.operations
  for (index,choice) in event.block.branches do
    let some (.branch _ yes no _ _) := block[index]? | throw .interval
    block := if choice then yes else no
  if event.start > event.stop || event.stop > block.length then throw .interval
  return (block.drop event.start).take (event.stop-event.start)

/-- In this fragment every active lift is a checked Unit-to-Bit basis
preparation. The structural reader excludes other lifts and validates the
workspace and provider operations separately. No effect field is read. -/
def observed : Nat → List Semantics.Observation.Op → Except LinkFailure Semantics.Raw.Effect :=
  Nat.rec (fun _ => throw .capacity) (fun _ next operations =>
    operations.foldlM (fun total op => do
      let current ← match op with
        | .measure .. | .discard .. => pure Semantics.Raw.Effect.observe
        | .pure (.liftBasis ..) => pure .iso
        | .constant .. | .pure (.packUnit ..) | .pure (.unpackUnit ..)
        | .pure (.gate ..) | .pure (.cnot ..) | .pure (.join ..) | .pure (.split ..)
        | .pure (.applyUnitary ..) | .pure (.certifiedCompute ..) => pure .unitary
        | .branch _ left right _ _ => pure (SourceEffect.join (← next left) (← next right))
        | _ => throw .unsupported
      return SourceEffect.join total current) .unitary)

end QleisliKernel.Protocol.SourceUsage
