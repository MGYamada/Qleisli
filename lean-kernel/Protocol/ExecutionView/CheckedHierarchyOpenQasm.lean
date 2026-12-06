import Protocol.ExecutionView.CheckedHierarchyEquivalence
import QleisliKernel.Qirf.EngineeringOpenQasmGate

/-! Exact realization and literal resource bounds for a checked pure hierarchy.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.ExecutionView.CheckedHierarchyOpenQasm

open QleisliKernel.Protocol.ExecutionView.Gate CoefficientParadigm QleisliKernel.Hierarchical
open CheckedHierarchyEquivalence (SideInput Side SideBinding boundary checkSide checkSide_binding)
open Target.CanonicalOpenQasm (GateCounts)
open Qirf.EngineeringOpenQasmGate (Block Ports CheckedBlock checkBlock circuit)
open Finite (circuitMatrix)
open SourceTypes.NaturalAffine (witness)
open Qirf.RuntimeInterval (Computed)

def profile : String := "openqasm3-canonical-ordered-gate-r8-v1"

structure Input where
  paradigm : Paradigm
  source : SideInput
  target : ByteArray
  limits : GateCounts

def read (bytes : ByteArray) : Except Gate.Error Input := do
  let envelope ← Packet.read bytes
  if envelope.scope != .execution || envelope.original.extract 0 4 != "QHT1".toUTF8 then
    throw .packet
  let paradigm ← match Packet.u32 envelope.original 4 with
    | 0 => pure Paradigm.r3
    | 1 => pure Paradigm.rInfinity
    | _ => throw .packet
  let limits := ⟨Packet.u32 envelope.original 8,Packet.u32 envelope.original 12⟩
  let (source,target) ← CheckedHierarchyEquivalence.splitAtLength envelope.original 16
  return ⟨paradigm,⟨source,envelope.graph⟩,target,limits⟩

def ports : Ports → Array (Artifact.Basis × Array Nat)
  | .one => #[(#[.bit],#[0])]
  | .two => #[(#[.tuple 2,.bit,.bit],#[0,1])]

def readAction (target : Block) : Finite.WorkM SparseControlAccess.Matrix := do
  let actual ← circuitMatrix [] (circuit target.ports target.instructions)
  SparseControlAccess.fromFinite actual

structure CheckedTarget (input : Input) (source : Side) where
  literal : CheckedBlock input.target input.limits
  ordered : boundary source.packet.request.interface = (ports literal.block.ports,ports literal.block.ports)
  action : SparseControlAccess.Matrix
  actionRead : Computed (readAction literal.block) action
  exactOperator : SparseControlAccess.Matrix.Equal source.action action

def checkTarget (input : Input) (source : Side) : Finite.WorkM (CheckedTarget input source) := do
  let literal ← checkBlock input.target input.limits
  if ordered : boundary source.packet.request.interface = (ports literal.block.ports,ports literal.block.ports) then
    let action ← witness (readAction literal.block)
    let exactOperator ← SparseControlAccess.checkEqual source.action action.val
    return ⟨literal,ordered,action.val,action.property,exactOperator⟩
  else throw .request

structure Checked where
  input : Input
  source : Side
  target : CheckedTarget input source

def run (bytes : ByteArray) : CheckM Checked := do
  let input ← lift (read bytes)
  let source ← checkSide input.source input.paradigm
  return ⟨input,source,← native (checkTarget input source)⟩

theorem run_binding (bytes : ByteArray) (checked : Checked) (work left : Nat)
    (ok : (run bytes).run work = (.ok checked,left)) :
    ∃ middle, read bytes = .ok checked.input ∧
      SideBinding checked.input.source checked.input.paradigm checked.source work middle ∧
      (checkTarget checked.input checked.source).run middle = (.ok checked.target,left) := by
  obtain ⟨input,start,framed,h⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨source,middle,verified,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨target,finish,realized,h⟩ := bind_success _ _ _ _ _ h
  have final : checked = ⟨input,source,target⟩ ∧ left = finish := by
    cases h
    exact ⟨rfl,rfl⟩
  rcases final with ⟨rfl,rfl⟩
  obtain ⟨parsed,rfl⟩ := lift_success _ _ _ _ framed
  exact ⟨middle,parsed,checkSide_binding _ _ _ _ _ verified,native_success _ _ _ _ realized⟩

#print axioms run_binding

end QleisliKernel.Protocol.ExecutionView.CheckedHierarchyOpenQasm
