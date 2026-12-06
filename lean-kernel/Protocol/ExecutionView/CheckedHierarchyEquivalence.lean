import Protocol.ExecutionView.CheckedHierarchyCoefficient

/-! Exact equality of two independently checked finite-width hierarchy bodies.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.ExecutionView.CheckedHierarchyEquivalence

open _root_.QleisliKernel.Protocol.ExecutionView.Gate CoefficientParadigm QleisliKernel.Hierarchical
open CheckedHierarchy.Modes (Core Inspected)

structure SideInput where
  original : ByteArray
  view : ByteArray

structure Input where
  paradigm : Paradigm
  source : SideInput
  output : SideInput

def splitAtLength (bytes : ByteArray) (offset : Nat) :
    Except Gate.Error (ByteArray × ByteArray) := do
  let start := offset + 4
  let endAt := start + Packet.u32 bytes offset
  if start ≥ endAt || endAt ≥ bytes.size then throw .packet
  return (bytes.extract start endAt, bytes.extract endAt bytes.size)

/-- The two payloads and the two independently walked views have separate
length prefixes inside the one execution envelope. -/
def readPair (tag bytes : ByteArray) : Except Gate.Error Input := do
  let input ← Packet.read bytes
  if input.scope != .execution || input.original.extract 0 4 != tag ||
      input.graph.extract 0 4 != "QHG1".toUTF8 then throw .packet
  let paradigm ← match Packet.u32 input.original 4 with
    | 0 => pure Paradigm.r3
    | 1 => pure Paradigm.rInfinity
    | _ => throw .packet
  let (source,output) ← splitAtLength input.original 8
  let (sourceView,outputView) ← splitAtLength input.graph 4
  return ⟨paradigm,⟨source,sourceView⟩,⟨output,outputView⟩⟩

def read (bytes : ByteArray) : Except Gate.Error Input :=
  readPair "QHE1".toUTF8 bytes

private def requestPacket : Core → Except Gate.Error Protocol.Hierarchical.RootPacket
  | .request packet _ => .ok packet
  | _ => .error .packet

structure Side where
  inspected : Inspected
  packet : Protocol.Hierarchical.RootPacket
  action : SparseControlAccess.Matrix

private def reconstruct (packet : Protocol.Hierarchical.RootPacket) :
    Finite.WorkM SparseControlAccess.Matrix :=
  SparseControlAccess.action HierarchicalFinite.readLeaf packet.artifact
    packet.artifact.entry.implementation

def chargeAdmission (core : Core) : Finite.WorkM Unit :=
  Finite.exactWork (Exact.charge (CheckedHierarchyCoefficient.visits core))

def checkSide (input : SideInput) (paradigm : Paradigm) : CheckM Side := do
  let result ← CheckedHierarchy.Modes.checkMode .request input.original input.view true
  let packet ← lift (requestPacket result.core)
  native (chargeAdmission result.core)
  guard (CheckedHierarchyCoefficient.coreAdmitted paradigm result.core) .coefficientDomain
  let action ← native (reconstruct packet)
  return ⟨result,packet,action⟩

structure SideBinding (input : SideInput) (paradigm : Paradigm) (side : Side)
    (work left : Nat) : Prop where
  verified : ∃ after admission,
    (CheckedHierarchy.Modes.checkMode .request input.original input.view true).run work =
      (.ok side.inspected,after) ∧ (chargeAdmission side.inspected.core).run after = (.ok (),admission) ∧
      (reconstruct side.packet).run admission = (.ok side.action,left)
  original : ∃ structural,
    side.inspected.core = .request side.packet structural
  admission : CheckedHierarchyCoefficient.coreAdmitted paradigm side.inspected.core = true

theorem checkSide_binding (input : SideInput) (paradigm : Paradigm) (side : Side)
    (work left : Nat) (ok : (checkSide input paradigm).run work = (.ok side,left)) :
    SideBinding input paradigm side work left := by
  obtain ⟨verified,a,hv,h⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨packet,b,hp,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨charged,c,hc,h⟩ := bind_success _ _ _ _ _ h
  cases charged
  obtain ⟨_,d,hd,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨action,e,ha,h⟩ := bind_success _ _ _ _ _ h
  have parsed := lift_success _ _ _ _ hp
  have domain := guard_success _ _ _ _ hd
  have equality : side = ⟨verified,packet,action⟩ ∧ left = e := by cases h; exact ⟨rfl,rfl⟩
  rcases equality with ⟨rfl,rfl⟩
  have s := parsed.2
  have t := domain.2
  subst b
  subst d
  refine ⟨⟨a,c,hv,native_success _ _ _ _ hc,native_success _ _ _ _ ha⟩,?_,domain.1⟩
  cases shape : verified.core <;> simp [shape,requestPacket] at parsed
  next structural =>
    obtain ⟨rfl,_⟩ := parsed
    exact ⟨structural,rfl⟩

/-- Owner identities are scoped to an original artifact. Keep each port's
complete basis tree and ordered axes when comparing the two interfaces. -/
def boundary (interface : Artifact.Interface) :
    Array (Artifact.Basis × Array Nat) × Array (Artifact.Basis × Array Nat) :=
  let ports := fun side : Artifact.Side =>
    side.quantum.map fun port => (port.basis, port.axes)
  (ports interface.inputs, ports interface.outputs)

structure Checked where
  paradigm : Paradigm
  source : Side
  output : Side
  sameBoundary : boundary source.packet.request.interface = boundary output.packet.request.interface
  exactOperator : SparseControlAccess.Matrix.Equal source.action output.action

private def compare (input : Input) : CheckM Checked := do
  let source ← checkSide input.source input.paradigm
  let output ← checkSide input.output input.paradigm
  if same : boundary source.packet.request.interface = boundary output.packet.request.interface then
    let exactOperator ← native (SparseControlAccess.checkEqual source.action output.action)
    return ⟨input.paradigm,source,output,same,exactOperator⟩
  else throw (.native .request)

def run (bytes : ByteArray) : CheckM Checked := do
  compare (← lift (read bytes))

theorem run_binding (bytes : ByteArray) (checked : Checked) (work left : Nat)
    (ok : (run bytes).run work = (.ok checked,left)) :
    ∃ input middle after,
      read bytes = .ok input ∧ checked.paradigm = input.paradigm ∧
      SideBinding input.source input.paradigm checked.source work middle ∧
      SideBinding input.output input.paradigm checked.output middle after ∧
      (SparseControlAccess.checkEqual checked.source.action checked.output.action).run after =
        (.ok checked.exactOperator,left) := by
  obtain ⟨input,w,hi,h⟩ := bind_success _ _ _ _ _ ok
  have parsed := lift_success _ _ _ _ hi
  have same := parsed.2
  subst w
  obtain ⟨source,middle,hs,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨output,after,ho,h⟩ := bind_success _ _ _ _ _ h
  split at h
  · rename_i boundary
    obtain ⟨equal,finish,he,h⟩ := bind_success _ _ _ _ _ h
    have equality : checked = ⟨input.paradigm,source,output,boundary,equal⟩ ∧ left = finish := by
      cases h
      exact ⟨rfl,rfl⟩
    rcases equality with ⟨rfl,rfl⟩
    exact ⟨input,middle,after,parsed.1,rfl,checkSide_binding _ _ _ _ _ hs,
      checkSide_binding _ _ _ _ _ ho,native_success _ _ _ _ he⟩
  · cases h

#print axioms run_binding

end QleisliKernel.Protocol.ExecutionView.CheckedHierarchyEquivalence
