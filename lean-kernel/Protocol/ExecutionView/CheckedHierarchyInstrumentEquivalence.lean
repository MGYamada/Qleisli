import Protocol.ExecutionView.CheckedHierarchyEquivalence

/-! Exact comparison of checked initialization, coherent action and ordered readout.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.ExecutionView.CheckedHierarchyInstrumentEquivalence

open QleisliKernel.Hierarchical
open _root_.QleisliKernel.Protocol.ExecutionView.Gate CoefficientParadigm CheckedHierarchy.Modes
open CheckedHierarchyEquivalence (Input SideInput chargeAdmission)

structure Side where
  inspected : Inspected
  packet : Protocol.Hierarchical.InstrumentPacket
  action : SparseControlAccess.Matrix

private def instrumentPacket : Core → Except Gate.Error Protocol.Hierarchical.InstrumentPacket
  | .instrument packet _ => .ok packet
  | _ => .error .packet

private def reconstruct (packet : Protocol.Hierarchical.InstrumentPacket) :
    Finite.WorkM SparseControlAccess.Matrix :=
  SparseControlAccess.action HierarchicalFinite.readLeaf packet.packet.artifact
    packet.packet.artifact.entry.implementation

def checkSide (input : SideInput) (paradigm : Paradigm) : CheckM Side := do
  let inspected ← checkMode .instrument input.original input.view true
  let packet ← lift (instrumentPacket inspected.core)
  native (chargeAdmission inspected.core)
  guard (CheckedHierarchyCoefficient.coreAdmitted paradigm inspected.core) .coefficientDomain
  let action ← native (reconstruct packet)
  return ⟨inspected,packet,action⟩

structure SideBinding (input : SideInput) (paradigm : Paradigm) (side : Side)
    (work left : Nat) : Prop where
  verified : ∃ after admission,
    (checkMode .instrument input.original input.view true).run work =
      (.ok side.inspected,after) ∧ (chargeAdmission side.inspected.core).run after = (.ok (),admission) ∧
      (reconstruct side.packet).run admission = (.ok side.action,left)
  original : ∃ structural, side.inspected.core = .instrument side.packet structural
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
  cases shape : verified.core <;> simp [shape,instrumentPacket] at parsed
  next structural =>
    obtain ⟨rfl,_⟩ := parsed
    exact ⟨structural,rfl⟩

-- Owner identifiers are local to each checked instrument.
structure Geometry where
  input : Array (Artifact.Basis × Array Nat)
  inputValues : Array Artifact.Basis
  fresh : Array (Artifact.Basis × Array Nat)
  coherentInput : Array (Artifact.Basis × Array Nat)
  coherentOutput : Array (Artifact.Basis × Array Nat)
  measured : Option (Array Nat)
  returned : Array (Artifact.Basis × Array Nat)
  returnedValues : Array Artifact.Basis
  deriving DecidableEq

def geometry (request : Instrument.Request) : Geometry :=
  let ports := fun (quantum : Array Artifact.QuantumPort) =>
    quantum.map fun port => (port.basis,port.axes)
  ⟨ports request.preparation.inputs.quantum, request.preparation.inputs.classical.map (·.basis),
    ports request.preparation.fresh, ports request.circuit.interface.inputs.quantum,
    ports request.circuit.interface.outputs.quantum, Readout.requestedAxes request.readout,
    ports request.outputs.quantum, request.outputs.classical.map (·.basis)⟩

structure Checked where
  paradigm : Paradigm
  source : Side
  output : Side
  sameGeometry : geometry source.packet.request = geometry output.packet.request
  exactOperator : SparseControlAccess.Matrix.Equal source.action output.action

private def compare (input : Input) : CheckM Checked := do
  let source ← checkSide input.source input.paradigm
  let output ← checkSide input.output input.paradigm
  if same : geometry source.packet.request = geometry output.packet.request then
    let exactOperator ← native (SparseControlAccess.checkEqual source.action output.action)
    return ⟨input.paradigm,source,output,same,exactOperator⟩
  else throw (.native .request)

def read (bytes : ByteArray) : Except Gate.Error Input :=
  CheckedHierarchyEquivalence.readPair "QHI1".toUTF8 bytes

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

end QleisliKernel.Protocol.ExecutionView.CheckedHierarchyInstrumentEquivalence
