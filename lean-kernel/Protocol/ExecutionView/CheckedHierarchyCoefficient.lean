import Protocol.ExecutionView.Native
import QleisliKernel.CoefficientParadigm

/-! Explicit coefficient admission for checked hierarchy requests.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.ExecutionView.CheckedHierarchyCoefficient

open _root_.QleisliKernel.Protocol.ExecutionView.Gate CoefficientParadigm Hierarchical.Artifact
open QleisliKernel.Hierarchical
open CheckedHierarchy.Modes (Core Inspected)

inductive Profile where
  | composition | control | fourier | instrument
  deriving DecidableEq, Repr

def Profile.mode : Profile → CheckedHierarchy.Modes.Mode
  | .composition => .request
  | .control => .controlRequest
  | .fourier => .fourier
  | .instrument => .instrument

def Profile.code : Profile → Nat
  | .composition => 0
  | .control => 1
  | .fourier => 2
  | .instrument => 3

def phaseAdmitted (paradigm : Paradigm) (j k : Nat) : Bool :=
  match RInfScalar.checkedPhase (Int.ofNat j) k with
  | .ok scalar => admits paradigm scalar
  | .error _ => false

theorem phaseAdmitted_sound (paradigm : Paradigm) (j k : Nat)
    (ok : phaseAdmitted paradigm j k = true) :
    ∃ scalar, RInfScalar.checkedPhase (Int.ofNat j) k = .ok scalar ∧
      scalar.Canonical ∧ admits paradigm scalar = true := by
  unfold phaseAdmitted at ok
  split at ok
  · rename_i scalar normalized
    exact ⟨scalar, normalized, RInfScalar.checkedPhase_canonical _ _ _ normalized, ok⟩
  · contradiction

private def definitionAdmitted (paradigm : Paradigm) : Body → Bool
  | .dyadicPhase _ j k => phaseAdmitted paradigm j k
  | _ => true

private def meaningAdmitted (paradigm : Paradigm) : MeaningBody → Bool
  | .phase j k => phaseAdmitted paradigm j k
  | .qft width | .qpeInstrument _ width _ => phaseAdmitted paradigm 1 width
  | _ => true

private def artifactAdmitted (paradigm : Paradigm) (artifact : Hierarchical.Artifact.Artifact) : Bool :=
  artifact.definitions.all (fun item => definitionAdmitted paradigm item.body) &&
    artifact.meanings.all (fun item => meaningAdmitted paradigm item.body)

/-- The existing finite leaf checker already uses exact R₃ coefficients.
The scan checks every structural phase in the actual and requested graphs,
including the ones used in sparse source control-sector evaluation. -/
def coreAdmitted (paradigm : Paradigm) : Core → Bool
  | .request packet _ => artifactAdmitted paradigm packet.artifact &&
    packet.request.meanings.all (fun item => meaningAdmitted paradigm item.body)
  | .fourier packet _ => artifactAdmitted paradigm packet.artifact &&
    phaseAdmitted paradigm 1 packet.request.width
  | .instrument packet _ => artifactAdmitted paradigm packet.packet.artifact &&
    packet.request.circuit.meanings.all (fun item => meaningAdmitted paradigm item.body)
  | _ => false

private theorem phaseAdmitted_weaken (j k : Nat) (ok : phaseAdmitted .r3 j k = true) :
    phaseAdmitted .rInfinity j k = true := by
  obtain ⟨scalar,normalized,_,_⟩ := phaseAdmitted_sound .r3 j k ok
  unfold phaseAdmitted
  rw [normalized]
  rfl

private theorem definitionAdmitted_weaken (body : Body)
    (ok : definitionAdmitted .r3 body = true) : definitionAdmitted .rInfinity body = true := by
  cases body <;> simp only [definitionAdmitted] at *
  exact phaseAdmitted_weaken _ _ ok

private theorem meaningAdmitted_weaken (body : MeaningBody)
    (ok : meaningAdmitted .r3 body = true) : meaningAdmitted .rInfinity body = true := by
  cases body <;> simp only [meaningAdmitted] at * <;> exact phaseAdmitted_weaken _ _ ok

private theorem meaningsAdmitted_weaken (items : Array Meaning)
    (ok : (items.all fun item => meaningAdmitted .r3 item.body) = true) :
    (items.all fun item => meaningAdmitted .rInfinity item.body) = true := by
  simp only [Array.all_eq_true'] at ok ⊢
  exact fun item member => meaningAdmitted_weaken item.body (ok item member)

private theorem artifactAdmitted_weaken (artifact : Hierarchical.Artifact.Artifact)
    (ok : artifactAdmitted .r3 artifact = true) : artifactAdmitted .rInfinity artifact = true := by
  simp only [artifactAdmitted,Bool.and_eq_true] at ok ⊢
  refine ⟨?_,meaningsAdmitted_weaken _ ok.2⟩
  have definitions := ok.1
  simp only [Array.all_eq_true'] at definitions ⊢
  exact fun item member => definitionAdmitted_weaken item.body (definitions item member)

theorem coreAdmitted_weaken (core : Core) (ok : coreAdmitted .r3 core = true) :
    coreAdmitted .rInfinity core = true := by
  cases core with
  | request p c =>
    simp only [coreAdmitted,Bool.and_eq_true] at ok ⊢
    exact ⟨artifactAdmitted_weaken _ ok.1,meaningsAdmitted_weaken _ ok.2⟩
  | fourier p c =>
    simp only [coreAdmitted,Bool.and_eq_true] at ok ⊢
    exact ⟨artifactAdmitted_weaken _ ok.1,phaseAdmitted_weaken _ _ ok.2⟩
  | instrument p c =>
    simp only [coreAdmitted,Bool.and_eq_true] at ok ⊢
    exact ⟨artifactAdmitted_weaken _ ok.1,meaningsAdmitted_weaken _ ok.2⟩
  | inspect _ _ _ | qpeInstrument _ _ => cases ok

inductive Obligation where
  | membership (paradigm : Paradigm)
  | includeR3
  deriving DecidableEq, Repr

def Obligation.input : Obligation → Paradigm
  | .membership paradigm => paradigm
  | .includeR3 => .r3

/-- R∞ membership retries a capacity-refused product or conjugation with exact wide keys.
R₃ and R₃ inclusion keep word arithmetic (#823, D3). -/
def Obligation.arithmetic : Obligation → Hierarchical.SparseControlAccess.Arithmetic
  | .membership .rInfinity => .wideFallback
  | _ => .word

def Obligation.output : Obligation → Paradigm
  | .membership paradigm => paradigm
  | .includeR3 => .rInfinity

/-- Canonical inclusion reuses the same checked hierarchy in the common
coefficient representation. Both domain admissions accompany that identity. -/
structure Inclusion (source target : Inspected) where
  sourceAdmitted : coreAdmitted .r3 source.core = true
  targetAdmitted : coreAdmitted .rInfinity target.core = true
  sameHierarchy : source = target

def visits : Core → Nat
  | .request packet _ =>
    1 + packet.artifact.definitions.size + packet.artifact.meanings.size + packet.request.meanings.size
  | .fourier packet _ => 1 + packet.artifact.definitions.size + packet.artifact.meanings.size
  | .instrument packet _ => 1 + packet.packet.artifact.definitions.size +
      packet.packet.artifact.meanings.size + packet.request.circuit.meanings.size
  | _ => 1

structure Checked where
  obligation : Obligation
  profile : Profile
  hierarchy : Inspected
  inputAdmitted : coreAdmitted obligation.input hierarchy.core = true

def Checked.paradigm (checked : Checked) : Paradigm :=
  checked.obligation.output

theorem Checked.admitted (checked : Checked) : coreAdmitted checked.paradigm checked.hierarchy.core = true := by
  have admitted := checked.inputAdmitted
  cases selected : checked.obligation with
  | membership domain => simpa [Checked.paradigm,selected,Obligation.input,Obligation.output] using admitted
  | includeR3 =>
    simp only [Checked.paradigm,selected,Obligation.input,Obligation.output] at admitted ⊢
    exact coreAdmitted_weaken _ admitted

theorem Checked.inclusion (checked : Checked) (chosen : checked.obligation = .includeR3) :
    Nonempty (Inclusion checked.hierarchy checked.hierarchy) := by
  have source := checked.inputAdmitted
  have target := checked.admitted
  simp only [Checked.paradigm,chosen,Obligation.input,Obligation.output] at source target
  exact ⟨⟨source,target,rfl⟩⟩

private def selection (original : ByteArray) : Except Gate.Error (Obligation × Profile) := do
  let obligation ← match original[0]! with
    | 0 => pure (Obligation.membership .r3)
    | 1 => pure (Obligation.membership .rInfinity)
    | 2 => pure Obligation.includeR3
    | _ => throw .packet
  let profile ← match original[1]! with
    | 0 => pure Profile.composition
    | 1 => pure Profile.control
    | 2 => pure Profile.fourier
    | 3 => pure Profile.instrument
    | _ => throw .packet
  return (obligation, profile)

/-- Two tag bytes precede the existing hierarchy payload in QLV3. The
execution view is compared by the original complete hierarchy checker. -/
def run (bytes : ByteArray) : CheckM Checked := do
  let input ← lift (Packet.read bytes)
  guard (decide (input.scope = .execution) && input.original.size > 2) .packet
  let (obligation, profile) ← lift (selection input.original)
  let hierarchy ← CheckedHierarchy.Modes.checkMode profile.mode
    (input.original.extract 2 input.original.size) input.graph true obligation.arithmetic
  native (Finite.exactWork (Exact.charge (visits hierarchy.core)))
  if admitted : coreAdmitted obligation.input hierarchy.core = true then
    return ⟨obligation, profile, hierarchy, admitted⟩
  else throw .coefficientDomain

theorem run_binding (bytes : ByteArray) (checked : Checked) (work left : Nat)
    (ok : (run bytes).run work = (.ok checked, left)) :
    ∃ input beforeHierarchy afterHierarchy,
      Packet.read bytes = .ok input ∧ input.scope = .execution ∧
      selection input.original = .ok (checked.obligation, checked.profile) ∧
      (CheckedHierarchy.Modes.checkMode checked.profile.mode
        (input.original.extract 2 input.original.size) input.graph true
        checked.obligation.arithmetic).run beforeHierarchy =
          (.ok checked.hierarchy, afterHierarchy) := by
  unfold run at ok
  obtain ⟨input, _, hp, rest⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_, _, hs, rest⟩ := bind_success _ _ _ _ _ rest
  obtain ⟨⟨obligation, profile⟩, beforeHierarchy, selected, rest⟩ := bind_success _ _ _ _ _ rest
  obtain ⟨hierarchy, afterHierarchy, matched, rest⟩ := bind_success _ _ _ _ _ rest
  obtain ⟨_, _, _, final⟩ := bind_success _ _ _ _ _ rest
  split at final
  · cases final
    have scopeAnd := (guard_success _ _ _ _ hs).1
    simp only [Bool.and_eq_true] at scopeAnd
    exact ⟨input, beforeHierarchy, afterHierarchy, (lift_success _ _ _ _ hp).1,
      of_decide_eq_true scopeAnd.1,
      (lift_success _ _ _ _ selected).1, matched⟩
  · cases final

/-- Tie exact phase correspondence to the independently checked request in
the same packet whose executable view was compared. -/
theorem run_request_root (bytes : ByteArray) (checked : Checked) (work left : Nat)
    (requestProfile : checked.profile.mode = .request ∨ checked.profile.mode = .controlRequest)
    (ok : (run bytes).run work = (.ok checked,left)) :
    ∃ input packet structural,
      Packet.read bytes = .ok input ∧
      Protocol.Hierarchical.parseRequest (input.original.extract 2 input.original.size) = .ok packet ∧
      checked.hierarchy.core = .request packet structural ∧
      Root.checkAll packet.artifact packet.order packet.request packet.pairs packet.pairOrder true =
        .ok structural := by
  obtain ⟨input,before,after,read,_,_,matched⟩ := run_binding bytes checked work left ok
  obtain ⟨binding⟩ := CheckedHierarchy.Modes.checkMode_binding _ _ _ _ before after true matched
  have original := binding.inspection.original
  cases h : checked.hierarchy.core with
  | request packet structural =>
    rw [h] at original
    obtain ⟨_,_,parsed,root⟩ := original
    exact ⟨input,packet,structural,read,parsed,rfl,root⟩
  | inspect _ _ _ | fourier _ _ | instrument _ _ | qpeInstrument _ _ =>
    rw [h] at original
    simp [CheckedHierarchy.Modes.CoreBound] at original
    rcases requestProfile with request | control <;> simp_all

/-- The original instrument and compared execution view share the same
preparation, exact-domain circuit and ordered readout checks. -/
theorem run_instrument_bound (bytes : ByteArray) (checked : Checked) (work left : Nat)
    (profile : checked.profile = .instrument)
    (ok : (run bytes).run work = (.ok checked,left)) :
    ∃ input packet stages,
      Packet.read bytes = .ok input ∧
      Protocol.Hierarchical.parseInstrument (input.original.extract 2 input.original.size) = .ok packet ∧
      checked.hierarchy.core = .instrument packet stages ∧
      Instrument.checkAll packet.request packet.packet true = .ok stages := by
  obtain ⟨input,before,after,read,_,_,matched⟩ := run_binding bytes checked work left ok
  rw [profile] at matched
  obtain ⟨binding⟩ := CheckedHierarchy.Modes.checkMode_binding _ _ _ _ before after true matched
  have original := binding.inspection.original
  cases h : checked.hierarchy.core with
  | instrument packet stages =>
    rw [h] at original
    obtain ⟨_,parsed,instrument⟩ := original
    exact ⟨input,packet,stages,read,parsed,rfl,instrument⟩
  | request _ _ | inspect _ _ _ | fourier _ _ | qpeInstrument _ _ =>
    rw [h] at original
    simp [CheckedHierarchy.Modes.CoreBound,Profile.mode] at original

theorem run_control_sectors (bytes : ByteArray) (checked : Checked) (work left : Nat)
    (profile : checked.profile = .control)
    (ok : (run bytes).run work = (.ok checked,left)) :
    ∃ input packet structural,
      Packet.read bytes = .ok input ∧
      Protocol.Hierarchical.parseRequest (input.original.extract 2 input.original.size) = .ok packet ∧
      checked.hierarchy.core = .request packet structural ∧ packet.controls.isEmpty = false ∧
      ∀ request ∈ packet.controls.toList, ∃ actual root a b,
        (HierarchicalFinite.checkSparseControl packet.artifact request
          checked.obligation.arithmetic).run a = (.ok actual,b) ∧
        packet.artifact.definitions[request.root]? = some root ∧ request.matches root.interface = true ∧
        SparseControlAccess.PreservesSectors actual
          (ControlAccess.controlledAxes request.controls root.interface.inputs) := by
  obtain ⟨input,before,after,read,_,_,matched⟩ := run_binding bytes checked work left ok
  rw [profile] at matched
  obtain ⟨binding⟩ := CheckedHierarchy.Modes.checkMode_binding _ _ _ _ before after true matched
  obtain ⟨packet,structural,same,parsed,present,controls⟩ :=
    CheckedHierarchy.Modes.inspection_sparse_controls _ _ _ _ binding.inspection
  refine ⟨input,packet,structural,read,parsed,same,present,?_⟩
  intro request member
  obtain ⟨actual,a,b,checkedControl⟩ := controls request member
  obtain ⟨root,_,_,found,ports,_,_,sectors⟩ :=
    SparseControlAccess.check_bound HierarchicalFinite.readLeaf _ _ actual a b checkedControl
  exact ⟨actual,root,a,b,checkedControl,found,ports,sectors⟩

theorem run_inclusion (bytes : ByteArray) (checked : Checked) (work left : Nat)
    (chosen : checked.obligation = .includeR3)
    (ok : (run bytes).run work = (.ok checked,left)) :
    ∃ input beforeCheck afterCheck,
      Packet.read bytes = .ok input ∧ input.scope = .execution ∧
      selection input.original = .ok (.includeR3,checked.profile) ∧
      (CheckedHierarchy.Modes.checkMode checked.profile.mode
        (input.original.extract 2 input.original.size) input.graph true).run beforeCheck =
          (.ok checked.hierarchy,afterCheck) ∧
      Nonempty (Inclusion checked.hierarchy checked.hierarchy) := by
  obtain ⟨input,beforeCheck,afterCheck,parsed,scope,selected,matched⟩ :=
    run_binding bytes checked work left ok
  rw [chosen] at matched
  exact ⟨input,beforeCheck,afterCheck,parsed,scope,chosen ▸ selected,matched,checked.inclusion chosen⟩

#print axioms run_binding
#print axioms run_inclusion
#print axioms run_control_sectors
#print axioms run_request_root
#print axioms run_instrument_bound
#print axioms phaseAdmitted_sound

end QleisliKernel.Protocol.ExecutionView.CheckedHierarchyCoefficient
