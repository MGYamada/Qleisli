import Protocol.ExecutionView.Native
import QleisliKernel.CoefficientParadigm

/-! Explicit coefficient admission for the checked pure hierarchy.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.ExecutionView.CheckedHierarchyCoefficient

open Gate CoefficientParadigm Hierarchical.Artifact
open CheckedHierarchy.Modes (Core Inspected)

inductive Profile where
  | composition | control | fourier
  deriving DecidableEq, Repr

def Profile.mode : Profile → CheckedHierarchy.Modes.Mode
  | .composition => .request
  | .control => .controlRequest
  | .fourier => .fourier

def Profile.code : Profile → Nat
  | .composition => 0
  | .control => 1
  | .fourier => 2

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
The scan checks every structural phase in the actual and requested graphs. -/
def coreAdmitted (paradigm : Paradigm) : Core → Bool
  | .request packet _ => artifactAdmitted paradigm packet.artifact &&
    packet.request.meanings.all (fun item => meaningAdmitted paradigm item.body)
  | .fourier packet _ => artifactAdmitted paradigm packet.artifact &&
    phaseAdmitted paradigm 1 packet.request.width
  | _ => false

private def visits : Core → Nat
  | .request packet _ =>
    1 + packet.artifact.definitions.size + packet.artifact.meanings.size + packet.request.meanings.size
  | .fourier packet _ => 1 + packet.artifact.definitions.size + packet.artifact.meanings.size
  | _ => 1

structure Checked where
  paradigm : Paradigm
  profile : Profile
  hierarchy : Inspected
  admitted : coreAdmitted paradigm hierarchy.core = true

private def selection (original : ByteArray) : Except Gate.Error (Paradigm × Profile) := do
  let paradigm ← match original[0]! with
    | 0 => pure Paradigm.r3
    | 1 => pure Paradigm.rInfinity
    | _ => throw .packet
  let profile ← match original[1]! with
    | 0 => pure Profile.composition
    | 1 => pure Profile.control
    | 2 => pure Profile.fourier
    | _ => throw .packet
  return (paradigm, profile)

/-- Two tag bytes precede the existing hierarchy payload in QLV3. The
execution view is compared by the original complete hierarchy checker. -/
def run (bytes : ByteArray) : CheckM Checked := do
  let input ← lift (Packet.read bytes)
  guard (decide (input.scope = .execution) && input.original.size > 2) .packet
  let (paradigm, profile) ← lift (selection input.original)
  let hierarchy ← CheckedHierarchy.Modes.checkMode profile.mode
    (input.original.extract 2 input.original.size) input.graph true
  native (Finite.exactWork (Exact.charge (visits hierarchy.core)))
  if admitted : coreAdmitted paradigm hierarchy.core = true then
    return ⟨paradigm, profile, hierarchy, admitted⟩
  else throw .coefficientDomain

theorem run_binding (bytes : ByteArray) (checked : Checked) (work left : Nat)
    (ok : (run bytes).run work = (.ok checked, left)) :
    ∃ input beforeHierarchy afterHierarchy,
      Packet.read bytes = .ok input ∧ input.scope = .execution ∧
      selection input.original = .ok (checked.paradigm, checked.profile) ∧
      (CheckedHierarchy.Modes.checkMode checked.profile.mode
        (input.original.extract 2 input.original.size) input.graph true).run beforeHierarchy =
          (.ok checked.hierarchy, afterHierarchy) := by
  unfold run at ok
  obtain ⟨input, _, hp, rest⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_, _, hs, rest⟩ := bind_success _ _ _ _ _ rest
  obtain ⟨⟨paradigm, profile⟩, beforeHierarchy, selected, rest⟩ := bind_success _ _ _ _ _ rest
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

#print axioms run_binding
#print axioms phaseAdmitted_sound

end QleisliKernel.Protocol.ExecutionView.CheckedHierarchyCoefficient
