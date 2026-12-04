import Qleisli.HierarchicalFourierRoutePhase
import Qleisli.HierarchicalHadamard
import QleisliKernel.Hierarchical.FourierRoot

/-! Exact Fourier matrix of the original hierarchical operator accepted by the coordinate walk.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace Qleisli.HierarchicalFourierRoute
open QleisliKernel.Hierarchical
open Artifact FourierRoute HierarchicalOperators HierarchicalSemantics HierarchicalFiniteEvaluation
open HierarchicalCircuitTrace (AtomEquations eventMatrix positions)
open HierarchicalCircuitTraceStream (origin_evaluates Framed)
open HierarchicalFourierWord (act coordinate Wave)
open scoped Matrix

def PhaseFixed (operations : Nat → Operator) (gates : List Gate) : Prop :=
  ∀ index axis, Gate.hadamard index axis ∈ gates → ∀ out input : Bool,
    (operations index).coefficient [out] [input] = HierarchicalFourier.hadamard out input

/-- The exact finite-read premise is tied to the same selected index,
interface and original leaf bytes that appear in the ordinary circuit. -/
def HadamardLeaves (leaves : Leaves Operator) (artifact : Artifact) (gates : List Gate) : Prop :=
  ∀ index ∈ gates.filterMap Gate.leaf, ∃ d bytes value,
    artifact.definitions[index]? = some d ∧ d.body = .leaf bytes ∧
    leaves.implementation d.interface bytes = some value ∧ HierarchicalHadamard.IsHadamard value

theorem phaseFixed_from_leaves (leaves : Leaves Operator) (artifact : Artifact)
    (operations : Nat → Operator)
    (actual : AtomEquations leaves artifact (originalAtoms artifact) operations)
    (gates : List Gate) (finite : HadamardLeaves leaves artifact gates) :
    PhaseFixed operations gates := by
  intro index axis member out input
  have byIndex : index ∈ gates.filterMap Gate.leaf :=
    List.mem_filterMap.mpr ⟨.hadamard index axis,member,rfl⟩
  obtain ⟨d,bytes,value,found,body,read,checked⟩ := finite index byIndex
  obtain ⟨fuel,evaluated,_,_⟩ := original_equation leaves artifact operations actual index d found
    (by simp [atomicBody,body])
  have leaf : physical algebra leaves artifact 1 index = some value := by
    simp [HierarchicalFiniteEvaluation.physical,evaluate,definition,found,body,read]
  have same := evaluate_unique algebra (definition leaves artifact) fuel 1 index _ _ evaluated leaf
  rw [same]
  simpa [matrixAt,List.ofFn_succ] using checked.2.2 out input

private theorem block_action (leaves : Leaves Operator) (artifact : Artifact) (operations : Nat → Operator)
    (equations : AtomEquations leaves artifact (originalAtoms artifact) operations)
    (n : Nat) (event : CircuitTrace.Event) (gates : List Gate)
    (block : Block artifact none event gates) (inside : ∀ i ∈ event.positions, i < n)
    (distinct : event.positions.Nodup) (fixed : PhaseFixed operations gates) (wave : Wave n) :
    (eventMatrix operations n event) *ᵥ wave = (gates.map Gate.event).foldl act wave := by
  cases block with
  | leaf index axis d bytes found body =>
    have bound : axis < n := inside axis (by simp)
    exact HierarchicalFourierWord.selected_hadamard_action n operations index ⟨axis,bound⟩ wave
      (fixed index axis (by simp))
  | control index child anchor d axes gates found body walk input output =>
    exact controlled_block leaves artifact operations equations n index child anchor d axes gates found body walk
      input output inside (List.nodup_cons.mp distinct).2 wave

private theorem group_equations (operations : Nat → Operator) (n : Nat) (blocks : Blocks)
    (behaves : ∀ entry ∈ blocks, ∀ wave : Wave n,
      (eventMatrix operations n entry.1) *ᵥ wave = (entry.2.map Gate.event).foldl act wave) :
    List.Forall₂ (fun event group => ∀ wave : Wave n,
      (eventMatrix operations n event) *ᵥ wave = group.foldl act wave) (blocks.map Prod.fst)
        (blocks.map (fun entry => entry.2.map Gate.event)) := by
  induction blocks with
  | nil => exact .nil
  | cons entry rest ih =>
    exact .cons (behaves entry List.mem_cons_self) (ih (fun e h => behaves e (List.mem_cons_of_mem _ h)))

private theorem flatten_groups (blocks : Blocks) :
    (blocks.map (fun entry => entry.2.map Gate.event)).flatten =
      (blocks.flatMap Prod.snd).map Gate.event := by
  induction blocks with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.map_cons,List.flatten_cons,List.flatMap_cons,List.map_append,ih]

/-- Successful native routing and word comparison give the exact Fourier
matrix of the actual hierarchical operator, with its original output order.
The finite leaf equations and the phase-fixed Hadamards are explicit premises
and can be discharged from the independent checks of the same bytes. -/
theorem inspect_evaluates (leaves : Leaves Operator) (artifact : Artifact) (operations : Nat → Operator)
    (equations : AtomEquations leaves artifact (originalAtoms artifact) operations)
    (root n available : Nat) (pending : FourierRoute.Pending)
    (accepted : FourierRoute.inspect artifact root n available = .ok pending)
    (fixed : PhaseFixed operations pending.gates.toList) :
    ∃ fuel op, HierarchicalFiniteEvaluation.physical algebra leaves artifact fuel root = some op ∧
      op.inputWidth = n ∧ op.outputWidth = n ∧ matrixAt n n op = HierarchicalFourier.fourier n := by
  obtain ⟨_,walked,routed,compared,_,wordCheck⟩ := FourierRoute.inspect_traverses _ _ _ _ _ accepted
  obtain ⟨trace,blocks,original,matching⟩ := normalize walked
  obtain ⟨fuel,op,evaluated,atTrace⟩ :=
    origin_evaluates leaves artifact (originalAtoms artifact) operations equations root trace original
  obtain ⟨width,route,events⟩ := matching.framed.initial
  rcases trace with ⟨size,selected,traceEvents⟩
  change size = n at width
  subst size
  let trace : CircuitTrace.Trace := ⟨n,selected,traceEvents⟩
  have groupEvents : trace.events.toList = blocks.map Prod.fst := events.symm.trans matching.events
  have groups := group_equations operations n blocks (fun entry present wave => by
    have appears : entry.1 ∈ trace.events.toList := by
      rw [groupEvents]
      exact List.mem_map.mpr ⟨entry,present,rfl⟩
    have inside := matching.framed.routing.2 entry.1 appears
    have distinct := matching.distinct List.nodup_range entry present
    have checked : PhaseFixed operations entry.2 := by
      intro index axis member
      apply fixed index axis
      rw [matching.word]
      exact List.mem_flatMap.mpr ⟨entry,present,member⟩
    exact block_action leaves artifact operations equations n entry.1 entry.2 (matching.original entry present)
      inside distinct checked wave)
  have ordered : (blocks.map (fun entry => entry.2.map Gate.event)).flatten =
      (pending.gates.map Gate.event).toList := by
    rw [flatten_groups,← matching.word,Array.toList_map]
  have agrees : List.Forall₂ (fun event group => ∀ wave : Wave n,
      (eventMatrix operations n event) *ᵥ wave = group.foldl act wave) trace.events.toList
        (blocks.map (fun entry => entry.2.map Gate.event)) := by
    rwa [groupEvents]
  have fourier := HierarchicalFourierWord.trace_fourier_matrix operations trace
    (pending.gates.map Gate.event) (available-routed) compared wordCheck route _ ordered agrees
  exact ⟨fuel,op,evaluated,atTrace.1,atTrace.2.1,atTrace.2.2.trans fourier⟩

/-- The finite reader equations for a routed Fourier request fix the selected
bytes and bind the operations to the actual artifact. -/
def ScheduledEquations (leaves : Leaves Operator) (artifact : Artifact)
    (pending : FourierRoot.ScheduledPending) : Prop :=
  ∃ operations, AtomEquations leaves artifact (originalAtoms artifact) operations ∧
    HadamardLeaves leaves artifact pending.routed.selected.gates.toList

theorem inspectScheduled_evaluates (leaves : Leaves Operator) (artifact : Artifact)
    (root : Nat) (request : FourierRoot.Request) (order : Array Nat) (remaining : Nat)
    (pending : FourierRoot.ScheduledPending)
    (accepted : FourierRoot.inspectScheduled artifact root request order remaining = .ok pending)
    (equations : ScheduledEquations leaves artifact pending) :
    ∃ fuel op, HierarchicalFiniteEvaluation.physical algebra leaves artifact fuel root = some op ∧
      op.inputWidth = request.width ∧ op.outputWidth = request.width ∧
      matrixAt request.width request.width op = HierarchicalFourier.fourier request.width := by
  obtain ⟨operations,actual,hadamards⟩ := equations
  have routed := (FourierRoot.inspectScheduled_conditions _ _ _ _ _ _ accepted).2
  obtain ⟨_,_,_,d,_,_,read⟩ := FourierRoot.inspectRouted_conditions _ _ _ _ _ routed
  have fixed := phaseFixed_from_leaves leaves artifact operations actual _ hadamards
  exact inspect_evaluates leaves artifact operations actual root request.width _ pending.routed.selected read fixed

end Qleisli.HierarchicalFourierRoute
