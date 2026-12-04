import Qleisli.HierarchicalFourierRouteTrace
import Qleisli.HierarchicalFourierGateAction
import Qleisli.HierarchicalDiagonal

/-! Coefficients of original controlled phases, including arbitrary routes within each block.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace Qleisli.HierarchicalFourierRoute
open QleisliKernel.Hierarchical
open Artifact FourierRoute HierarchicalOperators HierarchicalSemantics HierarchicalFiniteEvaluation
open HierarchicalCircuitTrace (AtomEquations eventMatrix positions)
open HierarchicalCircuitTraceStream (Framed framedEvents origin_evaluates)
open HierarchicalFourierWord (act coordinate Wave)
open scoped Matrix

theorem single_phase_at (interface : Interface) (port : QuantumPort) (owner j k : Nat)
    (ports : interface.inputs.quantum = #[port]) (owns : port.owner = owner)
    (input : HierarchicalOperators.width interface.inputs = 1)
    (output : HierarchicalOperators.width interface.outputs = 1) :
    HierarchicalDiagonal.At 1 (HierarchicalOperators.apply interface (.phase owner j k) [])
      (fun bits => if bits 0 then HierarchicalOperators.phase j k else 1) := by
  have coordinate : HierarchicalOperators.ownerAxis interface owner = 0 := by
    simp [HierarchicalOperators.ownerAxis,ports,owns]
  simpa [coordinate] using HierarchicalDiagonal.phase_at interface 1 owner j k input output

theorem original_member (artifact : Artifact) (i : Nat) (d : Definition)
    (found : artifact.definitions[i]? = some d) (atomic : atomicBody d.body = true) :
    (⟨i,d.interface⟩ : CircuitTrace.Atom) ∈ originalAtoms artifact := by
  apply Array.mem_filterMap.mpr
  exact ⟨i,Array.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1,
    by simp [found,bind,Option.bind,atomic]⟩

theorem original_equation (leaves : Leaves Operator) (artifact : Artifact) (operations : Nat → Operator)
    (equations : AtomEquations leaves artifact (originalAtoms artifact) operations)
    (i : Nat) (d : Definition) (found : artifact.definitions[i]? = some d) (atomic : atomicBody d.body = true) :
    ∃ fuel, physical algebra leaves artifact fuel i = some (operations i) ∧
      (operations i).inputWidth = width d.interface.inputs ∧ (operations i).outputWidth = width d.interface.outputs :=
  equations ⟨i,d.interface⟩ (by simpa using original_member artifact i d found atomic)

theorem phase_operation (leaves : Leaves Operator) (artifact : Artifact) (operations : Nat → Operator)
    (equations : AtomEquations leaves artifact (originalAtoms artifact) operations)
    (i : Nat) (d : Definition) (owner j k : Nat) (found : artifact.definitions[i]? = some d)
    (body : d.body = .dyadicPhase owner j k) :
    operations i = apply d.interface (.phase owner j k) [] := by
  obtain ⟨fuel,actual,_,_⟩ := original_equation leaves artifact operations equations i d found
    (by simp [body,atomicBody])
  have exactEvaluation : physical algebra leaves artifact 1 i = some (apply d.interface (.phase owner j k) []) := by
    rw [physical_step algebra leaves artifact 0 i d (.phase owner j k) [] found (by simp [physicalCode,body])]
    rfl
  exact evaluate_unique algebra (definition leaves artifact) fuel 1 i _ _ actual exactEvaluation

/-- Embed a diagonal matrix on exactly the selected axes, retaining an exact
delta on every axis that the original operation did not receive. -/
theorem diagonal_event (atoms : Nat → Operator) (n : Nat) (event : CircuitTrace.Event)
    (inside : ∀ i ∈ event.positions, i < n) (a : (Fin event.positions.length → Bool) → ℂ)
    (diagonal : matrixAt event.positions.length event.positions.length (atoms event.atom) = Matrix.diagonal a) :
    eventMatrix atoms n event = Matrix.diagonal (fun bits => a (bits ∘ positions n event.positions inside)) := by
  classical
  rw [HierarchicalCircuitTrace.event_eq_lift atoms n event inside,diagonal]
  ext output input
  by_cases equal : output = input
  · subst output
    simp [CoordinateOperators.lift,CoordinateOperators.outside]
  · by_cases outside : CoordinateOperators.outside (positions n event.positions inside) output input
    · have distinct : output ∘ positions n event.positions inside ≠ input ∘ positions n event.positions inside := by
        intro selected
        apply equal
        funext i
        by_cases present : ∃ j, positions n event.positions inside j = i
        · obtain ⟨j,rfl⟩ := present
          exact congrFun selected j
        · exact outside i (by simpa using present)
      simp [CoordinateOperators.lift,outside,distinct,equal]
    · simp [CoordinateOperators.lift,outside,equal]

theorem coordinate_mapped {n : Nat} (bits : Fin n → Bool) (axes : List Nat)
    (inside : ∀ i ∈ axes, i < n) (i : Nat) (inFrame : i < axes.length) :
    coordinate (bits ∘ positions n axes inside) i = coordinate bits (QleisliKernel.Layout.indexAt axes i) := by
  have global := inside axes[i] (List.getElem_mem inFrame)
  simp [coordinate,positions,QleisliKernel.Layout.indexAt,inFrame,global]

noncomputable def diagonalValue (artifact : Artifact) (n : Nat) (event : CircuitTrace.Event)
    (bits : Fin n → Bool) : ℂ :=
  match artifact.definitions[event.atom]? with
  | some d => match d.body with
    | .dyadicPhase _ j k => if coordinate bits (event.positions.headD 0) then phase j k else 1
    | _ => 1
  | none => 1

noncomputable def gateFactor {n : Nat} (bits : Fin n → Bool) : Gate → ℂ
  | .phase _ axis j k => if coordinate bits axis then phase j k else 1
  | .hadamard .. => 1

private theorem local_phase {artifact : Artifact} {anchor : Nat} {frame : List Nat}
    {event : CircuitTrace.Event} {gates : List Gate}
    (block : Block artifact (some anchor) (CircuitTrace.transport frame event) gates) :
    ∃ i d port owner j k, event.positions = [i] ∧ artifact.definitions[event.atom]? = some d ∧
      d.body = .dyadicPhase owner j k ∧ d.interface.inputs.quantum = #[port] ∧ port.owner = owner ∧
      Ports.wireCount d.interface.inputs = 1 ∧ Ports.wireCount d.interface.outputs = 1 ∧
      gates = [.phase anchor (QleisliKernel.Layout.indexAt frame i) j k] := by
  generalize identify : CircuitTrace.transport frame event = moved at block
  cases block with
  | phase index active axis owner j k d port found body ports owns input output =>
    have atomEq := congrArg CircuitTrace.Event.atom identify
    have positionsEq := congrArg CircuitTrace.Event.positions identify
    change event.atom = index at atomEq
    change event.positions.map (QleisliKernel.Layout.indexAt frame) = [axis] at positionsEq
    obtain ⟨i,iEq,axisEq⟩ := List.map_eq_singleton_iff.mp positionsEq
    exact ⟨i,d,port,owner,j,k,iEq,by simpa only [atomEq] using found,body,ports,owns,input,output,by rw [axisEq]⟩

theorem phase_event (leaves : Leaves Operator) (artifact : Artifact) (operations : Nat → Operator)
    (equations : AtomEquations leaves artifact (originalAtoms artifact) operations)
    (n anchor : Nat) (frame : List Nat) (event : CircuitTrace.Event) (gates : List Gate)
    (inside : ∀ i ∈ event.positions, i < n)
    (block : Block artifact (some anchor) (CircuitTrace.transport frame event) gates) :
    eventMatrix operations n event = Matrix.diagonal (diagonalValue artifact n event) := by
  obtain ⟨i,d,port,owner,j,k,axes,found,body,ports,owns,hi,ho,_⟩ := local_phase block
  rw [Ports.wireCount_eq_wires] at hi ho
  obtain ⟨index,coordinates⟩ := event
  change coordinates = [i] at axes
  subst coordinates
  have operation := phase_operation leaves artifact operations equations index d owner j k found body
  have h := single_phase_at d.interface port owner j k ports owns hi ho
  have diagonal : matrixAt 1 1 (operations index) =
      Matrix.diagonal (fun bits => if bits 0 then phase j k else 1) := operation ▸ h.2.2
  rw [diagonal_event operations n ⟨index,[i]⟩ inside _ diagonal]
  congr 1
  funext bits
  have bound : i < n := inside i (by simp)
  simp [diagonalValue,found,body,coordinate,bound,positions]

private theorem diagonal_product (artifact : Artifact) (anchor n m : Nat) (frame : List Nat)
    (localBits : Fin n → Bool) (bits : Fin m → Bool)
    (coordinates : ∀ i, i < n → coordinate localBits i = coordinate bits (QleisliKernel.Layout.indexAt frame i))
    (events : List CircuitTrace.Event) (blocks : Blocks)
    (mapped : events.map (CircuitTrace.transport frame) = blocks.map Prod.fst)
    (bounded : ∀ event ∈ events, ∀ i ∈ event.positions, i < n)
    (original : ∀ block ∈ blocks, Block artifact (some anchor) block.1 block.2) :
    (events.map (fun event => diagonalValue artifact n event localBits)).prod =
      ((blocks.flatMap Prod.snd).map (gateFactor bits)).prod := by
  induction events generalizing blocks with
  | nil =>
    have empty : blocks = [] := by simpa using mapped.symm
    simp [empty]
  | cons event rest ih =>
    cases blocks with
    | nil => simp at mapped
    | cons entry restBlocks =>
      simp only [List.map_cons,List.cons.injEq] at mapped
      have h : Block artifact (some anchor) (CircuitTrace.transport frame event) entry.2 :=
        mapped.1 ▸ original entry List.mem_cons_self
      obtain ⟨i,d,port,owner,j,k,axes,found,body,_,_,_,_,gates⟩ := local_phase h
      have room : i < n := bounded event List.mem_cons_self i (by simp [axes])
      have next := ih restBlocks mapped.2 (fun e mem => bounded e (List.mem_cons_of_mem _ mem))
        (fun entry mem => original entry (List.mem_cons_of_mem _ mem))
      rw [List.map_cons,List.prod_cons,next]
      simp [diagonalValue,found,body,axes,coordinates i room,gateFactor,gates,List.flatMap_cons]

/-- The diagonal child acts by the product of the exact phases at its original
selected positions, with its actual output routing restored to the input. -/
theorem phase_trace (leaves : Leaves Operator) (artifact : Artifact) (operations : Nat → Operator)
    (equations : AtomEquations leaves artifact (originalAtoms artifact) operations)
    (anchor : Nat) (frame : List Nat) (gates : List Gate) (trace : CircuitTrace.Trace) (blocks : Blocks)
    (matched : Matches artifact (some anchor) trace frame frame gates blocks) (distinct : frame.Nodup) :
    HierarchicalCircuitTrace.meaning operations trace =
      Matrix.diagonal (fun bits => (trace.events.toList.map (fun event => diagonalValue artifact trace.width event bits)).prod) := by
  have route := HierarchicalFourierWord.range_of_restored_axes trace.route frame
    (by simpa only [matched.framed.width] using matched.framed.routing.1) distinct matched.framed.route.symm
  rw [← matched.framed.width] at route
  apply HierarchicalFourierWord.trace_diagonal operations trace route (diagonalValue artifact trace.width)
  intro event member
  have mapped : CircuitTrace.transport frame event ∈ blocks.map Prod.fst := by
    rw [← matched.events]
    exact List.mem_map.mpr ⟨event,member,rfl⟩
  obtain ⟨entry,occurs,placed⟩ := List.mem_map.mp mapped
  have original : Block artifact (some anchor) (CircuitTrace.transport frame event) entry.2 :=
    placed ▸ matched.original entry occurs
  exact phase_event leaves artifact operations equations trace.width anchor frame event entry.2
    (matched.framed.routing.2 event member) original

theorem phase_trace_product (artifact : Artifact) (anchor m : Nat) (frame : List Nat)
    (gates : List Gate) (trace : CircuitTrace.Trace) (blocks : Blocks)
    (matched : Matches artifact (some anchor) trace frame frame gates blocks)
    (localBits : Fin trace.width → Bool) (bits : Fin m → Bool)
    (coordinates : ∀ i, i < trace.width →
      coordinate localBits i = coordinate bits (QleisliKernel.Layout.indexAt frame i)) :
    (trace.events.toList.map (fun event => diagonalValue artifact trace.width event localBits)).prod =
      (gates.map (gateFactor bits)).prod := by
  rw [matched.word]
  exact diagonal_product artifact anchor trace.width m frame localBits bits coordinates trace.events.toList blocks
    matched.events matched.framed.routing.2 matched.original

private theorem act_phase_group (anchor n : Nat) (gates : List Gate)
    (phases : ∀ gate ∈ gates, ∃ axis j k, gate = .phase anchor axis j k)
    (wave : Wave n) (bits : Fin n → Bool) :
    ((gates.map Gate.event).foldl act wave) bits =
      (if coordinate bits anchor then (gates.map (gateFactor bits)).prod else 1) * wave bits := by
  induction gates generalizing wave with
  | nil => simp
  | cons gate tail ih =>
    obtain ⟨axis,j,k,rfl⟩ := phases gate List.mem_cons_self
    simp only [List.map_cons,List.foldl_cons,List.prod_cons,gateFactor]
    rw [ih (fun e h => phases e (List.mem_cons_of_mem _ h))]
    change _ * ((if coordinate bits anchor && coordinate bits axis then phase j k else 1) * wave bits) = _
    cases coordinate bits anchor
    · simp
    · cases coordinate bits axis
      · simp
      · simp only [Bool.true_and,ite_true]
        ring

/-- An original positive control contributes exactly the checked group of
ordinary controlled phases on the original ordered axes. -/
theorem controlled_block (leaves : Leaves Operator) (artifact : Artifact) (operations : Nat → Operator)
    (equations : AtomEquations leaves artifact (originalAtoms artifact) operations)
    (n index child anchor : Nat) (d : Definition) (axes : List Nat) (gates : List Gate)
    (found : artifact.definitions[index]? = some d) (body : d.body = .control child true)
    (walk : Traverses artifact (some anchor) child axes axes gates)
    (input : Ports.wireCount d.interface.inputs = axes.length + 1)
    (output : Ports.wireCount d.interface.outputs = axes.length + 1)
    (inside : ∀ i ∈ anchor::axes, i < n) (distinct : axes.Nodup)
    (wave : Wave n) :
    (eventMatrix operations n ⟨index,anchor::axes⟩) *ᵥ wave = (gates.map Gate.event).foldl act wave := by
  classical
  obtain ⟨trace,blocks,origin,matched⟩ := normalize walk
  obtain ⟨childFuel,childOp,childRead,childTrace⟩ :=
    origin_evaluates leaves artifact (originalAtoms artifact) operations equations child trace origin
  obtain ⟨tWidth,route,events⟩ := trace
  have tSize : tWidth = axes.length := matched.framed.width
  subst tWidth
  let trace : CircuitTrace.Trace := ⟨axes.length,route,events⟩
  let value : (Fin axes.length → Bool) → ℂ :=
    fun bits => (events.toList.map (fun event => diagonalValue artifact axes.length event bits)).prod
  have diagonal : HierarchicalDiagonal.At axes.length childOp value :=
    ⟨childTrace.1,childTrace.2.1,childTrace.2.2.trans
      (phase_trace leaves artifact operations equations anchor axes gates trace blocks matched distinct)⟩
  have presented : physical algebra leaves artifact (childFuel+1) index =
      some (apply d.interface (.control true) [childOp]) := by
    rw [physical_step algebra leaves artifact childFuel index d (.control true) [child] found
      (by simp [physicalCode,body])]
    simp [childRead]
    rfl
  obtain ⟨fuel,evaluated,_,_⟩ := original_equation leaves artifact operations equations index d found
    (by simp [atomicBody,body])
  have actual : operations index = apply d.interface (.control true) [childOp] :=
    evaluate_unique algebra (definition leaves artifact) _ _ _ _ _ evaluated presented
  rw [Ports.wireCount_eq_wires] at input output
  let lifted : (Fin (axes.length+1) → Bool) → ℂ := fun bits =>
    if bits 0 = true then value (fun i => bits i.succ) else 1
  have controlled := (HierarchicalDiagonal.control_at d.interface axes.length true childOp value
    input output diagonal).2.2
  have matrix : matrixAt (axes.length+1) (axes.length+1) (operations index) = Matrix.diagonal lifted :=
    actual ▸ controlled
  rw [diagonal_event operations n ⟨index,anchor::axes⟩ inside lifted matrix]
  funext bits
  rw [Matrix.mulVec_diagonal _ _ bits,act_phase_group anchor n gates walk.controlled_phases wave bits]
  have anchorBit : bits (positions n (anchor::axes) inside 0) = coordinate bits anchor := by
    have room := inside anchor List.mem_cons_self
    simp [positions,coordinate,room]
  have axisInside : ∀ i ∈ axes, i < n := fun i member => inside i (List.mem_cons_of_mem _ member)
  have tailBits : (fun i : Fin axes.length => bits (positions n (anchor::axes) inside i.succ)) =
      bits ∘ positions n axes axisInside := by
    funext i
    rfl
  have factors := phase_trace_product artifact anchor n axes gates trace blocks matched
    (bits ∘ positions n axes axisInside) bits (fun i room => coordinate_mapped bits axes axisInside i room)
  change (if bits (positions n (anchor::axes) inside 0) = true then
    value (fun i : Fin axes.length => bits (positions n (anchor::axes) inside i.succ)) else 1) * wave bits = _
  rw [anchorBit,tailBits]
  change (if coordinate bits anchor = true then
    (trace.events.toList.map (fun e => diagonalValue artifact trace.width e (bits ∘ positions n axes axisInside))).prod
    else 1) * wave bits = _
  rw [factors]


end Qleisli.HierarchicalFourierRoute
