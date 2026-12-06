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

noncomputable def gateFactor (bits : Nat → Bool) : Gate → ℂ
  | .phase _ axis j k => if bits axis then phase j k else 1
  | .hadamard .. => 1

private theorem scaled_factor (bits : Nat → Bool) (count : Nat) (gate : Gate) :
    gateFactor bits (Gate.scaled count gate) = gateFactor bits gate ^ count := by
  cases gate with
  | hadamard index axis => simp [Gate.scaled,gateFactor]
  | phase anchor axis j k =>
    cases selected : bits axis
    · simp [Gate.scaled,gateFactor,selected]
    · simp [Gate.scaled,gateFactor,selected,Nat.mul_comm count j,HierarchicalDiagonal.phase_power]

private theorem scaled_product (bits : Nat → Bool) (count : Nat) (gates : List Gate) :
    ((gates.map (Gate.scaled count)).map (gateFactor bits)).prod =
      ((gates.map (gateFactor bits)).prod)^count := by
  induction gates with
  | nil => simp
  | cons gate rest ih =>
    simp only [List.map_cons,List.prod_cons,scaled_factor,ih,mul_pow]

/-- A phase-only atom is diagonal on its exact local register. Its diagonal
coefficient is the product of the checked turns on the original axis names. -/
private structure DiagonalBlock (operations : Nat → Operator) (event : CircuitTrace.Event)
    (gates : List Gate) : Prop where
  off : ∀ out input : List Bool, out.length = event.positions.length →
    input.length = event.positions.length → out ≠ input →
    (operations event.atom).coefficient out input = 0
  on : ∀ bits : Nat → Bool,
    (operations event.atom).coefficient (event.positions.map bits) (event.positions.map bits) =
      (gates.map (gateFactor bits)).prod

private def readLabels (n : Nat) (frame : List Nat) (bits : Nat → Bool) : Fin n → Bool :=
  fun i => bits (QleisliKernel.Layout.indexAt frame i.val)

private theorem readLabels_list (frame : List Nat) (bits : Nat → Bool) :
    List.ofFn (readLabels frame.length frame bits) = frame.map bits := by
  apply List.ext_getElem
  · simp
  · intro i left right
    have bound : i < frame.length := by simpa using right
    simp [readLabels,QleisliKernel.Layout.indexAt,bound]

private theorem diagonal_off (n : Nat) (op : Operator) (a : (Fin n → Bool) → ℂ)
    (checked : matrixAt n n op = Matrix.diagonal a) (out input : List Bool)
    (hi : out.length = n) (ho : input.length = n) (different : out ≠ input) :
    op.coefficient out input = 0 := by
  let outBits : Fin n → Bool := fun i => out[i.val]'(by rw [hi]; exact i.isLt)
  let inBits : Fin n → Bool := fun i => input[i.val]'(by rw [ho]; exact i.isLt)
  have outList : List.ofFn outBits = out := by
    apply List.ext_getElem
    · simp [hi]
    · intro i left right
      simp [outBits]
  have inList : List.ofFn inBits = input := by
    apply List.ext_getElem
    · simp [ho]
    · intro i left right
      simp [inBits]
  have unequal : outBits ≠ inBits := fun same => different (by rw [← outList, ← inList, same])
  have entry := congrFun (congrFun checked outBits) inBits
  simpa only [matrixAt,outList,inList,Matrix.diagonal_apply_ne _ unequal] using entry

private theorem diagonal_on (op : Operator) (frame : List Nat) (a : (Fin frame.length → Bool) → ℂ)
    (checked : matrixAt frame.length frame.length op = Matrix.diagonal a) (bits : Nat → Bool) :
    op.coefficient (frame.map bits) (frame.map bits) = a (readLabels frame.length frame bits) := by
  have atBits := congrFun (congrFun checked (readLabels frame.length frame bits))
    (readLabels frame.length frame bits)
  simpa only [matrixAt,readLabels_list,Matrix.diagonal_apply_eq] using atBits

private noncomputable def eventValue (operations : Nat → Operator) (n : Nat) (event : CircuitTrace.Event)
    (bits : Fin n → Bool) : ℂ := eventMatrix operations n event bits bits

private noncomputable def traceValue (operations : Nat → Operator) (trace : CircuitTrace.Trace)
    (bits : Fin trace.width → Bool) : ℂ :=
  (trace.events.toList.map (fun event => eventValue operations trace.width event bits)).prod

private theorem event_diagonal_of_block (operations : Nat → Operator) (n : Nat)
    (event : CircuitTrace.Event) (frame : List Nat) (gates : List Gate)
    (bounded : ∀ i ∈ event.positions, i < n)
    (block : DiagonalBlock operations (CircuitTrace.transport frame event) gates) :
    eventMatrix operations n event = Matrix.diagonal (eventValue operations n event) := by
  classical
  let localValues := fun bits => matrixAt event.positions.length event.positions.length (operations event.atom) bits bits
  have localDiagonal : matrixAt event.positions.length event.positions.length (operations event.atom) =
      Matrix.diagonal localValues := by
    ext output input
    by_cases same : output = input
    · subst output
      simp [localValues]
    · rw [Matrix.diagonal_apply_ne _ same]
      apply block.off
      · simp [CircuitTrace.transport]
      · simp [CircuitTrace.transport]
      · simpa using same
  have lifted := diagonal_event operations n event bounded localValues localDiagonal
  rw [lifted]
  congr 1
  funext bits
  simp only [eventValue,lifted,Matrix.diagonal_apply_eq]

private theorem event_factors (operations : Nat → Operator) (n : Nat) (event : CircuitTrace.Event)
    (frame : List Nat) (gates : List Gate) (bits : Nat → Bool)
    (bounded : ∀ i ∈ event.positions, i < n)
    (block : DiagonalBlock operations (CircuitTrace.transport frame event) gates) :
    eventValue operations n event (readLabels n frame bits) = (gates.map (gateFactor bits)).prod := by
  classical
  have selected : HierarchicalWiring.select event.positions (List.ofFn (readLabels n frame bits)) =
      (CircuitTrace.transport frame event).positions.map bits := by
    rw [HierarchicalCircuitTrace.selected_ofFn n event.positions bounded]
    simp only [CircuitTrace.transport,List.map_map]
    apply List.ext_getElem
    · simp
    · intro i left right
      simp [readLabels,positions]
  rw [eventValue,eventMatrix,ite_eq_left (fun _ _ => rfl),selected]
  exact block.on bits

private theorem trace_factors_aux (operations : Nat → Operator) (n : Nat) (frame : List Nat)
    (events : List CircuitTrace.Event) (blocks : Blocks)
    (matched : events.map (CircuitTrace.transport frame) = blocks.map Prod.fst)
    (bounded : ∀ event ∈ events, ∀ i ∈ event.positions, i < n)
    (diagonal : ∀ entry ∈ blocks, DiagonalBlock operations entry.1 entry.2)
    (bits : Nat → Bool) :
    (events.map (fun e => eventValue operations n e (readLabels n frame bits))).prod =
      ((blocks.flatMap Prod.snd).map (gateFactor bits)).prod := by
  induction events generalizing blocks with
  | nil =>
    have empty : blocks = [] := by simpa using matched.symm
    simp [empty]
  | cons event rest ih =>
    cases blocks with
    | nil => simp at matched
    | cons entry restBlocks =>
      simp only [List.map_cons,List.cons.injEq] at matched
      have placed : DiagonalBlock operations (CircuitTrace.transport frame event) entry.2 :=
        matched.1 ▸ diagonal entry List.mem_cons_self
      have here := event_factors operations n event frame entry.2 bits (bounded event List.mem_cons_self) placed
      have tail := ih restBlocks matched.2 (fun e h => bounded e (List.mem_cons_of_mem _ h))
        (fun e h => diagonal e (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,List.prod_append,here,tail]

/-- Closed phase words use the same full local coordinates in their diagonal
matrix and in their ordered product of exact coefficients. -/
private theorem trace_diagonal_of_blocks (operations : Nat → Operator) (trace : CircuitTrace.Trace)
    (frame : List Nat) (blocks : Blocks) (framed : Framed trace frame frame)
    (matched : framedEvents trace frame = blocks.map Prod.fst) (distinct : frame.Nodup)
    (diagonal : ∀ entry ∈ blocks, DiagonalBlock operations entry.1 entry.2) :
    HierarchicalCircuitTrace.meaning operations trace = Matrix.diagonal (traceValue operations trace) ∧
      ∀ bits : Nat → Bool, traceValue operations trace (readLabels trace.width frame bits) =
        ((blocks.flatMap Prod.snd).map (gateFactor bits)).prod := by
  have route := HierarchicalFourierWord.range_of_restored_axes trace.route frame
    (by simpa only [framed.width] using framed.routing.1) distinct framed.route.symm
  rw [← framed.width] at route
  refine ⟨HierarchicalFourierWord.trace_diagonal operations trace route (eventValue operations trace.width) ?_,?_⟩
  · intro event member
    have mapped : CircuitTrace.transport frame event ∈ blocks.map Prod.fst := by
      rw [← matched]
      exact List.mem_map.mpr ⟨event,member,rfl⟩
    obtain ⟨entry,occurs,placed⟩ := List.mem_map.mp mapped
    exact event_diagonal_of_block operations trace.width event frame entry.2 (framed.routing.2 event member)
      (placed ▸ diagonal entry occurs)
  · intro bits
    exact trace_factors_aux operations trace.width frame trace.events.toList blocks matched framed.routing.2 diagonal bits

private theorem block_diagonal (leaves : Leaves Operator) (artifact : Artifact) (operations : Nat → Operator)
    (equations : AtomEquations leaves artifact (originalAtoms artifact) operations)
    {mode : Option Nat} {event : CircuitTrace.Event} {gates : List Gate}
    (block : Block artifact mode event gates) (phaseOnly : mode.isSome = true)
    (distinct : event.positions.Nodup) : DiagonalBlock operations event gates := by
  induction block with
  | leaf => contradiction
  | control => contradiction
  | phase index anchor axis owner j k d port found body ports owns input output =>
    rw [Ports.wireCount_eq_wires] at input output
    have op := phase_operation leaves artifact operations equations index d owner j k found body
    have shape := single_phase_at d.interface port owner j k ports owns input output
    have diagonal : matrixAt 1 1 (operations index) = Matrix.diagonal (fun bits => if bits 0 then phase j k else 1) :=
      op ▸ shape.2.2
    refine ⟨diagonal_off 1 (operations index) _ diagonal,?_⟩
    intro bits
    simpa [readLabels,QleisliKernel.Layout.indexAt,gateFactor] using
      diagonal_on (operations index) [axis] _ diagonal bits
  | repetition index child count anchor d axes gates found body trace blocks origin framed events word
      originals childDistinct input output ih =>
    have closed := trace_diagonal_of_blocks operations trace axes blocks framed events distinct
      (fun entry member => ih entry member rfl (childDistinct distinct entry member))
    obtain ⟨fuel,childOp,read,childTrace⟩ :=
      origin_evaluates leaves artifact (originalAtoms artifact) operations equations child trace origin
    obtain ⟨size,route,traceEvents⟩ := trace
    have widthEq : size = axes.length := framed.width
    subst size
    let trace : CircuitTrace.Trace := ⟨axes.length,route,traceEvents⟩
    let values := traceValue operations trace
    have diagonal : HierarchicalDiagonal.At axes.length childOp values :=
      ⟨childTrace.1,childTrace.2.1,childTrace.2.2.trans closed.1⟩
    have presented : physical algebra leaves artifact (fuel+1) index =
        some (apply d.interface (.power count) [childOp]) := by
      rw [physical_step algebra leaves artifact fuel index d (.power count) [child] found
        (by simp [physicalCode,body])]
      simp [read]
      rfl
    obtain ⟨more,evaluated,_,_⟩ := original_equation leaves artifact operations equations index d found
      (by simp [atomicBody,body])
    have actual : operations index = apply d.interface (.power count) [childOp] :=
      evaluate_unique algebra (definition leaves artifact) _ _ _ _ _ evaluated presented
    rw [Ports.wireCount_eq_wires] at input output
    have repeated := HierarchicalDiagonal.apply_power_at d.interface axes.length count childOp values input output diagonal
    have obs : matrixAt axes.length axes.length (operations index) =
        Matrix.diagonal (fun bits => values bits ^ count) := actual ▸ repeated.2.2
    refine ⟨diagonal_off axes.length (operations index) _ obs,?_⟩
    intro bits
    rw [diagonal_on (operations index) axes _ obs bits,scaled_product]
    exact congrArg (fun v : ℂ => v^count) (by simpa only [word] using closed.2 bits)

private theorem act_phase_group (anchor n : Nat) (gates : List Gate)
    (phases : ∀ gate ∈ gates, ∃ axis j k, gate = .phase anchor axis j k)
    (wave : Wave n) (bits : Fin n → Bool) :
    ((gates.map Gate.event).foldl act wave) bits =
      (if coordinate bits anchor then (gates.map (gateFactor (coordinate bits))).prod else 1) * wave bits := by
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
  let value := traceValue operations trace
  have closed := trace_diagonal_of_blocks operations trace axes blocks matched.framed matched.events distinct
    (fun entry member => block_diagonal leaves artifact operations equations
      (matched.original entry member) rfl (matched.distinct distinct entry member))
  have diagonal : HierarchicalDiagonal.At axes.length childOp value :=
    ⟨childTrace.1,childTrace.2.1,childTrace.2.2.trans closed.1⟩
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
  have tailBits : (fun i : Fin axes.length => bits (positions n (anchor::axes) inside i.succ)) =
      readLabels axes.length axes (coordinate bits) := by
    funext i
    have bound : axes[i.val] < n := inside _ (List.mem_cons_of_mem _ (List.getElem_mem i.isLt))
    simp [readLabels,coordinate,positions,QleisliKernel.Layout.indexAt,bound]
  change (if bits (positions n (anchor::axes) inside 0) = true then
    value (fun i : Fin axes.length => bits (positions n (anchor::axes) inside i.succ)) else 1) * wave bits = _
  rw [anchorBit,tailBits]
  have factors : value (readLabels axes.length axes (coordinate bits)) =
      (gates.map (gateFactor (coordinate bits))).prod := by
    simpa only [matched.word] using closed.2 (coordinate bits)
  rw [factors]


end Qleisli.HierarchicalFourierRoute
