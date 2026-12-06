import Qleisli.HierarchicalCircuitTraceStream
import QleisliKernel.Hierarchical.FourierRoute

/-! Normalize the actual Fourier walk into ordered events with original operation evidence.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace Qleisli.HierarchicalFourierRoute
open QleisliKernel.Hierarchical
open Artifact FourierRoute HierarchicalCircuitTraceStream
open CircuitTraceStream (Reads reads_header)

/-- Leaves are bound to their finite realization, and a positive control is
bound to the selected diagonal body. Their interfaces come from the original IR. -/
def atomicBody : Body → Bool
  | .leaf _ | .dyadicPhase .. | .control _ true | .repeatOp .. => true
  | _ => false

def originalAtoms (artifact : Artifact) : Array CircuitTrace.Atom :=
  (Array.range artifact.definitions.size).filterMap fun i => do
    let d ← artifact.definitions[i]?
    if atomicBody d.body then some ⟨i,d.interface⟩ else none

theorem member_origin (artifact : Artifact) (atom : CircuitTrace.Atom)
    (member : atom ∈ originalAtoms artifact) :
    ∃ definition, artifact.definitions[atom.index]? = some definition ∧
      atomicBody definition.body = true ∧ atom.interface = definition.interface := by
  obtain ⟨i,_,found⟩ := Array.mem_filterMap.mp member
  cases lookup : artifact.definitions[i]? with
  | none => simp [lookup,bind,Option.bind] at found
  | some definition =>
    simp only [lookup,bind,Option.bind] at found
    split at found
    next marked =>
      cases Option.some.inj found
      exact ⟨definition,lookup,marked,rfl⟩
    next cleared => contradiction

theorem find_original (artifact : Artifact) (i : Nat) (d : Definition)
    (found : artifact.definitions[i]? = some d) :
    (originalAtoms artifact).find? (fun atom => atom.index == i) =
      if atomicBody d.body then some ⟨i,d.interface⟩ else none := by
  cases looked : (originalAtoms artifact).find? (fun atom => atom.index == i) with
  | none =>
    cases marked : atomicBody d.body with
    | false => simp
    | true =>
      have member : (⟨i,d.interface⟩ : CircuitTrace.Atom) ∈ originalAtoms artifact := by
        apply Array.mem_filterMap.mpr
        exact ⟨i,Array.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1,
          by simp [found,bind,Option.bind,marked]⟩
      have impossible := Array.find?_eq_none.mp looked _ member
      simp at impossible
  | some atom =>
    have index : atom.index = i := by simpa using Array.find?_some looked
    obtain ⟨definition,lookup,marked,interface⟩ := member_origin artifact atom (Array.mem_of_find?_eq_some looked)
    rw [index,found] at lookup
    cases Option.some.inj lookup
    simp only [marked,ite_true,Option.some.injEq]
    cases atom
    simp_all

theorem project_original (artifact : Artifact) (i : Nat) (d : Definition)
    (found : artifact.definitions[i]? = some d) (selected : atomicBody d.body = true) :
    CircuitTrace.project (originalAtoms artifact) i d = some ⟨.atom i,[]⟩ := by
  simp [CircuitTrace.project,find_original _ _ _ found,selected]

theorem project_wiring (artifact : Artifact) (i : Nat) (d : Definition) {node : Wiring.Node}
    (found : artifact.definitions[i]? = some d) (routed : Wiring.project d = some node) :
    CircuitTrace.project (originalAtoms artifact) i d =
      some ⟨HierarchicalCircuitTrace.ofWiring node.operation,node.children⟩ := by
  have structural : atomicBody d.body = false := by
    cases body : d.body <;> simp [body,Wiring.project,atomicBody] at routed ⊢
  simp only [CircuitTrace.project,find_original _ _ _ found,structural,Bool.false_eq_true,ite_false,
    routed,bind,Option.bind,pure]
  cases node.operation <;> rfl

abbrev Blocks := List (CircuitTrace.Event × List Gate)

/-- Each block describes one original atom in its actual ordered coordinates.
A positive control retains its own checked walk through the diagonal child. -/
inductive Block (artifact : Artifact) : Option Nat → CircuitTrace.Event → List Gate → Prop where
  | leaf (index axis : Nat) (d : Definition) (bytes : ByteArray)
      (found : artifact.definitions[index]? = some d) (body : d.body = .leaf bytes) :
      Block artifact none ⟨index,[axis]⟩ [.hadamard index axis]
  | phase (index anchor axis owner j k : Nat) (d : Definition) (port : QuantumPort)
      (found : artifact.definitions[index]? = some d) (body : d.body = .dyadicPhase owner j k)
      (ports : d.interface.inputs.quantum = #[port]) (owns : port.owner = owner)
      (input : Ports.wireCount d.interface.inputs = 1) (output : Ports.wireCount d.interface.outputs = 1) :
      Block artifact (some anchor) ⟨index,[axis]⟩ [.phase anchor axis j k]
  | control (index child anchor : Nat) (d : Definition) (axes : List Nat) (gates : List Gate)
      (found : artifact.definitions[index]? = some d) (body : d.body = .control child true)
      (inside : Traverses artifact (some anchor) child axes axes gates)
      (input : Ports.wireCount d.interface.inputs = axes.length + 1)
      (output : Ports.wireCount d.interface.outputs = axes.length + 1) :
      Block artifact none ⟨index,anchor::axes⟩ gates
  | repetition (index child count anchor : Nat) (d : Definition) (axes : List Nat) (gates : List Gate)
      (found : artifact.definitions[index]? = some d) (body : d.body = .repeatOp count child)
      (trace : CircuitTrace.Trace) (blocks : Blocks)
      (origin : Origin artifact (originalAtoms artifact) child trace)
      (framed : Framed trace axes axes)
      (events : framedEvents trace axes = blocks.map Prod.fst)
      (word : gates = blocks.flatMap Prod.snd)
      (original : ∀ entry ∈ blocks, Block artifact (some anchor) entry.1 entry.2)
      (distinct : axes.Nodup → ∀ entry ∈ blocks, entry.1.positions.Nodup)
      (input : Ports.wireCount d.interface.inputs = axes.length)
      (output : Ports.wireCount d.interface.outputs = axes.length) :
      Block artifact (some anchor) ⟨index,axes⟩ (gates.map (Gate.scaled count))

structure Matches (artifact : Artifact) (control : Option Nat) (trace : CircuitTrace.Trace)
    (input output : List Nat) (gates : List Gate) (blocks : Blocks) : Prop where
  framed : Framed trace input output
  events : framedEvents trace input = blocks.map Prod.fst
  word : gates = blocks.flatMap Prod.snd
  original : ∀ entry ∈ blocks, Block artifact control entry.1 entry.2
  distinct : input.Nodup → ∀ entry ∈ blocks, entry.1.positions.Nodup

private theorem Matches.compose {artifact : Artifact} {control : Option Nat}
    {first second : CircuitTrace.Trace} {input middle output : List Nat}
    {leftGates rightGates : List Gate} {leftBlocks rightBlocks : Blocks}
    (left : Matches artifact control first input middle leftGates leftBlocks)
    (right : Matches artifact control second middle output rightGates rightBlocks) :
    ∃ trace, CircuitTrace.compose first second = some trace ∧
      Matches artifact control trace input output (leftGates ++ rightGates) (leftBlocks ++ rightBlocks) := by
  obtain ⟨trace,evaluated,framed,events⟩ := left.framed.compose right.framed
  refine ⟨trace,evaluated,framed,?_,?_,?_,?_⟩
  · simp [events,left.events,right.events]
  · simp [left.word,right.word]
  · intro entry appears
    rcases List.mem_append.mp appears with member | member
    · exact left.original entry member
    · exact right.original entry member
  · intro valid entry appears
    rcases List.mem_append.mp appears with member | member
    · exact left.distinct valid entry member
    · exact right.distinct (left.framed.perm.nodup_iff.mpr valid) entry member

private theorem normalizeSegments (artifact : Artifact) (control : Option Nat)
    (steps : List FourierRoute.Segment) (initial current output : List Nat)
    (links : FourierRoute.chained current output steps) (base : CircuitTrace.Trace)
    (baseGates : List Gate) (baseBlocks : Blocks)
    (start : Matches artifact control base initial current baseGates baseBlocks)
    (ready : ∀ s ∈ steps, ∃ trace blocks,
      Origin artifact (originalAtoms artifact) s.index trace ∧
        Matches artifact control trace s.before s.after s.gates blocks) :
    ∃ traces result blocks, traces.length = steps.length ∧
      (∀ child trace, (child,trace) ∈ (steps.map FourierRoute.Segment.index).zip traces →
        Origin artifact (originalAtoms artifact) child trace) ∧
      traces.foldlM CircuitTrace.compose base = some result ∧
      Matches artifact control result initial output (baseGates ++ steps.flatMap FourierRoute.Segment.gates) blocks := by
  induction steps generalizing current base baseGates baseBlocks with
  | nil =>
    change current = output at links
    subst current
    exact ⟨[],base,baseBlocks,rfl,by simp,rfl,by simpa using start⟩
  | cons step rest ih =>
    change current = step.before ∧ FourierRoute.chained step.after output rest at links
    obtain ⟨rfl,restLinked⟩ := links
    obtain ⟨head,headBlocks,headOrigin,headMatch⟩ := ready step List.mem_cons_self
    obtain ⟨joined,combined,joinMatch⟩ := start.compose headMatch
    obtain ⟨traces,result,blocks,count,origins,following,resultMatch⟩ :=
      ih step.after restLinked joined (baseGates ++ step.gates) (baseBlocks ++ headBlocks) joinMatch
        (fun next member => ready next (List.mem_cons_of_mem _ member))
    refine ⟨head::traces,result,blocks,by simp [count],?_,by simp [List.foldlM,combined,following],?_⟩
    · intro child trace appears
      simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at appears
      rcases appears with equal | later
      · rcases Prod.mk.inj equal with ⟨rfl,rfl⟩
        exact headOrigin
      · exact origins child trace later
    · simpa only [List.flatMap_cons,List.append_assoc] using resultMatch

private theorem read_widths {artifact : Artifact} {i n : Nat} {d : Definition}
    (found : artifact.definitions[i]? = some d)
    (read : Reads artifact (originalAtoms artifact) i n (.atom i) []) :
    Ports.wireCount d.interface.inputs = n ∧ Ports.wireCount d.interface.outputs = n := by
  obtain ⟨actual,present,_,_,_,input,output⟩ := reads_header read
  rw [found] at present
  cases Option.some.inj present
  exact ⟨input,output⟩

private theorem atom_origin (artifact : Artifact) (i : Nat) (input : List Nat)
    (read : Reads artifact (originalAtoms artifact) i input.length (.atom i) []) :
    Origin artifact (originalAtoms artifact) i (CircuitTrace.atomic i input.length) :=
  .node i _ (.atom i) [] [] read rfl (by simp) rfl (Framed.atomic input i).1.routing

private theorem origin_width {artifact : Artifact} {index : Nat} {trace : CircuitTrace.Trace}
    (proof : Origin artifact (originalAtoms artifact) index trace) :
    ∃ d, artifact.definitions[index]? = some d ∧ Ports.wireCount d.interface.inputs = trace.width := by
  cases proof with
  | node _ _ _ _ _ read =>
    obtain ⟨d,found,_,_,_,width,_⟩ := reads_header read
    exact ⟨d,found,width⟩

/-- Both the original-body evaluation tree and the exact ordered Fourier word
follow from one accepted native coordinate walk. -/
theorem normalize {artifact : Artifact} {control : Option Nat} {root : Nat}
    {input output : List Nat} {gates : List Gate}
    (walked : Traverses artifact control root input output gates) :
    ∃ trace blocks, Origin artifact (originalAtoms artifact) root trace ∧
      Matches artifact control trace input output gates blocks := by
  induction walked with
  | leaf i axis d bytes found body header =>
    have read : Reads artifact (originalAtoms artifact) i 1 (.atom i) [] :=
      ⟨d,found,header,project_original artifact i d found (by simp [atomicBody,body])⟩
    obtain ⟨framed,events⟩ := Framed.atomic [axis] i
    refine ⟨_,[(⟨i,[axis]⟩,[.hadamard i axis])],atom_origin artifact i [axis] read,
      framed,events,rfl,?_,by simp⟩
    intro entry member
    rcases List.mem_singleton.mp member with rfl
    exact Block.leaf i axis d bytes found body
  | phase i anchor axis owner j k d found body header bit =>
    have read : Reads artifact (originalAtoms artifact) i 1 (.atom i) [] :=
      ⟨d,found,header,project_original artifact i d found (by simp [atomicBody,body])⟩
    obtain ⟨port,ports,owns⟩ := phaseBit_fields bit
    obtain ⟨framed,events⟩ := Framed.atomic [axis] i
    refine ⟨_,[(⟨i,[axis]⟩,[.phase anchor axis j k])],atom_origin artifact i [axis] read,
      framed,events,rfl,?_,by simp⟩
    intro entry member
    rcases List.mem_singleton.mp member with rfl
    obtain ⟨input,output⟩ := read_widths found read
    exact Block.phase i anchor axis owner j k d port found body ports owns input output
  | control i child anchor d axes gates found body header inner ih =>
    have read : Reads artifact (originalAtoms artifact) i (anchor::axes).length (.atom i) [] :=
      ⟨d,found,header,project_original artifact i d found (by simp [atomicBody,body])⟩
    obtain ⟨framed,events⟩ := Framed.atomic (anchor::axes) i
    refine ⟨_,[(⟨i,anchor::axes⟩,gates)],atom_origin artifact i (anchor::axes) read,
      framed,events,by simp,?_,by simp⟩
    intro entry member
    rcases List.mem_singleton.mp member with rfl
    obtain ⟨input,output⟩ := read_widths found read
    exact Block.control i child anchor d axes gates found body inner input output
  | repetition i child count anchor d axes gates found body header inner ih =>
    have read : Reads artifact (originalAtoms artifact) i axes.length (.atom i) [] :=
      ⟨d,found,header,project_original artifact i d found (by simp [atomicBody,body])⟩
    obtain ⟨trace,blocks,origin,matched⟩ := ih
    obtain ⟨framed,events⟩ := Framed.atomic axes i
    refine ⟨_,[(⟨i,axes⟩,gates.map (Gate.scaled count))],atom_origin artifact i axes read,
      framed,events,by simp,?_,by simp⟩
    intro entry member
    rcases List.mem_singleton.mp member with rfl
    obtain ⟨input,output⟩ := read_widths found read
    exact Block.repetition i child count anchor d axes gates found body trace blocks origin
      matched.framed matched.events matched.word matched.original matched.distinct input output
  | sequence control i d children input output steps found body header indices links walked ih =>
    have init : Matches artifact control (CircuitTrace.identity input.length) input input [] [] :=
      ⟨Framed.identity input,rfl,rfl,by simp,by simp⟩
    obtain ⟨traces,result,blocks,count,origins,evaluated,matching⟩ :=
      normalizeSegments artifact control steps input input output links _ [] [] init ih
    have read : Reads artifact (originalAtoms artifact) i result.width .sequence children.toList := by
      rw [matching.framed.width]
      exact ⟨d,found,header,project_wiring artifact i d found (node := ⟨.sequence,children.toList⟩)
        (by simp [Wiring.project,body])⟩
    have native : CircuitTrace.eval result.width .sequence traces = some result := by
      simpa only [CircuitTrace.eval,matching.framed.width] using evaluated
    refine ⟨result,blocks,.node i _ .sequence children.toList traces read
      (count.trans (by rw [← indices,List.length_map])) ?_ native matching.framed.routing,?_⟩
    · simpa only [indices] using origins
    · simpa only [List.nil_append] using matching
  | tensor control i left right d leftDef input outLeft outRight leftGates rightGates found body
      header leftFound first second ihLeft ihRight =>
    obtain ⟨a,aBlocks,aOrigin,aMatch⟩ := ihLeft
    obtain ⟨b,bBlocks,bOrigin,bMatch⟩ := ihRight
    obtain ⟨actual,present,width⟩ := origin_width aOrigin
    rw [leftFound] at present
    cases Option.some.inj present
    rw [width] at aMatch bMatch
    obtain ⟨framed,events⟩ := aMatch.framed.tensor bMatch.framed
    have read : Reads artifact (originalAtoms artifact) i (CircuitTrace.tensor a b).width .tensor [left,right] := by
      rw [framed.width]
      exact ⟨d,found,header,project_wiring artifact i d found (node := ⟨.tensor,[left,right]⟩)
        (by simp [Wiring.project,body])⟩
    refine ⟨_,aBlocks ++ bBlocks,.node i _ .tensor [left,right] [a,b] read rfl ?_ rfl framed.routing,
      framed,?_,?_,?_,?_⟩
    · intro child sub appears
      change (child,sub) ∈ [(left,a),(right,b)] at appears
      simp only [List.mem_cons,List.not_mem_nil,or_false] at appears
      rcases appears with here | there
      · rcases Prod.mk.inj here with ⟨rfl,rfl⟩
        exact aOrigin
      · rcases Prod.mk.inj there with ⟨rfl,rfl⟩
        exact bOrigin
    · simp [events,aMatch.events,bMatch.events]
    · simp [aMatch.word,bMatch.word]
    · intro entry appears
      rcases List.mem_append.mp appears with here | there
      · exact aMatch.original entry here
      · exact bMatch.original entry there
    · intro distinct entry appears
      rcases List.mem_append.mp appears with here | there
      · exact aMatch.distinct (distinct.sublist (List.take_sublist _ _)) entry here
      · exact bMatch.distinct (distinct.sublist (List.drop_sublist _ _)) entry there
  | route control i d input output found header applied =>
    obtain ⟨positions,routed,count,distinct,gathered⟩ := FourierRoute.route_fields d input output applied
    have framed := Framed.gather input positions output count distinct gathered
    have read : Reads artifact (originalAtoms artifact) i input.length (.route positions) [] :=
      ⟨d,found,header,project_wiring artifact i d found routed⟩
    exact ⟨_,[],.node i _ (.route positions) [] [] read rfl (by simp) rfl framed.routing,
      framed,rfl,rfl,by simp,by simp⟩

end Qleisli.HierarchicalFourierRoute
