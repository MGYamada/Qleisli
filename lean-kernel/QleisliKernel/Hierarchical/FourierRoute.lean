import QleisliKernel.Hierarchical.FourierWord
import QleisliKernel.Hierarchical.Wiring

/-! Read the Fourier gate word from the actual ordinary hierarchical circuit.
The walk follows original dependencies and tracks coordinates without
constructing intermediate traces or expanding a dense matrix. A successful
walk leaves an independent phase-fixed obligation for every selected leaf.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.Hierarchical.FourierRoute
open Artifact

inductive Gate where
  | hadamard (leaf axis : Nat)
  | phase (control target numerator exponent : Nat)
  deriving Repr

def Gate.event : Gate → FourierWord.Event
  | .hadamard _ axis => .hadamard axis
  | .phase control target j k => .controlledPhase control target j k

def Gate.leaf : Gate → Option Nat
  | .hadamard index _ => some index
  | .phase .. => none

/-- Scaling is used only on the emitted phase word of a closed diagonal child. -/
def Gate.scaled (count : Nat) : Gate → Gate
  | .hadamard index axis => .hadamard index axis
  | .phase anchor target j k => .phase anchor target (count*j) k

private def Gate.boundedPhase : Gate → Bool
  | .hadamard .. => false
  | .phase _ _ j k => angleValid j k

structure Cursor where
  axes : List Nat
  gates : Array Gate
  visits : Nat
  deriving Repr

private def require {α : Type} (value : Option α) : Except Error α :=
  match value with | some item => .ok item | none => .error .contract

private def emit (state : Cursor) (gate : Gate) : Except Error Cursor :=
  if state.gates.size < 36 then .ok {state with gates := state.gates.push gate} else .error .limit

private def aligned (d : Definition) (width : Nat) : Bool :=
  decide (d.effect = Effect.unitary) && NodeTyping.quantumOnly d.interface &&
    Ports.wireCount d.interface.inputs == width && Ports.wireCount d.interface.outputs == width

private def phaseBit (d : Definition) (target j k : Nat) : Bool :=
  match d.interface.inputs.quantum[0]? with
  | some port => d.interface.inputs.quantum.size == 1 && NodeTyping.phase d target &&
      angleValid j k && port.basis == #[.bit]
  | none => false

theorem phaseBit_fields {d : Definition} {target j k : Nat}
    (checked : phaseBit d target j k = true) :
    ∃ port, d.interface.inputs.quantum = #[port] ∧ port.owner = target := by
  unfold phaseBit at checked
  cases found : d.interface.inputs.quantum[0]? with
  | none => simp [found] at checked
  | some port =>
    simp only [found,Bool.and_eq_true,beq_iff_eq] at checked
    have fields : d.interface.inputs.quantum = #[port] := by
      apply Array.ext checked.1.1.1
      intro i inside singleton
      have zero : i = 0 := by simpa using singleton
      subst i
      exact (Array.getElem?_eq_some_iff.mp found).2
    have owner : port.owner = target := by
      have phase := checked.1.1.2
      simp [NodeTyping.phase,fields] at phase
      exact phase.2.1
    exact ⟨port,fields,owner⟩

private def route (d : Definition) (axes : List Nat) : Option (List Nat) := do
  let ⟨.route positions,[]⟩ ← Wiring.project d | none
  if positions.length != axes.length || !positions.Nodup then none else
    positions.mapM (fun i => axes[i]?)

private def runBody (artifact : Artifact) (work : Nat)
    (recurse : Nat → Option Nat → Cursor → Except Error Cursor)
    (index : Nat) (control : Option Nat) (state : Cursor) (d : Definition) : Except Error Cursor := do
  match d.body with
  | .leaf _ =>
    match control,state.axes with
    | none,[axis] => emit state (.hadamard index axis)
    | _,_ => throw .contract
  | .dyadicPhase target j k =>
    match control,state.axes with
    | some anchor,[axis] =>
      if phaseBit d target j k then emit state (.phase anchor axis j k) else throw .contract
    | _,_ => throw .contract
  | .control child true =>
    match control,state.axes with
    | none,anchor::axes =>
      let next ← recurse child (some anchor) {state with axes := axes}
      if next.axes == axes then return {next with axes := state.axes} else throw .contract
    | _,_ => throw .contract
  | .repeatOp count child =>
    match control with
    | none => throw .contract
    | some _ =>
      if count > 4096 then throw .contract else
        let checked ← recurse child control {state with gates := #[]}
        let paid := checked.visits + 24 + 16 * checked.gates.size
        if paid > work then throw .limit else
        if checked.axes = state.axes then
          if state.gates.size + checked.gates.size > 36 then throw .limit else
            let scaled := checked.gates.map (Gate.scaled count)
            if scaled.all Gate.boundedPhase then return {state with gates := state.gates ++ scaled, visits := paid}
            else throw .contract
        else throw .contract
  | .sequence children =>
    children.toList.foldlM (fun current child => recurse child control current) state
  | .tensor left right =>
    let leftDefinition ← require artifact.definitions[left]?
    let header := leftDefinition.interface.scan
    if state.visits + header > work then throw .limit else
      let count := Ports.wireCount leftDefinition.interface.inputs
      let a ← recurse left control {state with axes := state.axes.take count, visits := state.visits+header}
      let b ← recurse right control {a with axes := state.axes.drop count}
      return {b with axes := a.axes ++ b.axes}
  | .structural _ | .rewire _ =>
    let axes ← require (route d state.axes)
    return {state with axes}
  | _ => throw .contract

private def charge (d : Definition) (width : Nat) : Nat :=
  Wiring.scan d + 8 * (1 + width)^2

private def walk (artifact : Artifact) (work fuel : Nat) : Nat → Option Nat → Cursor → Except Error Cursor :=
  Nat.rec (fun _ _ _ => .error .limit) (fun _ recurse index control state => do
    let d ← require artifact.definitions[index]?
    let cost := charge d state.axes.length
    if state.visits + cost > work then throw .limit else
      if aligned d state.axes.length then
        runBody artifact work recurse index control {state with visits := state.visits+cost} d
      else throw .contract) fuel

structure Pending where
  gates : Array Gate
  visits : Nat
  deriving Repr

/-- Use the same structural budget as ordinary typing. Callers must first
check the whole artifact and pass the remaining work for this root. The
returned leaves still require the separate exact, full-byte checks. -/
def inspect (artifact : Artifact) (root width available : Nat) : Except Error Pending := do
  if width = 0 || width > 8 || available > Limits.maxVisits then throw .limit else
    let result ← walk artifact available Limits.maxDepth root none ⟨List.range width,#[],0⟩
    if result.axes != (List.range width).reverse then throw .contract else
      let used ← FourierWord.check width (result.gates.map Gate.event) (available-result.visits)
      return ⟨result.gates,result.visits+used⟩

structure Segment where
  index : Nat
  before : List Nat
  after : List Nat
  gates : List Gate

/-- Ordered child frames, including the intermediate route at every boundary. -/
def chained (input output : List Nat) (segments : List Segment) : Prop :=
  (segments.foldr (fun first rest before => before = first.before ∧ rest first.after)
    (· = output)) input

/-- The coordinate read is bound to the original definitions, their child
order and their actual phase parameters. H keeps the original leaf index. -/
inductive Traverses (artifact : Artifact) : Option Nat → Nat → List Nat → List Nat → List Gate → Prop where
  | leaf (i axis : Nat) (d : Definition) (program : ByteArray)
      (found : artifact.definitions[i]? = some d) (body : d.body = .leaf program)
      (header : aligned d 1 = true) :
      Traverses artifact none i [axis] [axis] [.hadamard i axis]
  | phase (i anchor axis target j k : Nat) (d : Definition)
      (found : artifact.definitions[i]? = some d) (body : d.body = .dyadicPhase target j k)
      (header : aligned d 1 = true) (bit : phaseBit d target j k = true) :
      Traverses artifact (some anchor) i [axis] [axis] [.phase anchor axis j k]
  | control (i child anchor : Nat) (d : Definition) (axes : List Nat) (gates : List Gate)
      (found : artifact.definitions[i]? = some d) (body : d.body = .control child true)
      (header : aligned d (anchor::axes).length = true)
      (inner : Traverses artifact (some anchor) child axes axes gates) :
      Traverses artifact none i (anchor::axes) (anchor::axes) gates
  | repetition (i child count anchor : Nat) (d : Definition) (axes : List Nat) (gates : List Gate)
      (found : artifact.definitions[i]? = some d) (body : d.body = .repeatOp count child)
      (header : aligned d axes.length = true)
      (inner : Traverses artifact (some anchor) child axes axes gates) :
      Traverses artifact (some anchor) i axes axes (gates.map (Gate.scaled count))
  | sequence (control : Option Nat) (i : Nat) (d : Definition) (children : Array Nat)
      (input output : List Nat) (steps : List Segment)
      (found : artifact.definitions[i]? = some d) (body : d.body = .sequence children)
      (header : aligned d input.length = true)
      (indices : steps.map Segment.index = children.toList) (links : chained input output steps)
      (walked : ∀ step ∈ steps, Traverses artifact control step.index step.before step.after step.gates) :
      Traverses artifact control i input output (steps.flatMap Segment.gates)
  | tensor (control : Option Nat) (i left right : Nat) (d leftDef : Definition)
      (input outputsLeft outputsRight : List Nat) (leftGates rightGates : List Gate)
      (found : artifact.definitions[i]? = some d) (body : d.body = .tensor left right)
      (header : aligned d input.length = true)
      (leftFound : artifact.definitions[left]? = some leftDef)
      (first : Traverses artifact control left (input.take (Ports.wireCount leftDef.interface.inputs))
        outputsLeft leftGates)
      (second : Traverses artifact control right (input.drop (Ports.wireCount leftDef.interface.inputs))
        outputsRight rightGates) :
      Traverses artifact control i input (outputsLeft ++ outputsRight) (leftGates ++ rightGates)
  | route (control : Option Nat) (i : Nat) (d : Definition) (input output : List Nat)
      (found : artifact.definitions[i]? = some d) (header : aligned d input.length = true)
      (applied : route d input = some output) :
      Traverses artifact control i input output []

private def Reached (artifact : Artifact) (work : Nat) (control : Option Nat) (index : Nat)
    (before after : Cursor) : Prop :=
  before.visits ≤ after.visits ∧ after.visits ≤ work ∧
    ∃ gates, after.gates.toList = before.gates.toList ++ gates ∧
      Traverses artifact control index before.axes after.axes gates

private theorem emitted (artifact : Artifact) (work : Nat) (control : Option Nat) (index : Nat)
    (before after : Cursor) (gate : Gate) (available : before.visits ≤ work)
    (done : emit before gate = .ok after)
    (trace : Traverses artifact control index before.axes before.axes [gate]) :
    Reached artifact work control index before after := by
  unfold emit at done
  split at done
  · cases Except.ok.inj done
    exact ⟨Nat.le_refl _,available,[gate],by simp,trace⟩
  · contradiction

private theorem fold_traverses (artifact : Artifact) (work : Nat) (control : Option Nat)
    (recurse : Nat → Option Nat → Cursor → Except Error Cursor)
    (sound : ∀ index before after, recurse index control before = .ok after →
      before.visits ≤ work → Reached artifact work control index before after)
    (children : List Nat) (before after : Cursor) (available : before.visits ≤ work)
    (done : children.foldlM (fun current child => recurse child control current) before = .ok after) :
    before.visits ≤ after.visits ∧ after.visits ≤ work ∧
      ∃ steps : List Segment, steps.map Segment.index = children ∧ chained before.axes after.axes steps ∧
        after.gates.toList = before.gates.toList ++ steps.flatMap Segment.gates ∧
        ∀ step ∈ steps, Traverses artifact control step.index step.before step.after step.gates := by
  induction children generalizing before with
  | nil =>
    cases Except.ok.inj done
    exact ⟨Nat.le_refl _,available,[],rfl,rfl,by simp,by simp⟩
  | cons first rest ih =>
    cases check : recurse first control before with
    | error error => simp [List.foldlM,check,bind,Except.bind] at done
    | ok middle =>
      have tail : rest.foldlM (fun current child => recurse child control current) middle = .ok after := by
        simpa [List.foldlM,check,bind,Except.bind] using done
      obtain ⟨increased,within,gates,more,reached⟩ := sound first before middle check available
      obtain ⟨increasedTail,withinTail,steps,indices,links,appended,walked⟩ := ih middle within tail
      let head : Segment := ⟨first,before.axes,middle.axes,gates⟩
      refine ⟨Nat.le_trans increased increasedTail,withinTail,head::steps,?_,⟨rfl,links⟩,?_,?_⟩
      · simp [head,indices]
      · simpa only [head,List.flatMap_cons,more,List.append_assoc] using appended
      · intro step present
        rcases List.mem_cons.mp present with rfl | present
        · exact reached
        · exact walked _ present

private theorem applied_route (artifact : Artifact) (work : Nat) (control : Option Nat) (index : Nat)
    (before after : Cursor) (d : Definition) (found : artifact.definitions[index]? = some d)
    (header : aligned d before.axes.length = true) (available : before.visits ≤ work)
    (done : (do
      let axes ← require (route d before.axes)
      pure {before with axes : Cursor}) = .ok after) : Reached artifact work control index before after := by
  cases routed : route d before.axes with
  | none => simp [routed,bind,Except.bind,require] at done
  | some axes =>
    simp only [routed,bind,Except.bind,require,pure,Except.pure] at done
    cases Except.ok.inj done
    exact ⟨Nat.le_refl _,available,[],by simp,.route control index d _ _ found header routed⟩

private theorem runBody_traverses (artifact : Artifact) (work : Nat)
    (recurse : Nat → Option Nat → Cursor → Except Error Cursor)
    (sound : ∀ index control before after, recurse index control before = .ok after →
      before.visits ≤ work → Reached artifact work control index before after)
    (index : Nat) (control : Option Nat) (before after : Cursor) (d : Definition)
    (found : artifact.definitions[index]? = some d) (header : aligned d before.axes.length = true)
    (available : before.visits ≤ work)
    (done : runBody artifact work recurse index control before d = .ok after) :
    Reached artifact work control index before after := by
  cases body : d.body <;> simp only [runBody,body] at done <;> try contradiction
  case leaf program =>
    obtain ⟨axes,gates,visits⟩ := before
    cases control with
    | some anchor => cases axes <;> contradiction
    | none =>
      cases axes with
      | nil => contradiction
      | cons axis tail =>
        cases tail with
        | cons other tail => contradiction
        | nil =>
          exact emitted artifact work none index _ after _ available done (.leaf index axis d program found body header)
  case dyadicPhase target j k =>
    obtain ⟨axes,gates,visits⟩ := before
    cases control with
    | none => cases axes <;> contradiction
    | some anchor =>
      cases axes with
      | nil => contradiction
      | cons axis tail =>
        cases tail with
        | cons other tail => contradiction
        | nil =>
          dsimp only at done
          split at done
          next bit =>
            exact emitted artifact work (some anchor) index _ after _ available done
              (.phase index anchor axis target j k d found body header bit)
          next invalid => contradiction
  case control child positive =>
    cases positive <;> try contradiction
    obtain ⟨axes,gates,visits⟩ := before
    cases control <;> cases axes <;> try contradiction
    rename_i anchor tail
    let inside : Cursor := ⟨tail,gates,visits⟩
    change (recurse child (some anchor) inside >>= fun next =>
      if next.axes == tail then .ok {next with axes := anchor::tail} else .error .contract) = .ok after at done
    cases result : recurse child (some anchor) inside with
    | error e => simp [result,bind,Except.bind] at done
    | ok next =>
      simp only [result,bind,Except.bind] at done
      split at done
      next same =>
        cases Except.ok.inj done
        obtain ⟨increased,within,emitted,appended,reached⟩ := sound child (some anchor) inside next result available
        refine ⟨increased,within,emitted,appended,.control index child anchor d tail emitted found body header ?_⟩
        have same := beq_iff_eq.mp same
        simpa only [inside,same] using reached
      next changed => contradiction
  case repeatOp count child =>
    cases control with
    | none => contradiction
    | some anchor =>
      by_cases tooLarge : count > 4096
      · simp [tooLarge] at done
      simp only [tooLarge,ite_false] at done
      let start : Cursor := {before with gates := #[]}
      change (recurse child (some anchor) start >>= fun next =>
        let paid := next.visits + 24 + 16 * next.gates.size
        if paid > work then .error .limit else
        if next.axes = before.axes then
          if before.gates.size + next.gates.size > 36 then .error .limit else
            let scaled := next.gates.map (Gate.scaled count)
            if scaled.all Gate.boundedPhase then
              .ok {before with gates := before.gates ++ scaled, visits := paid}
            else .error .contract
        else .error .contract) = .ok after at done
      cases result : recurse child (some anchor) start with
      | error e => simp [result,bind,Except.bind] at done
      | ok next =>
        simp only [result,bind,Except.bind] at done
        split at done
        next tooMuch => contradiction
        next paid =>
          split at done
          next restored =>
            split at done
            next tooMany => contradiction
            next within =>
              split at done
              next legal =>
                cases Except.ok.inj done
                obtain ⟨increased,_,read,appended,walked⟩ := sound child (some anchor) start next result available
                have actualWord : next.gates.toList = read := by simpa [start] using appended
                refine ⟨?_,Nat.le_of_not_gt paid,read.map (Gate.scaled count),?_,
                  .repetition index child count anchor d before.axes read found body header ?_⟩
                · change before.visits ≤ next.visits + 24 + 16 * next.gates.size
                  change before.visits ≤ next.visits at increased
                  omega
                · simp [Array.toList_append,Array.toList_map,actualWord]
                · simpa only [start,restored] using walked
              next invalid => contradiction
          next changed => contradiction
  case sequence children =>
    obtain ⟨increased,within,steps,indices,links,appended,walked⟩ :=
      fold_traverses artifact work control recurse (fun i => sound i control) children.toList before after available done
    exact ⟨increased,within,_,appended,.sequence control index d children _ _ steps found body header indices links walked⟩
  case tensor left right =>
    cases leftLookup : artifact.definitions[left]? with
    | none => simp [leftLookup,require,bind,Except.bind] at done
    | some leftDef =>
      simp only [leftLookup,require,bind,Except.bind] at done
      split at done
      next exceeded => contradiction
      next within =>
        let count := Ports.wireCount leftDef.interface.inputs
        let start : Cursor := ⟨before.axes.take count,before.gates,before.visits+leftDef.interface.scan⟩
        change (recurse left control start >>= fun a =>
          recurse right control {a with axes := before.axes.drop count} >>= fun b =>
            .ok {b with axes := a.axes ++ b.axes}) = .ok after at done
        cases l : recurse left control start with
        | error e => simp [l,bind,Except.bind] at done
        | ok a =>
          simp only [l,bind,Except.bind] at done
          let next : Cursor := {a with axes := before.axes.drop count}
          cases r : recurse right control next with
          | error e => simp [next,r] at done
          | ok b =>
            simp only [← show next = {a with axes := before.axes.drop count} from rfl,
              r,Except.ok.injEq] at done
            subst after
            obtain ⟨incL,capL,gatesL,appendL,traceL⟩ := sound left control start a l (Nat.le_of_not_gt within)
            obtain ⟨incR,capR,gatesR,appendR,traceR⟩ := sound right control next b r capL
            refine ⟨?_,capR,gatesL++gatesR,?_,
              .tensor control index left right d leftDef before.axes a.axes b.axes gatesL gatesR found body header leftLookup traceL traceR⟩
            · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans incL incR)
            · simpa only [next,start,List.append_assoc,appendL] using appendR
  case structural operation => exact applied_route artifact work control index before after d found header available done
  case rewire map => exact applied_route artifact work control index before after d found header available done

private theorem walk_traverses (artifact : Artifact) (work fuel index : Nat) (control : Option Nat)
    (before after : Cursor) (accepted : walk artifact work fuel index control before = .ok after) :
    Reached artifact work control index before after := by
  induction fuel generalizing index control before after with
  | zero => contradiction
  | succ fuel ih =>
    change (do
      let d ← require artifact.definitions[index]?
      let cost := charge d before.axes.length
      if before.visits + cost > work then .error .limit else
        if aligned d before.axes.length then
          runBody artifact work (walk artifact work fuel) index control {before with visits := before.visits+cost} d
        else .error .contract) = .ok after at accepted
    cases found : artifact.definitions[index]? with
    | none => simp [found,require,bind,Except.bind] at accepted
    | some d =>
      simp only [found,require,bind,Except.bind] at accepted
      split at accepted
      next over => contradiction
      next within =>
        split at accepted
        next header =>
          let charged : Cursor := {before with visits := before.visits+charge d before.axes.length}
          obtain ⟨increased,cap,added,appended,trace⟩ :=
            runBody_traverses artifact work _ (fun i c s r h _ => ih i c s r h)
              index control charged after d found header (Nat.le_of_not_gt within) accepted
          exact ⟨Nat.le_trans (Nat.le_add_right _ _) increased,cap,added,appended,trace⟩
        next invalid => contradiction

/-- Success records a complete original-body traversal and the exact word
accepted by the comparison, with both charges under the original allowance. -/
theorem inspect_traverses (artifact : Artifact) (root width available : Nat) (pending : Pending)
    (accepted : inspect artifact root width available = .ok pending) :
    pending.visits ≤ available ∧
    Traverses artifact none root (List.range width) (List.range width).reverse pending.gates.toList ∧
    ∃ routed compared, pending.visits = routed + compared ∧
      FourierWord.check width (pending.gates.map Gate.event) (available-routed) = .ok compared := by
  unfold inspect at accepted
  split at accepted
  next outside => contradiction
  next inside =>
    let start : Cursor := ⟨List.range width,#[],0⟩
    change (walk artifact available Limits.maxDepth root none start >>= fun result =>
      if result.axes != (List.range width).reverse then .error .contract else
      FourierWord.check width (result.gates.map Gate.event) (available-result.visits) >>= fun used =>
        .ok ⟨result.gates,result.visits+used⟩) = .ok pending at accepted
    cases walked : walk artifact available Limits.maxDepth root none start with
    | error e => simp [walked,bind,Except.bind] at accepted
    | ok result =>
      simp only [walked,bind,Except.bind] at accepted
      split at accepted
      next different => contradiction
      next same =>
        have axes : result.axes = (List.range width).reverse := by simpa using same
        cases checked : FourierWord.check width (result.gates.map Gate.event) (available-result.visits) with
        | error e => simp [checked] at accepted
        | ok used =>
          simp only [checked] at accepted
          cases Except.ok.inj accepted
          obtain ⟨_,inBudget,gates,appended,trace⟩ :=
            walk_traverses artifact available Limits.maxDepth root none start result walked
          have wordBudget := (FourierWord.check_action (State := Unit) (fun _ _ => ())
            (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) width (result.gates.map Gate.event)
            (available-result.visits) used checked ()).2.1
          have emitted : result.gates.toList = gates := by simpa [start] using appended
          exact ⟨by dsimp; omega,by simpa [start,axes,emitted] using trace,_,_,rfl,checked⟩

theorem route_fields (d : Definition) (before after : List Nat) (applied : route d before = some after) :
    ∃ positions, Wiring.project d = some ⟨.route positions,[]⟩ ∧
      positions.length = before.length ∧ positions.Nodup ∧
      positions.mapM (fun i => before[i]?) = some after := by
  unfold route at applied
  cases found : Wiring.project d with
  | none => simp [found,bind,Option.bind] at applied
  | some node =>
    obtain ⟨operation,children⟩ := node
    cases operation with
    | sequence => simp [found,bind,Option.bind] at applied
    | tensor => simp [found,bind,Option.bind] at applied
    | route positions =>
      cases children with
      | cons first rest => simp [found,bind,Option.bind] at applied
      | nil =>
        simp only [found,bind,Option.bind] at applied
        change (if positions.length != before.length || !positions.Nodup then none else
          positions.mapM (fun i => before[i]?)) = some after at applied
        split at applied
        next invalid => contradiction
        next valid =>
          simp at valid
          exact ⟨positions,rfl,valid.1,valid.2,applied⟩

private theorem control_gates {artifact : Artifact} {mode : Option Nat} {root : Nat}
    {before after : List Nat} {gates : List Gate}
    (walked : Traverses artifact mode root before after gates) :
    ∀ anchor, mode = some anchor → ∀ gate ∈ gates,
      ∃ axis j k, gate = .phase anchor axis j k := by
  induction walked with
  | leaf => simp
  | phase => simp
  | control => simp
  | repetition i child count anchor d axes gates found body header inner ih =>
    intro selected picked gate appears
    obtain ⟨before,inWord,rfl⟩ := List.mem_map.mp appears
    obtain ⟨axis,j,k,rfl⟩ := ih selected picked before inWord
    exact ⟨axis,count*j,k,rfl⟩
  | sequence control i d children input output steps found body header indices links childrenWalk ih =>
    intro anchor chosen gate occurs
    obtain ⟨step,member,shown⟩ := List.mem_flatMap.mp occurs
    exact ih step member anchor chosen gate shown
  | tensor control i left right d leftDef input outputsLeft outputsRight leftGates rightGates
      found body header leftFound first second ihFirst ihSecond =>
    intro anchor chosen gate occurs
    rcases List.mem_append.mp occurs with first | second
    · exact ihFirst anchor chosen gate first
    · exact ihSecond anchor chosen gate second
  | route => simp

/-- Inside an actual positive control every selected event is a phase under
that exact original control coordinate. -/
theorem Traverses.controlled_phases {artifact : Artifact} {root anchor : Nat}
    {before after : List Nat} {gates : List Gate}
    (walked : Traverses artifact (some anchor) root before after gates) :
    ∀ gate ∈ gates, ∃ axis j k, gate = .phase anchor axis j k :=
  control_gates walked anchor rfl

/-- Each observed occurrence retains the typed endpoint properties of its
original definition, including zero-width structural boundaries. -/
theorem Traverses.header {artifact : Artifact} {mode : Option Nat} {root : Nat}
    {input output : List Nat} {gates : List Gate}
    (walked : Traverses artifact mode root input output gates) :
    ∃ d, artifact.definitions[root]? = some d ∧ d.effect = Effect.unitary ∧
      NodeTyping.quantumOnly d.interface = true ∧ Ports.wireCount d.interface.inputs = input.length ∧
      Ports.wireCount d.interface.outputs = input.length := by
  have seen : ∃ d, artifact.definitions[root]? = some d ∧ aligned d input.length = true := by
    cases walked with
    | leaf _ _ d _ found _ header => exact ⟨d,found,header⟩
    | phase _ _ _ _ _ _ d found _ header => exact ⟨d,found,header⟩
    | control _ _ _ d _ _ found _ header => exact ⟨d,found,header⟩
    | repetition _ _ _ _ d _ _ found _ header _ => exact ⟨d,found,header⟩
    | sequence _ _ d _ _ _ _ found _ header => exact ⟨d,found,header⟩
    | tensor _ _ _ _ d _ _ _ _ _ _ found _ header => exact ⟨d,found,header⟩
    | route _ _ d _ _ found header => exact ⟨d,found,header⟩
  obtain ⟨d,found,header⟩ := seen
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at header
  exact ⟨d,found,header⟩

end QleisliKernel.Hierarchical.FourierRoute
