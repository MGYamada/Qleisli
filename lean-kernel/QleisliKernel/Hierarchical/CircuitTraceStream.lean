import QleisliKernel.Hierarchical.CircuitTrace

/-! Check a short ordered trace directly against the actual circuit bodies.
The cursor holds only the current frame and event position. A shared definition
is checked at every occurrence in its current frame. Use after whole-artifact
typing. Opaque atom equations still require their independent checks.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.Hierarchical.CircuitTraceStream
open Artifact CircuitTrace

structure Frame where
  axes : List Nat
  next : Nat
  deriving Repr

structure Cursor where
  frame : Frame
  visits : Nat
  deriving Repr

private def require {α : Type} (value : Option α) : Except Error α :=
  match value with | some item => .ok item | none => .error .contract

private def guard (predicate : Bool) (error : Error) : Except Error Unit :=
  if predicate then .ok () else .error error

private def aligned (d : Definition) (width : Nat) : Bool :=
  decide (d.effect = Effect.unitary) && NodeTyping.quantumOnly d.interface &&
    Ports.wireCount d.interface.inputs == width && Ports.wireCount d.interface.outputs == width

private def projectChecked (atoms : Array Atom) (remaining : Nat) (index : Nat) (d : Definition) :
    Except Error (Node × Nat) := do
  let cost ← match atoms.find? (fun atom => atom.index == index) with
    | some atom => do
      let scan := rawScan atoms d
      guard (scan ≤ remaining) .limit
      let cost := scan + 32 * (d.interface.charge+atom.interface.charge)
      guard (cost ≤ remaining) .limit
      pure cost
    | none => pure 0
  let node ← require (project atoms index d)
  return (node,cost)

private def followRoute (positions axes : List Nat) : Option (List Nat) :=
  if positions.length != axes.length || !positions.Nodup then none else
    positions.mapM (fun i => axes[i]?)

private def runNode (artifact : Artifact) (expected : Array Event) (work : Nat)
    (recurse : Nat → Cursor → Except Error Cursor) (node : Node) (state : Cursor) :
    Except Error Cursor := do
  match node.operation,node.children with
  | .atom atom,[] =>
    if expected[state.frame.next]? = some ⟨atom,state.frame.axes⟩ then
      return {state with frame := {state.frame with next := state.frame.next+1}}
    else throw .contract
  | .route positions,[] =>
    let axes ← require (followRoute positions state.frame.axes)
    return {state with frame := {state.frame with axes}}
  | .sequence,children => children.foldlM (fun current child => recurse child current) state
  | .tensor,[left,right] =>
    let leftDef ← require artifact.definitions[left]?
    let header := leftDef.interface.scan
    if state.visits+header > work then throw .limit else
      let count := Ports.wireCount leftDef.interface.inputs
      let a ← recurse left ⟨{state.frame with axes := state.frame.axes.take count},state.visits+header⟩
      let b ← recurse right {a with frame := {a.frame with axes := state.frame.axes.drop count}}
      return {b with frame := {b.frame with axes := a.frame.axes ++ b.frame.axes}}
  | _,_ => throw .contract

private abbrev Ranks := Array (Option Nat)

private def precedes (ranks : Option Ranks) (index : Nat) (children : List Nat) : Bool :=
  match ranks with
  | none => true
  | some ranks =>
    match (ranks[index]?).bind id with
    | none => false
    | some parent => children.all (fun child =>
      ((ranks[child]?).bind id).any (· < parent))

private def buildRanks (definitions : Nat) (order : Array Nat) : Except Error Ranks := do
  let (ranks,_) ← order.toList.foldlM (fun (ranks,next) index =>
    match ranks[index]? with
    | some none => .ok (ranks.setIfInBounds index (some next),next+1)
    | _ => .error .invalidIr) ((Array.replicate definitions none : Ranks),0)
  return ranks

private def orderWork (artifact : Artifact) (order : Array Nat) : Nat :=
  32 + artifact.definitions.size + 8*order.size

private def charge (atoms : Array Atom) (ranks : Option Ranks) (d : Definition) (width : Nat) : Nat :=
  Wiring.scan d + 2*atoms.size + 8*(1+width)^2 +
    (if ranks.isSome then 2*Wiring.bodySize d else 0)

private def walk (artifact : Artifact) (atoms : Array Atom) (expected : Array Event)
    (ranks : Option Ranks) (work fuel : Nat) : Nat → Cursor → Except Error Cursor :=
  Nat.rec (fun _ _ => .error .limit) (fun _ recurse index state => do
    let d ← require artifact.definitions[index]?
    let width := state.frame.axes.length
    let cost := charge atoms ranks d width
    if state.visits+cost > work then throw .limit else
      if !aligned d width then throw .contract else
        let (node,extra) ← projectChecked atoms (work-state.visits-cost) index d
        if precedes ranks index node.children then
          runNode artifact expected work recurse node {state with visits := state.visits+cost+extra}
        else throw .contract) fuel

private def setup (atoms : Array Atom) (expected : Trace) (remaining : Nat) : Except Error Nat := do
  guard (remaining ≤ Limits.maxVisits && expected.width ≤ 16 && atoms.size ≤ 17 &&
    expected.events.size ≤ 17) .limit
  let raw := 32 + atoms.size^2 + 32 * atoms.foldl (fun cost atom => cost+atom.interface.scan) 0
  let geometry := 8 * (1+expected.events.size) * (1+expected.width)^2
  guard (raw+geometry ≤ remaining) .limit
  let startup := raw+geometry + 32 * atoms.foldl (fun cost atom => cost+atom.interface.charge) 0
  guard (startup ≤ remaining) .limit
  let bounded := expected.events.all (fun event =>
    (event.positions.take (expected.width+1)).length ≤ expected.width)
  guard ((expected.route.take (expected.width+1)).length ≤ expected.width && bounded) .contract
  guard (valid expected.width expected && (atoms.map Atom.index).toList.Nodup) .contract
  return startup

private def inspectWithRanks (artifact : Artifact) (atoms : Array Atom) (root : Nat) (expected : Trace)
    (ranks : Option Ranks) (remaining : Nat) : Except Error Nat := do
  let startup ← setup atoms expected remaining
  let done ← walk artifact atoms expected.events ranks remaining Limits.maxDepth root
    ⟨⟨List.range expected.width,0⟩,startup⟩
  if done.frame.axes = expected.route ∧ done.frame.next = expected.events.size then
    pure done.visits else throw .contract

/-- Check every ordered event and the final frame against the independent
trace. The two caps of 17 cover the short schedule of up to eight Hadamards,
eight controlled powers, and the final inverse. Per-node work is charged
before routes, child lists, endpoint headers, or atom equality are read. -/
def inspect (artifact : Artifact) (atoms : Array Atom) (root : Nat) (expected : Trace)
    (remaining : Nat) : Except Error Nat :=
  inspectWithRanks artifact atoms root expected none remaining

/-- Also verify that the legacy scheduling hint covers the visited definitions
and places each evaluated child before its parent. The hint cannot supply
wire coordinates, atom interfaces, the event sequence or the output route. -/
def inspectOrdered (artifact : Artifact) (atoms : Array Atom) (root : Nat) (expected : Trace)
    (order : Array Nat) (remaining : Nat) : Except Error Nat :=
  let cost := orderWork artifact order
  if remaining > Limits.maxVisits || cost > remaining then .error .limit else
    match buildRanks artifact.definitions.size order with
    | .error error => .error error
    | .ok ranks =>
      match inspectWithRanks artifact atoms root expected (some ranks) (remaining-cost) with
      | .error error => .error error
      | .ok used => .ok (cost+used)

structure Segment where
  root : Nat
  input : Frame
  output : Frame

def linked (input output : Frame) (segments : List Segment) : Prop :=
  (segments.foldr (fun step next before => before = step.input ∧ next step.output)
    (· = output)) input

/-- Exact read of the original node and the independently supplied atom header.
The same node projection is used by the cached trace inspector. -/
def Reads (artifact : Artifact) (atoms : Array Atom) (root width : Nat)
    (operation : Operation) (children : List Nat) : Prop :=
  ∃ d, artifact.definitions[root]? = some d ∧ aligned d width = true ∧
    project atoms root d = some ⟨operation,children⟩

/-- Proof-only traversal in one common input frame. No intermediate trace or
schedule hint is supplied to this relation by the producer. -/
inductive Walks (artifact : Artifact) (atoms : Array Atom) (events : Array Event) :
    Nat → Frame → Frame → Prop where
  | atom (root atom : Nat) (input : Frame)
      (read : Reads artifact atoms root input.axes.length (.atom atom) [])
      (event : events[input.next]? = some ⟨atom,input.axes⟩) :
      Walks artifact atoms events root input {input with next := input.next+1}
  | route (root : Nat) (input : Frame) (positions output : List Nat)
      (read : Reads artifact atoms root input.axes.length (.route positions) [])
      (routed : followRoute positions input.axes = some output) :
      Walks artifact atoms events root input {input with axes := output}
  | sequence (root : Nat) (input output : Frame) (children : List Nat) (steps : List Segment)
      (read : Reads artifact atoms root input.axes.length .sequence children)
      (ordered : steps.map Segment.root = children) (links : linked input output steps)
      (traversed : ∀ step ∈ steps, Walks artifact atoms events step.root step.input step.output) :
      Walks artifact atoms events root input output
  | tensor (root left right : Nat) (input first second : Frame) (leftDef : Definition)
      (read : Reads artifact atoms root input.axes.length .tensor [left,right])
      (leftFound : artifact.definitions[left]? = some leftDef)
      (firstWalk : Walks artifact atoms events left
        {input with axes := input.axes.take (Ports.wireCount leftDef.interface.inputs)} first)
      (secondWalk : Walks artifact atoms events right
        {first with axes := input.axes.drop (Ports.wireCount leftDef.interface.inputs)} second) :
      Walks artifact atoms events root input {second with axes := first.axes ++ second.axes}

private theorem checkedNode (atoms : Array Atom) (remaining root : Nat) (d : Definition)
    (node : Node) (used : Nat) (checked : projectChecked atoms remaining root d = .ok (node,used)) :
    project atoms root d = some node ∧ used ≤ remaining := by
  unfold projectChecked at checked
  cases found : atoms.find? (fun atom => atom.index == root) with
  | none =>
    cases projected : project atoms root d with
    | none => simp [found,projected,require,bind,Except.bind,pure,Except.pure] at checked
    | some actual =>
      simp only [found,projected,require,bind,Except.bind,pure,Except.pure] at checked
      cases Except.ok.inj checked
      exact ⟨rfl,Nat.zero_le _⟩
  | some atom =>
    simp only [found,guard,decide_eq_true_eq] at checked
    split at checked
    next scanned =>
      split at checked
      next budget =>
        cases projected : project atoms root d with
        | none => simp [projected,require,bind,Except.bind,pure,Except.pure] at checked
        | some actual =>
          simp only [projected,require,bind,Except.bind,pure,Except.pure] at checked
          cases Except.ok.inj checked
          exact ⟨rfl,budget⟩
      next exceeded => contradiction
    next exceeded => contradiction

theorem reads_header {artifact : Artifact} {atoms : Array Atom} {index width : Nat}
    {operation : Operation} {children : List Nat} (read : Reads artifact atoms index width operation children) :
    ∃ d, artifact.definitions[index]? = some d ∧ project atoms index d = some ⟨operation,children⟩ ∧
      d.effect = Effect.unitary ∧ NodeTyping.quantumOnly d.interface = true ∧
      Ports.wireCount d.interface.inputs = width ∧ Ports.wireCount d.interface.outputs = width := by
  obtain ⟨d,looked,header,projected⟩ := read
  simp only [aligned,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at header
  exact ⟨d,looked,projected,header⟩

private def Reached (artifact : Artifact) (atoms : Array Atom) (events : Array Event) (work root : Nat)
    (before after : Cursor) : Prop :=
  before.visits ≤ after.visits ∧ after.visits ≤ work ∧
    Walks artifact atoms events root before.frame after.frame

private theorem fold_walks (artifact : Artifact) (atoms : Array Atom) (events : Array Event) (work : Nat)
    (recurse : Nat → Cursor → Except Error Cursor)
    (sound : ∀ index before after, recurse index before = .ok after → Reached artifact atoms events work index before after)
    (children : List Nat) (before after : Cursor) (available : before.visits ≤ work)
    (done : children.foldlM (fun current child => recurse child current) before = .ok after) :
    before.visits ≤ after.visits ∧ after.visits ≤ work ∧
      ∃ steps : List Segment, steps.map Segment.root = children ∧ linked before.frame after.frame steps ∧
        ∀ step ∈ steps, Walks artifact atoms events step.root step.input step.output := by
  induction children generalizing before with
  | nil =>
    cases Except.ok.inj done
    exact ⟨Nat.le_refl _,available,[],rfl,rfl,by simp⟩
  | cons first rest ih =>
    cases check : recurse first before with
    | error error => simp [List.foldlM,check,bind,Except.bind] at done
    | ok middle =>
      have tail : rest.foldlM (fun current child => recurse child current) middle = .ok after := by
        simpa [List.foldlM,check,bind,Except.bind] using done
      obtain ⟨increased,within,reached⟩ := sound first before middle check
      obtain ⟨increasedTail,withinTail,steps,indices,links,walked⟩ := ih middle within tail
      let head : Segment := ⟨first,before.frame,middle.frame⟩
      refine ⟨Nat.le_trans increased increasedTail,withinTail,head::steps,?_,⟨rfl,links⟩,?_⟩
      · simp [head,indices]
      · intro step present
        rcases List.mem_cons.mp present with rfl | present
        · exact reached
        · exact walked _ present

private theorem runNode_walks (artifact : Artifact) (atoms : Array Atom) (events : Array Event) (work : Nat)
    (recurse : Nat → Cursor → Except Error Cursor)
    (sound : ∀ index before after, recurse index before = .ok after → Reached artifact atoms events work index before after)
    (index : Nat) (before after : Cursor) (node : Node)
    (read : Reads artifact atoms index before.frame.axes.length node.operation node.children)
    (available : before.visits ≤ work) (done : runNode artifact events work recurse node before = .ok after) :
    Reached artifact atoms events work index before after := by
  obtain ⟨operation,children⟩ := node
  cases operation with
  | atom atom =>
    cases children <;> try contradiction
    change (if events[before.frame.next]? = some ⟨atom,before.frame.axes⟩ then
      (Except.ok {before with frame := {before.frame with next := before.frame.next+1}} : Except Error Cursor)
      else Except.error Error.contract) = Except.ok after at done
    split at done
    next event =>
      cases Except.ok.inj done
      exact ⟨Nat.le_refl _,available,.atom index atom before.frame read event⟩
    next refused => contradiction
  | route positions =>
    cases children <;> try contradiction
    change (require (followRoute positions before.frame.axes) >>= fun axes =>
      .ok {before with frame := {before.frame with axes}}) = .ok after at done
    cases routed : followRoute positions before.frame.axes with
    | none => simp [routed,bind,Except.bind,require] at done
    | some axes =>
      simp only [routed,bind,Except.bind,require] at done
      cases Except.ok.inj done
      exact ⟨Nat.le_refl _,available,.route index before.frame positions axes read routed⟩
  | sequence =>
    obtain ⟨increased,within,steps,indices,links,walked⟩ :=
      fold_walks artifact atoms events work recurse sound children before after available done
    exact ⟨increased,within,.sequence index _ _ children steps read indices links walked⟩
  | tensor =>
    rcases children with _ | ⟨left,rest⟩
    · contradiction
    rcases rest with _ | ⟨right,rest⟩
    · contradiction
    cases rest <;> try contradiction
    simp only [runNode] at done
    cases leftLookup : artifact.definitions[left]? with
    | none => simp [leftLookup,require,bind,Except.bind] at done
    | some leftDef =>
      simp only [leftLookup,require,bind,Except.bind] at done
      split at done
      next exceeded => contradiction
      next within =>
        let count := Ports.wireCount leftDef.interface.inputs
        let start : Cursor := ⟨{before.frame with axes := before.frame.axes.take count},
          before.visits+leftDef.interface.scan⟩
        change (recurse left start >>= fun a =>
          recurse right {a with frame := {a.frame with axes := before.frame.axes.drop count}} >>= fun b =>
            .ok {b with frame := {b.frame with axes := a.frame.axes ++ b.frame.axes}}) = .ok after at done
        cases l : recurse left start with
        | error e => simp [l,bind,Except.bind] at done
        | ok a =>
          simp only [l,bind,Except.bind] at done
          let next : Cursor := {a with frame := {a.frame with axes := before.frame.axes.drop count}}
          cases r : recurse right next with
          | error e => simp [next,r] at done
          | ok b =>
            simp only [← show next = {a with frame := {a.frame with axes := before.frame.axes.drop count}}
              from rfl,r,Except.ok.injEq] at done
            subst after
            obtain ⟨incL,_,traceL⟩ := sound left start a l
            obtain ⟨incR,capR,traceR⟩ := sound right next b r
            exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans incL incR),capR,
              .tensor index left right before.frame a.frame b.frame leftDef read leftLookup traceL traceR⟩

private theorem walk_reads (artifact : Artifact) (atoms : Array Atom) (events : Array Event)
    (ranks : Option Ranks) (work fuel root : Nat) (before after : Cursor)
    (accepted : walk artifact atoms events ranks work fuel root before = .ok after) :
    Reached artifact atoms events work root before after := by
  induction fuel generalizing root before after with
  | zero => contradiction
  | succ fuel ih =>
    change (do
      let d ← require artifact.definitions[root]?
      let width := before.frame.axes.length
      let cost := charge atoms ranks d width
      if before.visits+cost > work then Except.error Error.limit else
        if !aligned d width then Except.error Error.contract else
          let (node,extra) ← projectChecked atoms (work-before.visits-cost) root d
          if precedes ranks root node.children then
            runNode artifact events work (walk artifact atoms events ranks work fuel) node
              {before with visits := before.visits+cost+extra}
          else Except.error Error.contract) = .ok after at accepted
    cases found : artifact.definitions[root]? with
    | none => simp [found,require,bind,Except.bind] at accepted
    | some d =>
      simp only [found,require,bind,Except.bind] at accepted
      split at accepted
      next over => contradiction
      next within =>
        split at accepted
        next invalid => contradiction
        next header =>
          have aligned : aligned d before.frame.axes.length = true := by simpa using header
          cases projected : projectChecked atoms (work-before.visits-charge atoms ranks d before.frame.axes.length) root d with
          | error e => simp [projected] at accepted
          | ok checked =>
            obtain ⟨node,used⟩ := checked
            simp only [projected] at accepted
            split at accepted
            next ordered =>
              obtain ⟨projection,budget⟩ := checkedNode atoms _ root d node used projected
              have cap : before.visits + charge atoms ranks d before.frame.axes.length + used ≤ work := by omega
              let charged : Cursor := {before with visits := before.visits+charge atoms ranks d before.frame.axes.length+used}
              obtain ⟨increased,cap',traversal⟩ :=
                runNode_walks artifact atoms events work _ ih root charged after node
                  ⟨d,found,aligned,projection⟩ cap accepted
              exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) increased),cap',traversal⟩
            next missing => contradiction

/-- A successful trace check binds all events, in order, and the full output
frame to the original typed definitions under the shared allowance. -/
private theorem inspectWithRanks_walks (artifact : Artifact) (atoms : Array Atom) (root : Nat) (expected : Trace)
    (ranks : Option Ranks) (available used : Nat)
    (accepted : inspectWithRanks artifact atoms root expected ranks available = .ok used) :
    used ≤ available ∧
    Walks artifact atoms expected.events root ⟨List.range expected.width,0⟩
      ⟨expected.route,expected.events.size⟩ := by
  unfold inspectWithRanks at accepted
  cases ready : setup atoms expected available with
  | error e => simp [ready,bind,Except.bind] at accepted
  | ok startup =>
    simp only [ready,bind,Except.bind] at accepted
    cases visited : walk artifact atoms expected.events ranks available Limits.maxDepth root
        ⟨⟨List.range expected.width,0⟩,startup⟩ with
    | error e => simp [visited] at accepted
    | ok done =>
      simp only [visited,pure,Except.pure] at accepted
      split at accepted
      next equal =>
        cases Except.ok.inj accepted
        obtain ⟨_,budget,walked⟩ := walk_reads artifact atoms expected.events ranks available Limits.maxDepth root _ done visited
        refine ⟨budget,?_⟩
        have frame : done.frame = ⟨expected.route,expected.events.size⟩ := by
          calc done.frame = ⟨done.frame.axes,done.frame.next⟩ := by cases done.frame; rfl
               _ = _ := by rw [equal.1,equal.2]
        simpa only [frame] using walked
      next mismatch => contradiction

theorem inspect_walks (artifact : Artifact) (atoms : Array Atom) (root : Nat) (expected : Trace)
    (available used : Nat) (accepted : inspect artifact atoms root expected available = .ok used) :
    used ≤ available ∧
    Walks artifact atoms expected.events root ⟨List.range expected.width,0⟩
      ⟨expected.route,expected.events.size⟩ :=
  inspectWithRanks_walks artifact atoms root expected none available used accepted

theorem inspectOrdered_walks (artifact : Artifact) (atoms : Array Atom) (root : Nat) (expected : Trace)
    (order : Array Nat) (available used : Nat)
    (accepted : inspectOrdered artifact atoms root expected order available = .ok used) :
    used ≤ available ∧
    Walks artifact atoms expected.events root ⟨List.range expected.width,0⟩
      ⟨expected.route,expected.events.size⟩ := by
  unfold inspectOrdered at accepted
  dsimp only at accepted
  split at accepted
  next outside => contradiction
  next inside =>
    split at accepted
    next invalid => contradiction
    next ranks ordered =>
      split at accepted
      next failed => contradiction
      next traced checked =>
        cases Except.ok.inj accepted
        obtain ⟨budget,walked⟩ := inspectWithRanks_walks artifact atoms root expected (some ranks) _ traced checked
        simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at inside
        exact ⟨by omega,walked⟩

theorem route_fields (positions before after : List Nat) (applied : followRoute positions before = some after) :
    positions.length = before.length ∧ positions.Nodup ∧
      positions.mapM (fun i => before[i]?) = some after := by
  unfold followRoute at applied
  split at applied
  next invalid => contradiction
  next valid =>
    simp at valid
    exact ⟨valid.1,valid.2,applied⟩

end QleisliKernel.Hierarchical.CircuitTraceStream
