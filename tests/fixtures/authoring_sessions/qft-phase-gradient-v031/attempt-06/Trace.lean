import QleisliKernel.Hierarchical.CircuitTrace
import QleisliKernel.Hierarchical.Conditional
import Protocol.HierarchicalFinite

/-! Diagnostic program for actual ordinary QFT and QPE artifacts.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

open QleisliKernel.Hierarchical Artifact
open QleisliKernel
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

structure Plan where
  root : Nat
  atoms : Array CircuitTrace.Atom
  order : Array Nat

inductive PhaseEvent where
  | h (leaf axis : Nat)
  | phase (control target j k : Nat)
  deriving Repr

private def require {α : Type} (value : Option α) : Except Error α :=
  match value with
  | some value => .ok value
  | none => .error .contract

private def getTrace (artifact : Artifact) (plan : Plan) (work : Nat) :
    Except Error (CircuitTrace.Trace × Nat) := do
  let checked ← CircuitTrace.inspect artifact plan.atoms plan.order work
  let trace ← require ((checked.cache[plan.root]?).bind id)
  return (trace,checked.visits)

private def condition (predicate : Bool) : Except Error Unit :=
  if predicate then .ok () else .error .contract

private def phaseOf (artifact : Artifact) (event : CircuitTrace.Event)
    (axes : List Nat) (control : Nat) : Except Error PhaseEvent := do
  let [position] := event.positions | throw .contract
  let target ← require axes[position]?
  let definition ← require artifact.definitions[event.atom]?
  let .dyadicPhase owner j k := definition.body | throw .contract
  let #[port] := definition.interface.inputs.quantum | throw .contract
  condition (port.owner == owner && port.basis == #[.bit] &&
    definition.interface.inputs == definition.interface.outputs && angleValid j k)
  return .phase control target j k

private def decompose (artifact : Artifact) (subplans : List Plan)
    (event : CircuitTrace.Event) (work : Nat) : Except Error (Array PhaseEvent × Nat) := do
  let d ← require artifact.definitions[event.atom]?
  match d.body with
  | .leaf _ =>
    let [axis] := event.positions | throw .contract
    return (#[.h event.atom axis],0)
  | .control child true =>
    let control::axes := event.positions | throw .contract
    let plan ← require (subplans.find? (fun plan => plan.root == child))
    let (gradient,used) ← getTrace artifact plan work
    condition (gradient.route == List.range axes.length && gradient.width == axes.length)
    return (← gradient.events.mapM (fun phase => phaseOf artifact phase axes control),used)
  | _ => throw .contract

private def checkWord (width : Nat) (gates : Array PhaseEvent) : Except Error (List Nat) := do
  condition (width > 0 && width ≤ 8 && gates.size == width * (width + 1) / 2)
  let (hadamards,pairs,leaves) ← gates.foldlM (fun (hadamards,pairs,leaves) gate =>
    match gate with
    | .h leaf axis => do
      condition (axis < width && !hadamards.contains axis)
      return (axis::hadamards,pairs,leaf::leaves)
    | .phase a b j k => do
      let low := min a b
      let high := max a b
      condition (high < width && low < high && hadamards.contains high &&
        !hadamards.contains low && !pairs.contains (low,high) &&
        (RInfScalar.phaseOrder ⟨j,k⟩ ⟨1,high-low+1⟩ == .eq))
      return (hadamards,(low,high)::pairs,leaves)) (([] : List Nat),([] : List (Nat × Nat)),([] : List Nat))
  condition (hadamards.length == width && pairs.length == width * (width-1) / 2)
  return leaves

private def inspect (artifact : Artifact) (root : Plan) (controls : List Plan)
    (work : Nat) : Except Error (Nat × List Nat) := do
  let (trace,used) ← getTrace artifact root work
  condition (trace.route == (List.range trace.width).reverse)
  let (gates,total) ← trace.events.foldlM (fun (gates,total) event => do
    let (next,visits) ← decompose artifact controls event (work-total)
    return (gates ++ next,total+visits)) (#[],used)
  return (total,← checkWord trace.width gates)

def report (name : String) (artifact : Artifact) (root : Plan) (controls : List Plan) : IO Unit := do
  let native ← match Conditional.checkAll artifact (Array.range (totalNodes artifact)) with
    | .error e => throw (IO.userError (s!"{name}: artifact checking: {repr e}"))
    | .ok checked => pure checked.state.visits
  match inspect artifact root controls 2000000 with
  | .error e => IO.println s!"{name}|{native}|{repr e}"
  | .ok (used,leaves) =>
    match (Protocol.HierarchicalFinite.checkHadamards artifact leaves).run 10000000 with
    | (.error e,_) => IO.println s!"{name}|{native}|{used}|{repr e}"
    | (.ok (),left) => IO.println s!"{name}|{native}|{used}|{native+used}|{10000000-left}|{leaves.length}"

structure WalkState where
  axes : List Nat
  gates : Array PhaseEvent
  visits : Nat

private def fastRequire (predicate : Bool) : Except Error Unit :=
  if predicate then .ok () else .error .limit

private def addEvent (state : WalkState) (event : PhaseEvent) : Except Error WalkState := do
  fastRequire (state.gates.size < 36)
  return {state with gates := state.gates.push event}

/- The pilot consumes an already checked typed graph. A node is charged before
it traverses headers, expands child slots, or materializes a coordinate list. -/
private def walk (artifact : Artifact) (work : Nat) :
    Nat → Nat → Option Nat → WalkState → Except Error WalkState :=
  Nat.rec (fun _ _ _ => .error .limit) (fun _ recurse index control state => do
    let d ← require artifact.definitions[index]?
    let width := state.axes.length
    let charge := Wiring.scan d + 8 * (1 + width)^2
    fastRequire (state.visits + charge ≤ work)
    condition (d.effect == .unitary && NodeTyping.quantumOnly d.interface &&
      Ports.wireCount d.interface.inputs == width && Ports.wireCount d.interface.outputs == width)
    let next := {state with visits := state.visits+charge}
    match d.body with
    | .leaf _ =>
      let [axis] := next.axes | throw .contract
      condition control.isNone
      addEvent next (.h index axis)
    | .dyadicPhase target j k =>
      let [axis] := next.axes | throw .contract
      let #[port] := d.interface.inputs.quantum | throw .contract
      let some anchor := control | throw .contract
      condition (NodeTyping.phase d target && angleValid j k && port.basis == #[.bit])
      addEvent next (.phase anchor axis j k)
    | .control child true =>
      let first::children := next.axes | throw .contract
      condition control.isNone
      let result ← recurse child (some first) {next with axes := children}
      condition (result.axes == children)
      return {result with axes := next.axes}
    | .sequence children =>
      children.foldlM (fun current child => recurse child control current) next
    | .tensor left right =>
      let leftDefinition ← require artifact.definitions[left]?
      -- This second header read is charged before its port scan.
      let header := leftDefinition.interface.scan
      fastRequire (next.visits + header ≤ work)
      let count := Ports.wireCount leftDefinition.interface.inputs
      let a ← recurse left control {next with axes := next.axes.take count, visits := next.visits+header}
      let b ← recurse right control {a with axes := next.axes.drop count}
      return {b with axes := a.axes ++ b.axes}
    | .structural _ | .rewire _ =>
      let some ⟨.route route,_⟩ := Wiring.project d | throw .contract
      let axes ← route.mapM (fun index => require next.axes[index]?)
      return {next with axes := axes}
    | _ => throw .contract)

private def fast (artifact : Artifact) (root width available : Nat) :
    Except Error (Nat × List Nat) := do
  condition (width > 0 && width ≤ 8)
  let state ← walk artifact available Limits.maxDepth root none ⟨List.range width,#[],0⟩
  condition (state.axes == (List.range width).reverse)
  let visits := state.visits + 8 * (1+state.gates.size)^2
  fastRequire (visits ≤ available)
  return (visits,← checkWord width state.gates)

def reportFast (name : String) (artifact : Artifact) (root width : Nat) : IO Unit := do
  let native ← match Conditional.checkAll artifact (Array.range (totalNodes artifact)) with
    | .error e => IO.println s!"{name}|precheck|{repr e}"; return ()
    | .ok checked => pure (checked.state.visits,checked.state.requests)
  let (typed,requests) := native
  match fast artifact root width (2000000-typed) with
  | .error e => IO.println s!"{name}|{typed}|{repr e}"
  | .ok (used,leaves) =>
    let afterLeaves ← match (Protocol.HierarchicalFinite.checkLeaves requests).run 20000000 with
      | (.error e,_) => IO.println s!"{name}|{typed}|{used}|finite-leaf|{repr e}"; return ()
      | (.ok (),left) => pure left
    match (Protocol.HierarchicalFinite.checkHadamards artifact leaves).run afterLeaves with
    | (.error e,_) => IO.println s!"{name}|{typed}|{used}|phase-fixed-h|{repr e}"
    | (.ok (),left) => IO.println s!"{name}|{typed}|{used}|{typed+used}|{20000000-left}|{leaves.length}"
