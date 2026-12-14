import QleisliKernel.Semantics.Observation

/-! Buffer the independent observation trace in reverse order. The successor
equation retains every constructor, branch and phi permutation.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Raw.ObservationAgreement
open QleisliKernel QleisliKernel.Semantics.Finite

abbrev Interface := Semantics.RawTrace.Interface
abbrev Event := Semantics.Observation.Event
abbrev Op := Semantics.Observation.Op
abbrev Result := Interface × List Event
abbrev Reader := Interface → List Op → Option Result

def readStep (recurse : Reader) (state : Interface) (op : Op) : Option Result :=
  match op with
  | .pure operation => do
    let (next,added) ← Semantics.RawTrace.step state operation
    pure (next,added.map Semantics.Observation.Event.pure)
  | .measure input output => do
    let (port,next) ← Semantics.RawTrace.take state input
    pure ({next with frame := Semantics.Observation.remaining state port.wires},
      [.erase state.frame.length (Semantics.RawTrace.axes state port.wires) (some output)])
  | .discard input => do
    let (port,next) ← Semantics.RawTrace.take state input
    pure ({next with frame := Semantics.Observation.remaining state port.wires},
      [.erase state.frame.length (Semantics.RawTrace.axes state port.wires) none])
  | .reset input output wire => do
    let (port,next) ← Semantics.RawTrace.take state input
    let frame := Semantics.Observation.remaining state port.wires
    pure ({Semantics.RawTrace.insert next output [wire] with frame := frame ++ [wire]},
      [.erase state.frame.length (Semantics.RawTrace.axes state port.wires) none,.pure (.init0 frame.length)])
  | .constant value output => pure (state,[.classical (.constant value) output])
  | .not input output => pure (state,[.classical (.not input) output])
  | .xor left right output => pure (state,[.classical (.xor left right) output])
  | .and left right output => pure (state,[.classical (.and left right) output])
  | .branch condition thenOps elseOps quantum classical => do
    let (left,leftEvents) ← recurse state thenOps
    let (right,rightEvents) ← recurse state elseOps
    let finish := fun (arm : Interface) (choice : Bool) =>
      Semantics.Observation.Event.pure (.reorder arm.frame.length
        (Semantics.RawTrace.axes arm (Semantics.Observation.phiWires arm quantum choice)))
    pure (Semantics.Observation.phiInterface quantum,
      [.branch condition (leftEvents ++ [finish left true]) (rightEvents ++ [finish right false]) classical])

def layer (recurse : Reader) (initial : Interface) (operations : List Op) : Option Result :=
  operations.foldlM (fun (state,events) op => do
    let (next,added) ← readStep recurse state op
    pure (next,events ++ added)) (initial,[])

theorem read_succ (fuel : Nat) (initial : Interface) (operations : List Op) :
    Semantics.Observation.readOps (fuel+1) initial operations =
      layer (Semantics.Observation.readOps fuel) initial operations := by
  unfold Semantics.Observation.readOps layer
  apply congrArg (fun step : Result → Op → Option Result => operations.foldlM step (initial,[]))
  funext before op
  rcases before with ⟨state,events⟩
  cases op <;> first
  | rfl
  | simp [readStep,Option.bind_assoc]

/- The executable reader emits the same events without appending to a
growing prefix on each operation. Each arm still invokes the reader at the
predecessor fuel and finishes with its own permutation. -/
private def collect (recurse : Reader) (before : Result) (op : Op) : Option Result := do
  let (next,added) ← readStep recurse before.1 op
  return (next,added.reverseAux before.2)

private def chronological (result : Result) : Result :=
  (result.1,result.2.reverse)

private theorem collect_eq (recurse : Reader) (ops : List Op)
    (state : Interface) (rev : List Event) :
    (ops.foldlM (collect recurse) (state,rev)).map chronological =
      ops.foldlM (fun (before,events) op => do
        let (next,added) ← readStep recurse before op
        pure (next,events ++ added)) (state,rev.reverse) := by
  induction ops generalizing state rev with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    cases h : readStep recurse state op with
    | none => simp [collect,h]
    | some result =>
      rcases result with ⟨next,added⟩
      simpa [collect,h] using ih next (added.reverseAux rev)

private def readEvents (fuel : Nat) : Reader :=
  Nat.rec (fun _ _ => none) (fun _ recurse initial ops =>
    (ops.foldlM (collect recurse) (initial,[])).map chronological) fuel

theorem readEvents_eq (fuel : Nat) :
    readEvents fuel = Semantics.Observation.readOps fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext initial operations
    rw [read_succ]
    change (operations.foldlM (collect (readEvents fuel)) (initial,[])).map chronological = _
    rw [ih,collect_eq]
    rfl

def readBuffered (program : Semantics.Observation.Program) : Option Semantics.Observation.Prepared := do
  let initial := Semantics.RawTrace.initial program.inputs
  let (state,events) ← readEvents 65 initial program.operations
  let wires := program.outputs.flatMap fun token =>
    ((state.live.find? (fun port => port.token == token)).map (·.wires)).getD []
  return ⟨state,events ++ [.pure (.reorder state.frame.length (Semantics.RawTrace.axes state wires))],
    initial.frame.length⟩

theorem readBuffered_eq (program : Semantics.Observation.Program) :
    readBuffered program = Semantics.Observation.read program := by
  unfold readBuffered
  rw [readEvents_eq]
  rfl

end QleisliKernel.Raw.ObservationAgreement
