import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF
import QleisliKernel.Semantics.Observation
import QleisliKernel.Raw.Pure

/-! VM-26 ownership, effects, global SSA freshness, lexical branches and phis.
All nineteen original raw constructors are checked from original operations.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
/- The executable reader belongs with the Raw checker. The reference
reader remains independent. The successor equation below retains every
constructor, branch and phi permutation. -/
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

namespace QleisliKernel.Raw.Observation
open Semantics.Raw Semantics.Observation Semantics.Finite Finite

/-- Specification of the chronological insertion order. The checker maintains
the tree incrementally. It never reconstructs it from the log. -/
def bindingIndex (newest : List (Nat × Nat)) : Std.TreeMap.Raw Nat Nat :=
  newest.foldr (fun entry index => index.insert entry.1 entry.2) ∅

private theorem bindingIndex_wf (newest : List (Nat × Nat)) : (bindingIndex newest).WF := by
  induction newest with
  | nil => exact Std.TreeMap.Raw.WF.emptyc
  | cons _ _ ih => exact ih.insert

/-- The verifier owns the index. Only the chronological list is exposed to
the independent scope semantics. No index or scope comes from a caller. -/
structure ClassicalHistory where
  newest : List (Nat × Nat)
  scopes : Std.TreeMap.Raw Nat Nat
  canonical : scopes = bindingIndex newest
  exactIndex : ∀ id scope, scopes[id]? = some scope ↔ (id,scope) ∈ newest
  deriving Repr

namespace ClassicalHistory

private theorem empty_index :
    ∀ id scope : Nat, (∅ : Std.TreeMap.Raw Nat Nat)[id]? = some scope ↔
      (id,scope) ∈ ([] : List (Nat × Nat)) := by simp

def empty : ClassicalHistory := ⟨[],∅,rfl,empty_index⟩

def entries (issued : ClassicalHistory) : List (Nat × Nat) := issued.newest.reverse

theorem lookup (issued : ClassicalHistory) (id scope : Nat) :
    issued.scopes[id]? = some scope ↔ (id,scope) ∈ issued.entries := by
  simpa only [entries,List.mem_reverse] using issued.exactIndex id scope

/-- Two equal classical views cannot conceal different lookup tables. -/
theorem entries_inj {a b : ClassicalHistory} : a.entries = b.entries ↔ a = b := by
  constructor
  · intro same
    have logs : a.newest = b.newest := by simpa [entries] using same
    have maps : a.scopes = b.scopes := by rw [a.canonical,b.canonical,logs]
    cases a
    cases b
    simp_all
  · rintro rfl; rfl

theorem fresh (issued : ClassicalHistory) (id : Nat) :
    issued.scopes[id]? = none ↔ id ∉ issued.entries.map Prod.fst := by
  simp only [List.mem_map]
  constructor
  · rintro absent ⟨⟨value,scope⟩,member,rfl⟩
    have found := (issued.lookup value scope).mpr member
    simp [absent] at found
  · intro missing
    cases found : issued.scopes[id]? with
    | none => rfl
    | some scope => exact False.elim (missing ⟨(id,scope),(issued.lookup _ _).mp found,rfl⟩)

private theorem insert_index (issued : ClassicalHistory) (id scope : Nat)
    (absent : issued.scopes[id]? = none) :
    ∀ value owner, (issued.scopes.insert id scope)[value]? = some owner ↔
      (value,owner) ∈ (id,scope) :: issued.newest := by
  have wf : issued.scopes.WF := issued.canonical.symm ▸ bindingIndex_wf issued.newest
  intro value owner
  rw [Std.TreeMap.Raw.getElem?_insert wf,List.mem_cons,Prod.mk.injEq,← issued.exactIndex]
  by_cases same : id = value
  · subst value
    simp [absent,eq_comm]
  · simp [same,Ne.symm same]

private def extend (issued : ClassicalHistory) (id scope : Nat)
    (absent : issued.scopes[id]? = none) : ClassicalHistory :=
  ⟨(id,scope) :: issued.newest,issued.scopes.insert id scope,
    congrArg (fun index => index.insert id scope) issued.canonical,
    issued.insert_index id scope absent⟩

def insert (issued : ClassicalHistory) (id scope : Nat) : Raw.Check ClassicalHistory :=
  if id ≤ 4294967295 then
    if absent : issued.scopes[id]? = none then .ok (issued.extend id scope absent)
    else .error .invalid
  else .error .invalid

/-- Projecting the actual indexed update recovers the list check on successes
and failures, including out-of-range IDs and previously hidden arm locals. -/
theorem insert_eq (issued : ClassicalHistory) (id scope : Nat) :
    (issued.insert id scope).map entries =
      (do
        Raw.require (id ≤ 4294967295 && !(issued.entries.map (·.1)).contains id)
        return issued.entries ++ [(id,scope)] : Raw.Check (List (Nat × Nat))) := by
  unfold insert
  by_cases small : id ≤ 4294967295
  · by_cases absent : issued.scopes[id]? = none
    · have missing := (issued.fresh id).mp absent
      simp [small,absent,Raw.require,missing]
      change Except.ok (issued.extend id scope absent).entries = Except.ok (issued.entries ++ [(id,scope)])
      simp [entries,extend]
    · have present : id ∈ issued.entries.map Prod.fst :=
        Decidable.byContradiction fun h => absent ((issued.fresh id).mpr h)
      simp [small,absent,Raw.require,present]
      rfl
  · simp [small,Raw.require]
    rfl

def test (issued : ClassicalHistory) (id : Nat) (allowed : Nat → Bool) : Bool :=
  issued.scopes[id]?.any allowed

theorem test_eq (issued : ClassicalHistory) (id : Nat) (allowed : Nat → Bool) :
    issued.test id allowed =
      issued.entries.any fun (value,scope) => value == id && allowed scope := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,Option.any_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨scope,found,valid⟩
    exact ⟨(id,scope),(issued.lookup _ _).mp found,rfl,valid⟩
  · rintro ⟨⟨value,scope⟩,member,same,valid⟩
    exact ⟨scope,(issued.lookup _ _).mpr (same ▸ member),valid⟩

end ClassicalHistory

structure State where
  quantum : Raw.State := {}
  issued : ClassicalHistory := .empty
  active : List Nat := [0]
  scope : Nat := 0
  nextScope : Nat := 1
  observe : Bool := false
  deriving Repr

/-- The ordered list is reconstructed for the independent predicates and
the adjacent runtime views, never on the instruction lookup path. -/
def State.classical (state : State) := state.issued.entries

def visible (state : State) (id : Nat) : Bool :=
  state.issued.test id fun scope => state.active.contains scope

def visibleArm (state : State) (arm id : Nat) : Bool :=
  state.issued.test id fun scope => scope == arm || state.active.contains scope

theorem visible_eq (state : State) (id : Nat) :
    visible state id = state.classical.any fun (value,scope) =>
      value == id && state.active.contains scope :=
  state.issued.test_eq id _

theorem visibleArm_eq (state : State) (arm id : Nat) :
    visibleArm state arm id = state.classical.any fun (value,scope) =>
      value == id && (scope == arm || state.active.contains scope) :=
  state.issued.test_eq id _

def insertClassical (state : State) (id : Nat) : Raw.Check State := do
  let issued ← state.issued.insert id state.scope
  return {state with issued}

theorem classical_fresh (state next : State) (id : Nat)
    (ok : insertClassical state id = .ok next) :
    id ∉ state.classical.map (·.1) ∧ next.classical = state.classical ++ [(id,state.scope)] := by
  obtain ⟨issued,inserted,returned⟩ := except_bind_success _ _ _ ok
  have projected := state.issued.insert_eq id state.scope
  rw [inserted] at projected
  obtain ⟨_,success,result⟩ := except_bind_success _ _ _ projected.symm
  have valid := Raw.require_success _ success
  have same := Except.ok.inj returned
  subst next
  simp only [Bool.and_eq_true] at valid
  exact ⟨by simpa [State.classical] using valid.2,(Except.ok.inj result).symm⟩

def enter (state : State) : State :=
  {state with scope := state.nextScope,active := state.active ++ [state.nextScope],nextScope := state.nextScope+1}

def leave (parent arm : Nat) (state : State) : State :=
  {state with scope := parent,active := state.active.filter (· != arm)}

def consume (state : State) (token : Nat) : Raw.Check (Port × State) := do
  let (port,next) ← Raw.take state.quantum token
  return (port,{state with quantum := {next with
    frame := next.frame.filter (fun wire => !port.wires.contains wire)}})

def phiValid (left right : Raw.State) (phis : List QuantumPhi) : Bool :=
  Raw.unique (phis.map (·.thenToken)) && Raw.unique (phis.map (·.elseToken)) &&
  phis.length == left.live.length && phis.length == right.live.length &&
  left.live.all (fun port => (phis.map (·.thenToken)).contains port.token) &&
  right.live.all (fun port => (phis.map (·.elseToken)).contains port.token) &&
  phis.all (fun phi => match left.live.find? (fun port => port.token == phi.thenToken),
      right.live.find? (fun port => port.token == phi.elseToken) with
    | some a,some b => a.bits == b.bits && phi.wires.length == a.bits
    | _,_ => false)

/-- Both complete live interfaces, including caller frames and Unit owners,
are required. No arm-local quantum result may be silently dropped. -/
theorem phi_coverage (left right : Raw.State) (phis : List QuantumPhi)
    (ok : phiValid left right phis = true) :
    (∀ port ∈ left.live, port.token ∈ phis.map (·.thenToken)) ∧
    (∀ port ∈ right.live, port.token ∈ phis.map (·.elseToken)) := by
  simp only [phiValid,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  exact ⟨ok.1.1.2,ok.1.2⟩

/-- Issued identities normally grow by appending. Check that common case in
linear time, retaining the membership check for arbitrary public states. -/
def historySubset {α : Type} [BEq α] (before after : List α) : Bool :=
  if before.isPrefixOf after then true else before.all after.contains

/-- The fast path changes neither acceptance nor the shared work counter. -/
theorem historySubset_eq {α : Type} [BEq α] [LawfulBEq α] (before after : List α) :
    historySubset before after = before.all after.contains := by
  by_cases hprefix : before.isPrefixOf after = true
  · simp only [historySubset,hprefix,↓reduceIte]
    symm
    simp only [List.all_eq_true,List.contains_iff_mem]
    exact (List.isPrefixOf_iff_prefix.mp hprefix).subset
  · simp [historySubset,hprefix]

def quantumHistory (before after : State) : Bool :=
  historySubset before.quantum.seenTokens after.quantum.seenTokens &&
  historySubset before.quantum.seenWires after.quantum.seenWires

def history (before after : State) : Bool :=
  quantumHistory before after && historySubset before.classical after.classical

theorem history_eq (before after : State) : history before after =
    (before.quantum.seenTokens.all after.quantum.seenTokens.contains &&
    before.quantum.seenWires.all after.quantum.seenWires.contains &&
    before.classical.all after.classical.contains) := by
  simp only [history,quantumHistory,historySubset_eq]

/-- Arm states share the monotonically growing global identity store. Only
their live quantum frame/effect is restored to the common branch entry. -/
def restore (entry checked : State) : State :=
  let quantum := {entry.quantum with
    seenTokens := checked.quantum.seenTokens
    seenWires := checked.quantum.seenWires}
  {checked with quantum,observe := entry.observe}

/-- Original instruction body, parameterized by checking for nested arms.
Boundary invariants and work charging remain in checkStep. -/
def checkAction (dependencies : List Dependency)
    (recurse : State → List Semantics.Observation.Op → WorkM State)
    (state : State) (op : Semantics.Observation.Op) : WorkM State := do
  match op with
  | .pure operation => do
    exactWork (Exact.charge (Raw.rawFields ⟨[],[operation],[],.unitary⟩))
    let next ← lift (Raw.step (dependencies.map (·.signature)) state.quantum operation)
    let _ ← next.events.foldlM (fun _ event => Raw.Pure.eventCheck dependencies event) ()
    pure {state with quantum := next.state}
  | .measure input output => do
    let (port,next) ← lift (consume state input)
    guard (port.bits == 1)
    let next ← lift (insertClassical next output)
    pure {next with observe := true}
  | .reset input output wire => do
    let (port,next) ← lift (consume state input)
    guard (port.bits == 1)
    let quantum ← lift (Raw.input next.quantum ⟨output,[wire],1⟩)
    pure {next with quantum,observe := true}
  | .discard input => do
    let (_,next) ← lift (consume state input)
    pure {next with observe := true}
  | .constant _ output => lift (insertClassical state output)
  | .not input output => do
    guard (visible state input)
    lift (insertClassical state output)
  | .xor left right output | .and left right output => do
    guard (visible state left && visible state right)
    lift (insertClassical state output)
  | .branch condition thenOps elseOps quantum classical => do
    exactWork (Exact.charge (4*quantum.length + (quantum.map (fun phi => phi.wires.length)).sum + 3*classical.length))
    guard (visible state condition)
    let leftEntry := enter state
    let left ← recurse leftEntry thenOps
    let left := leave state.scope leftEntry.scope left
    let rightEntry := enter (restore state left)
    let right ← recurse rightEntry elseOps
    let right := leave state.scope rightEntry.scope right
    guard (phiValid left.quantum right.quantum quantum)
    -- All phi operands are resolved before ANY phi output is inserted.
    guard (classical.all fun phi => visibleArm right leftEntry.scope phi.thenId &&
      visibleArm right rightEntry.scope phi.elseId)
    let base : Raw.State := {right.quantum with
      live := [],frame := [],iso := left.quantum.iso || right.quantum.iso}
    let merged ← lift (quantum.foldlM (fun q phi => Raw.input q ⟨phi.output,phi.wires,phi.wires.length⟩) base)
    let next := {right with quantum := merged,observe := left.observe || right.observe}
    lift (classical.foldlM (fun next phi => insertClassical next phi.output) next)

/-- An instruction can only extend the global classical history. In
particular it cannot discard either arm's bindings on a branch exit. -/
def KeepsClassical (read : State → List Semantics.Observation.Op → WorkM State) : Prop :=
  ∀ state ops next work left, (read state ops).run work = (.ok next,left) →
    state.classical ⊆ next.classical

private theorem consume_keeps {state next : State} {input : Nat} {port : Port}
    (ok : consume state input = .ok (port,next)) : state.classical = next.classical := by
  obtain ⟨⟨_,_⟩,_,h⟩ := except_bind_success _ _ _ ok
  cases Except.ok.inj h
  rfl

private theorem insert_keeps {state next : State} {id : Nat}
    (ok : insertClassical state id = .ok next) : state.classical ⊆ next.classical := by
  rw [(classical_fresh _ _ _ ok).2]
  exact List.subset_append_left _ _

private theorem phis_keep (phis : List ClassicalPhi) (state next : State)
    (ok : phis.foldlM (fun s phi => insertClassical s phi.output) state = .ok next) :
    state.classical ⊆ next.classical := by
  induction phis generalizing state with
  | nil => cases Except.ok.inj ok; exact List.Subset.refl _
  | cons phi rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨middle,first,tail⟩ := except_bind_success _ _ _ ok
    exact List.Subset.trans (insert_keeps first) (ih middle tail)

theorem checkAction_keeps (dependencies : List Dependency)
    (recurse : State → List Semantics.Observation.Op → WorkM State) (sound : KeepsClassical recurse)
    (state result : State) (op : Semantics.Observation.Op) (work left : Nat)
    (ok : (checkAction dependencies recurse state op).run work = (.ok result,left)) :
    state.classical ⊆ result.classical := by
  cases op with
  | pure operation =>
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ ok
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    rw [(pure_success _ _ _ _ h).1]
    exact List.Subset.refl _
  | measure input output =>
    obtain ⟨⟨port,consumed⟩,_,hc,h⟩ := bind_success _ _ _ _ _ ok
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,_,hf,h⟩ := bind_success _ _ _ _ _ h
    rw [(pure_success _ _ _ _ h).1,consume_keeps (lift_success _ _ _ _ hc).1]
    have inserted := insert_keeps (lift_success _ _ _ _ hf).1
    exact inserted
  | reset input output wire =>
    obtain ⟨⟨port,consumed⟩,_,hc,h⟩ := bind_success _ _ _ _ _ ok
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    rw [(pure_success _ _ _ _ h).1,consume_keeps (lift_success _ _ _ _ hc).1]
    exact List.Subset.refl _
  | discard input =>
    obtain ⟨⟨port,consumed⟩,_,hc,h⟩ := bind_success _ _ _ _ _ ok
    rw [(pure_success _ _ _ _ h).1,consume_keeps (lift_success _ _ _ _ hc).1]
    exact List.Subset.refl _
  | constant _ _ => exact insert_keeps (lift_success _ _ _ _ ok).1
  | not _ _ | xor _ _ _ | and _ _ _ =>
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ ok
    exact insert_keeps (lift_success _ _ _ _ h).1
  | branch condition thenOps elseOps quantum classical =>
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ ok
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,_,ht,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,_,he,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    have first := sound _ _ _ _ _ ht
    have second := sound _ _ _ _ _ he
    have merged := phis_keep classical _ _ (lift_success _ _ _ _ h).1
    exact List.Subset.trans first (List.Subset.trans second merged)

/-- One original instruction with its shared work and boundary checks. -/
def checkStep (dependencies : List Dependency)
    (recurse : State → List Semantics.Observation.Op → WorkM State)
    (state : State) (op : Semantics.Observation.Op) : WorkM State := do
  -- Charge for the issued token and wire histories scanned by Raw.stateValid.
  exactWork (Exact.charge (1 + state.quantum.seenTokens.length + state.quantum.seenWires.length))
  guard (Raw.stateValid state.quantum)
  let next ← checkAction dependencies recurse state op
  guard (Raw.stateValid next.quantum && quantumHistory state next)
  pure next

def checkOps (dependencies : List Dependency) (fuel : Nat) : State → List Semantics.Observation.Op → WorkM State :=
  Nat.rec (fun _ _ => throw .limit) (fun _ recurse initial operations => do
    let result ← operations.foldlM (checkStep dependencies recurse) initial
    guard (Raw.stateValid result.quantum && quantumHistory initial result)
    return result) fuel

theorem fold_keeps (dependencies : List Dependency)
    (recurse : State → List Semantics.Observation.Op → WorkM State) (sound : KeepsClassical recurse)
    (state result : State) (ops : List Semantics.Observation.Op) (work left : Nat)
    (ok : (ops.foldlM (checkStep dependencies recurse) state).run work = (.ok result,left)) :
    state.classical ⊆ result.classical := by
  induction ops generalizing state work with
  | nil =>
    rw [(pure_success _ _ _ _ ok).1]
    exact List.Subset.refl _
  | cons op rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨middle,b,step,tail⟩ := bind_success _ _ _ _ _ ok
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ step
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨next,_,action,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    have same := (pure_success _ _ _ _ h).1
    subst middle
    exact List.Subset.trans (checkAction_keeps _ _ sound _ _ _ _ _ action) (ih next b tail)

theorem checkOps_keeps (dependencies : List Dependency) (fuel : Nat) :
    KeepsClassical (checkOps dependencies fuel) := by
  induction fuel with
  | zero => intro _ _ _ _ _ ok; cases ok
  | succ fuel ih =>
    intro state ops result work left ok
    unfold checkOps at ok
    obtain ⟨after,_,body,h⟩ := bind_success _ _ _ _ _ ok
    obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
    rw [(pure_success _ _ _ _ h).1]
    exact fold_keeps _ _ ih _ _ _ _ _ body

def outputValid (program : Semantics.Observation.Program) (state : State) : Bool :=
  Raw.outputValid ⟨program.inputs,[],program.outputs,program.effect⟩ state.quantum &&
  program.classicalOutputs.all (visible state) &&
  (!state.observe || program.effect == .observe) &&
  (program.effect != .unitary || state.quantum.frame.length == (program.inputs.flatMap (·.wires)).length)

structure Checked where
  program : Semantics.Observation.Program
  state : State
  prepared : Semantics.Observation.Prepared

/-- Original interfaces and operations are independently read into literal
instrument events. No Rust checker decision, extracted circuit or result flag
is an input. Retained dependencies must have been freshly reconstructed. -/
def verify (dependencies : List Dependency) (program : Semantics.Observation.Program) : WorkM Checked := do
  exactWork (Exact.charge (program.inputs.length + (program.inputs.map (fun port => port.wires.length)).sum +
    program.classicalInputs.length + program.outputs.length + program.classicalOutputs.length))
  let quantum ← lift (program.inputs.foldlM Raw.input {})
  let initial ← lift (program.classicalInputs.foldlM insertClassical {quantum})
  let state ← checkOps dependencies 65 initial program.operations
  guard (outputValid program state)
  let prepared ← lift (readOption (ObservationAgreement.readBuffered program))
  guard (prepared.state.live == state.quantum.live && prepared.state.frame == state.quantum.frame)
  return ⟨program,state,prepared⟩

private theorem bind_on_success (read : WorkM State) (left right : State → WorkM State)
    (same : ∀ next work remaining, read.run work = (.ok next,remaining) → left next = right next) :
    (read >>= left) = (read >>= right) := by
  funext work
  change (read >>= left).run work = (read >>= right).run work
  rw [bind_run,bind_run]
  cases h : read.run work with
  | mk outcome remaining =>
    cases outcome with
    | error => rfl
    | ok next => exact congrArg (fun action : WorkM State => action.run remaining) (same next _ _ h)

/-- Recover the full list guard for any action that preserves all issued
classical bindings. Equality is on the whole computation including failures
and remaining work, for every initial budget. -/
theorem restore_history_guard (state : State) (action : WorkM State)
    (keeps : ∀ next work left, action.run work = (.ok next,left) →
      state.classical ⊆ next.classical) :
    (do
      let next ← action
      guard (Raw.stateValid next.quantum && quantumHistory state next)
      pure next : WorkM State) =
    (do
      let next ← action
      guard (Raw.stateValid next.quantum && history state next)
      pure next : WorkM State) := by
  apply bind_on_success
  intro next work left h
  have retained := keeps _ _ _ h
  have same : history state next = quantumHistory state next := by
    simp only [history,historySubset_eq,Bool.and_eq_left_iff_imp,List.all_eq_true,List.contains_iff_mem]
    exact fun _ => retained
  rw [same]

theorem checkOps_invariants (dependencies : List Dependency) (fuel : Nat) (initial final : State)
    (ops : List Semantics.Observation.Op) (work left : Nat)
    (ok : (checkOps dependencies fuel initial ops).run work = (.ok final,left)) :
    Raw.stateValid final.quantum = true ∧ history initial final = true := by
  have kept := checkOps_keeps dependencies fuel _ _ _ _ _ ok
  cases fuel with
  | zero => cases ok
  | succ fuel =>
    unfold checkOps at ok
    obtain ⟨result,_,_,h⟩ := bind_success _ _ _ _ _ ok
    obtain ⟨_,_,hg,h⟩ := bind_success _ _ _ _ _ h
    have same := (pure_success _ _ _ _ h).1
    subst final
    have good := (guard_success _ _ _ _ hg).1
    simp only [Bool.and_eq_true] at good
    simp only [history,Bool.and_eq_true,historySubset_eq,List.all_eq_true,List.contains_iff_mem]
    exact ⟨good.1,good.2,kept⟩

/-- Globally issued quantum tokens, wires and classical values survive every
exclusive branch. Consuming an owner never makes its identity fresh again. -/
theorem checkOps_history (dependencies : List Dependency) (fuel : Nat) (initial final : State)
    (ops : List Semantics.Observation.Op) (work left : Nat)
    (ok : (checkOps dependencies fuel initial ops).run work = (.ok final,left)) :
    (∀ id ∈ initial.quantum.seenTokens, id ∈ final.quantum.seenTokens) ∧
    (∀ wire ∈ initial.quantum.seenWires, wire ∈ final.quantum.seenWires) ∧
    (∀ value ∈ initial.classical, value ∈ final.classical) := by
  have preserved := (checkOps_invariants _ _ _ _ _ _ _ ok).2
  simp only [history_eq,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at preserved
  exact ⟨preserved.1.1,preserved.1.2,preserved.2⟩

/-- The actual right-arm entry inherits every ID issued by the complete left
arm. Restoration changes only its live frame/effect, never global freshness. -/
theorem exclusive_arms_history (dependencies : List Dependency) (fuel : Nat)
    (entry left right : State) (ops : List Semantics.Observation.Op) (work remaining : Nat)
    (ok : (checkOps dependencies fuel (enter (restore entry left)) ops).run work = (.ok right,remaining)) :
    (∀ id ∈ left.quantum.seenTokens, id ∈ right.quantum.seenTokens) ∧
    (∀ wire ∈ left.quantum.seenWires, wire ∈ right.quantum.seenWires) ∧
    (∀ value ∈ left.classical, value ∈ right.classical) := by
  simpa only [enter,restore,State.classical] using checkOps_history _ _ _ _ _ _ _ ok

/-- Structural facts retained for composition with independent denotations.
Independent OwnershipSafe, full EffectSound and quantitative resource bounds
are separate obligations. -/
structure Postcondition (program : Semantics.Observation.Program) (checked : Checked) : Prop where
  original : checked.program = program
  output : outputValid program checked.state = true
  state : Raw.stateValid checked.state.quantum = true
  reader : Semantics.Observation.read program = some checked.prepared
  live : checked.prepared.state.live = checked.state.quantum.live
  frame : checked.prepared.state.frame = checked.state.quantum.frame

theorem verify_postcondition (dependencies : List Dependency) (program : Semantics.Observation.Program)
    (checked : Checked) (work left : Nat)
    (ok : (verify dependencies program).run work = (.ok checked,left)) :
    Postcondition program checked := by
  obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,_,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨initial,a,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨state,b,ops,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,_,valid,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨prepared,_,read,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,_,aligned,h⟩ := bind_success _ _ _ _ _ h
  have same := (pure_success _ _ _ _ h).1
  subst checked
  have original : Semantics.Observation.read program = some prepared := by
    have reader := (lift_success _ _ _ _ read).1
    rw [ObservationAgreement.readBuffered_eq] at reader
    unfold readOption at reader
    cases source : Semantics.Observation.read program <;> simp_all
  have frames := (guard_success _ _ _ _ aligned).1
  simp only [Bool.and_eq_true,beq_iff_eq] at frames
  exact ⟨rfl,(guard_success _ _ _ _ valid).1,
    (checkOps_invariants dependencies 65 initial state program.operations a b ops).1,
    original,frames.1,frames.2⟩

theorem verify_conditions (dependencies : List Dependency) (program : Semantics.Observation.Program)
    (checked : Checked) (work left : Nat)
    (ok : (verify dependencies program).run work = (.ok checked,left)) :
    checked.program = program ∧ outputValid program checked.state = true ∧
    Semantics.Observation.read program = some checked.prepared := by
  have facts := verify_postcondition _ _ _ _ _ ok
  exact ⟨facts.original,facts.output,facts.reader⟩

end QleisliKernel.Raw.Observation
