import QleisliKernel.SourceTypes.Judgment

/-! Original binding identities and affine consumption before specialization.
The caller supplies the complete checked catalogue. A binding remains distinct
from its physical representation, including a record with no fields.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes.SourceOwners
open GenericValues SourceEffectClosure

inductive Failure where
  | unsupported | capacity | ownership | access | invalid
  deriving BEq, DecidableEq, Repr

/-- Structural tuples are prefix trees. A single owner or nominal node
prevents copying the enclosing product, independent of its encoding. -/
def copyable (value : Value) : Bool := value.all fun
  | .tuple _ => true
  | .ordinary [.fixed .unit] | .ordinary [.fixed .bit]
  | .ordinary [.fixed (.bits _)] | .ordinary [.bits _] => true
  | _ => false

theorem owner_not_copyable (value : Value) (has : hasOwner value = true) :
    copyable value = false := by
  obtain ⟨atom,mem,owned⟩ := List.any_eq_true.mp has
  cases atom <;> simp at owned
  rename_i basis
  cases ok : copyable value with
  | false => rfl
  | true =>
    have bad := List.all_eq_true.mp ok (.owner basis) mem
    contradiction

theorem record_not_copyable (origin fields rest) :
    copyable [.ordinary (.fixed (.record origin fields) :: rest)] = false := by
  cases rest <;> rfl

theorem enum_not_copyable (origin variants) :
    copyable [.ordinary [.fixed (.enumeration origin variants)]] = false := rfl

inductive Action where
  | introduce
  | copy
  | move
  | suspend (control : Bool)
  | resume (control : Bool)
  deriving BEq, DecidableEq, Repr

structure Event where
  declaration : DefId
  path : List Nat
  cell : Cell
  fields : List String
  selected : Value
  action : Action
  deriving BEq, DecidableEq, Repr

structure Shape where
  declaration : DefId
  path : List Nat
  value : Value
  deriving BEq, DecidableEq, Repr

structure Trace where
  events : List Event
  shapes : List Shape
  deriving BEq, DecidableEq, Repr

abbrev Key := String × Nat

def key (cell : Cell) : Key := (cell.name,cell.binding)

structure Scope where
  names : Environment := []
  spent : List Key := []
  loans : List (String × Bool) := []

def Scope.live (s : Scope) : Environment := s.names.filter fun cell => !s.spent.contains (key cell)
def Scope.quantum (s : Scope) : Environment := s.live.filter fun cell => hasOwner cell.value

/-- Both branches see the same outer snapshot. A shadowing local declaration
can expire without moving the original binding. Quantum entries must agree,
while an affine value is available only when neither path moved it. -/
def merge (before left right : Scope) : Except Failure Scope :=
  let originals := before.quantum.map key
  let remaining := fun (s : Scope) => s.quantum.map key
  if remaining left != remaining right || !(remaining left).all originals.contains then
    .error .ownership
  else .ok {before with spent := (left.spent ++ right.spent).eraseDups}

theorem merge_left {before left right result} (ok : merge before left right = .ok result)
    (k : Key) (spent : k ∈ left.spent) : k ∈ result.spent := by
  dsimp only [merge] at ok
  split at ok
  · cases ok
  · cases ok
    simp [spent]

structure State where
  scope : Scope := {}
  events : Array Event := #[]
  shapes : Array Shape := #[]
  left : Nat

abbrev CheckM := StateT State (Except Failure)

def spend : CheckM Unit := do
  let s ← get
  if s.left == 0 then throw .capacity
  set {s with left := s.left-1}

def replace (scope : Scope) : CheckM Unit := modify fun s => {s with scope}

def record (decl : DefId) (path : List Nat) (cell : Cell) (action : Action)
    (fields : List String := []) (selected : Value := cell.value) : CheckM Unit := do
  spend
  modify fun s => {s with events := s.events.push ⟨decl,path,cell,fields,selected,action⟩}

def introduce (decl : DefId) (path : List Nat) (pattern : List String) (value : Value)
    (offset : Nat) : CheckM Unit := do
  let scope := (← get).scope
  let .ok names := GenericValues.bind pattern value scope.live offset | throw .ownership
  for cell in names.reverse do
    if cell.binding == offset then record decl path cell .introduce
  replace {scope with names}

/-- Visibility and the original field declaration were checked by the
catalogue. Walk its nominal type tree in declaration order. A nested read
copies only its final field when that field is copyable. -/
def field (value : Value) (name : String) : CheckM Value := do
  let [.ordinary (.fixed (.record _ names) :: code)] := value | throw .invalid
  let mut remaining := code
  for label in names do
    let .ok (selected,rest) := splitCode remaining | throw .invalid
    if label == name then
      let .ok result := ordinaryValue selected | throw .invalid
      return result
    remaining := rest
  throw .invalid

def use (decl : DefId) (path : List Nat) (name : String) (fields : List String := []) :
    CheckM Value := do
  let scope := (← get).scope
  let some cell := scope.live.find? (·.name == name) | throw .ownership
  let selected ← fields.foldlM field cell.value
  if copyable selected then record decl path cell .copy fields selected
  else
    -- Moving a non-Copy field consumes the entire root, never a partial owner.
    if scope.loans.contains (name,true) || scope.loans.contains (name,false) then throw .access
    record decl path cell .move fields selected
    replace {scope with spent := key cell :: scope.spent}
  return selected

/-- Only a binding, possibly grouped and projected, permits a field read
without first evaluating an expression by value. -/
def place : Nat → {tokens : List LocatedToken} → SourceSyntax.Tree tokens →
    Option (String × List String) :=
  Nat.rec (fun {_} _ => none) (fun _ next {_} tree => do
    match tree with
    | .move _ [.name name] _ => return (name,[])
    | .projection written receiver =>
      let (name,fields) ← next receiver
      return (name,fields ++ [written.member.text])
    | .group group trees =>
      let [child] := trees.trees | none
      if (group.group.arguments.head?.bind (·.followingComma)).isSome then none
      next child.2
    | _ => none)

def nominal (rows : List Judgment.Row) (decl : DefId) (tokens : List LocatedToken) :
    Except Failure Value := do
  let localName ← match tokens.map (·.text) with
    | [name] => pure (decl.1,name)
    | [owner,"::",name] => pure (owner,name)
    | _ => throw .unsupported
  let resolved := (rows.findSome? fun
    | .dependency source target => if source == localName then some target else none
    | _ => none).getD localName
  let some basis := rows.findSome? (fun
    | .nominal id basis => if id == resolved then some basis else none
    | _ => none) | throw .invalid
  return [.ordinary (basis.map Semantics.SymbolicBasis.Atom.fixed)]

def signature (rows : List Judgment.Row) (id : DefId) : Except Failure Judgment.Signature := do
  let some signature := rows.findSome? (fun
    | .declaration key s => if key == id then some s else none
    | _ => none) | throw .invalid
  return signature

def callee (rows : List Judgment.Row) (decl : DefId) (tokens : List LocatedToken) : Option DefId :=
  rows.findSome? fun
    | .application caller target written _ _ _ =>
      if caller == decl && written == tokens then some target else none
    | _ => none

def ordinaryUnit : Value := [.ordinary [.fixed .unit]]
def ordinaryBit : Value := [.ordinary [.fixed .bit]]
def quantumBit : Value := [.owner [.fixed .bit]]
def quantumUnit : Value := [.owner [.fixed .unit]]

/-- Obtain the consuming result from the checked original declaration.
Formal operation calls in this profile have one Bit target. The checked
caller determines whether a control port is also present. -/
def application (rows : List Judgment.Row) (decl : DefId) (tokens : List LocatedToken)
    (arguments : List Value) : Except Failure Value := do
  if let some target := callee rows decl tokens then
    return (← signature rows target).result
  let .ok transformed := SourceRuntimeTransformSyntax.read tokens | throw .invalid
  if let some op := transformed then
    if !op.counts.isEmpty then throw .unsupported
    match op.access,arguments with
    | .controlled,[control,target] => return .tuple 2 :: (control ++ target)
    | .adjoint,[target] => return target
    | _,_ => throw .unsupported
  let [name] := tokens.map (·.text) | throw .unsupported
  if (← signature rows decl).formals.any (fun f => f.name == name && f.kind == .operation ["Bit"]) then
    return quantumBit
  match name,arguments with
  | "unit",[_] => return quantumUnit
  | "finish",[_] | "discard",[_] => return ordinaryUnit
  | "measure_z",[_] => return ordinaryBit
  | "h",[target] | "global_phase_eighth",[target] => return target
  | "cnot",[a,b] => return .tuple 2 :: (a ++ b)
  | "join",[[.owner a],[.owner b]] => return [.owner (.fixed .pair :: a ++ b)]
  | "split",[[.owner c]] =>
    let .ok (a,b) := pairCodes c | throw .invalid
    return [.tuple 2,.owner a,.owner b]
  | _,_ => throw .unsupported

end QleisliKernel.SourceTypes.SourceOwners
