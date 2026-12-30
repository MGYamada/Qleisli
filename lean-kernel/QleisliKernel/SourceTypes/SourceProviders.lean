import QleisliKernel.SourceTypes.Judgment

/-! Derive each executable demand from its original operation description.
An open operation requires explicit formal premises. A closed one must
reduce to a supported source implementation, including in unselected code.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes.SourceProviders
open SourceEffectClosure Semantics.SymbolicBasis OperationPaths

inductive Failure where
  | unsupported | capacity | capability | binding
  deriving BEq, DecidableEq, Repr

inductive Recipe where
  | identity | hadamard | phaseEighth
  deriving BEq, DecidableEq, Repr

structure Implementation where
  provider : DefId
  chain : List DefId
  basis : Code
  recipe : Recipe
  deriving BEq, DecidableEq, Repr

inductive Route where
  | formal (key : Parameter) (premises : Paths)
  | named (implementation : Implementation)
  | hadamard
  deriving BEq, DecidableEq, Repr

structure Occurrence where
  declaration : DefId
  tokens : List LocatedToken
  deriving BEq, DecidableEq, Repr

structure Supply where
  formal : Parameter
  actual : Occurrence
  application : Option Occurrence
  deriving BEq, DecidableEq, Repr

structure Demand where
  body : DefId
  origin : Occurrence
  kind : GenericOperation.RequirementKind
  bindings : List Supply
  suppliers : List (Nat × Occurrence)
  requested : Paths
  requiredAtLeaf : Paths
  route : Route
  deriving BEq, DecidableEq, Repr

def signature (rows : List Judgment.Row) (id : DefId) : Option Judgment.Signature :=
  rows.findSome? fun
    | .declaration key value => if key == id then some value else none
    | _ => none

def premises (s : Judgment.Signature) (name : String) : Paths :=
  ⟨s.premises.contains (.applicable,name),s.premises.contains (.adjointable,name),
   s.premises.contains (.controllable,name)⟩

def covers (granted required : Paths) : Bool := granted.meet required == required

theorem covers_adjoint (permissions : Paths) :
    covers permissions ⟨false,true,false⟩ = true ↔ permissions.adjointable = true := by
  rcases permissions with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem covers_control (permissions : Paths) :
    covers permissions ⟨false,false,true⟩ = true ↔ permissions.controllable = true := by
  rcases permissions with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- Inspect the original checked unary definition, following only literal
one-argument calls. Every leaf has a forward, inverse and controlled recipe.
A declaration, a Meaning or a unitary effect cannot substitute for a leaf. -/
def implementation {sources} (c : GenericCatalogue.Checked sources) (rows : List Judgment.Row) :
    Nat → String → DefId → Except Failure Implementation :=
  Nat.rec (fun _ _ => throw .capacity) (fun _ next caller id => do
    let some s := signature rows id | throw .binding
    let some b := c.records.find? (·.id == id) | throw .binding
    let [.owner basis] := s.result | throw .unsupported
    if !s.formals.isEmpty || s.ports != [s.result] || b.definition.declared.isSome ||
        (basis != [.fixed .bit] && basis != [.fixed .unit]) then throw .unsupported
    if (caller != id.1 && !s.exported) || s.inferred != .unitary ||
        SourceEffect.visible caller id.1 s.exported s.declared s.inferred != .unitary then
      throw .capability
    let .ok [[parameter]] := ParameterPatterns.read b.definition.original.envelope | throw .unsupported
    match b.tree with
    | .move _ [.name name] _ =>
      if parameter != name then throw .binding
      return ⟨id,[id],basis,.identity⟩
    | .call call arguments =>
      let [⟨_,.move _ [.name name] _⟩] := arguments.trees | throw .unsupported
      if name != parameter then throw .binding
      let written := call.call.callee
      if let some callee := rows.findSome? (fun
        | .application source target tokens _ [] [] =>
          if source == id && tokens == written then some target else none
        | _ => none) then
        let child ← next id.1 callee
        if child.basis != basis then throw .binding
        return ⟨id,id :: child.chain,basis,child.recipe⟩
      match written.map (·.text) with
      | ["h"] =>
        if basis != [.fixed .bit] then throw .capability
        return ⟨id,[id],basis,.hadamard⟩
      | ["global_phase_eighth"] => return ⟨id,[id],basis,.phaseEighth⟩
      | _ => throw .unsupported
    | _ => throw .unsupported)

private def occurrence {sources} (o : GenericOperation.Origin sources) : Occurrence :=
  ⟨(o.state.owner,o.state.name),o.tokens⟩

/-- The two admitted unary transformations propagate different demands
to the original child. Applying an inverse needs the adjoint path. Applying
a controlled value needs the control path, even at target width zero. -/
private def leaf (nodes : List GenericOperation.Node) (requested : Paths) :
    Except Failure (GenericOperation.Node × Paths) := do
  match nodes with
  | [node] => return (node,requested)
  | [node,.inverse 0] | [node,.controlled 0] =>
    let shape : OperationPaths.Shape :=
      if nodes == [node,.inverse 0] then .inverse 0 else .controlled 0
    let [(0,demand)] := shape.children requested | throw .capability
    return (node,demand)
  | _ => throw .unsupported

private def check {sources} (c : GenericCatalogue.Checked sources)
    (rows : List Judgment.Row) (body : DefId) (d : GenericOperation.Duty sources) :
    Except Failure Demand := do
  -- Meaning is a separate, pending equation, never an access capability.
  let requested ← match d.requirement,d.kind with
    | .access requested,_ => pure requested
    | .meaning _,.formalMeaning _ => pure ⟨false,false,false⟩
    | _,_ => throw .unsupported
  let (node,needed) ← leaf d.subject.nodes requested
  let bindings := d.bindings.map fun b =>
    let application := b.application.map fun a => Occurrence.mk (a.state.owner,a.state.name) a.tokens
    Supply.mk ⟨b.owner,b.name,b.formal.ordinal⟩ (occurrence b.actual) application
  let route ← match node with
    | .formal key => do
      let id := (key.moduleName,key.declarationName)
      if id != body then throw .binding
      let some s := signature rows id | throw .binding
      let some formal := s.formals.find? (·.ordinal == key.ordinal) | throw .binding
      if !Judgment.bitOperation formal.kind then throw .binding
      let grants := premises s formal.name
      if !covers grants needed then throw .capability
      pure (Route.formal key grants)
    | .provider owner name [] [] [] [] => do
      let recipe ← implementation c rows 65 body.1 (owner,name)
      if let some key := d.kind.formal? then
        let some binding := bindings.find? (·.formal == key) | throw .binding
        let some call := binding.application | throw .binding
        if !rows.any (fun
          | .application caller target tokens _ _ providers =>
            caller == body && call == ⟨caller,tokens⟩ && target == (key.moduleName,key.declarationName) &&
              providers.lookup key == some (owner,name)
          | _ => false) then throw .binding
      pure (Route.named recipe)
    | .primitive .h _ => pure Route.hadamard
    | _ => throw .unsupported
  let suppliers := d.suppliers.map fun (n,o) => (n,occurrence o)
  return ⟨body,occurrence d.origin,d.kind,bindings,suppliers,requested,needed,route⟩

def read {sources} (c : GenericCatalogue.Checked sources) (rows : List Judgment.Row) :
    Except Failure (List Demand) := do
  if c.duties.length > 256 then throw .capacity
  let demands ← c.records.mapM fun body =>
    (GenericCatalogue.bodyDuties body).mapM (check c rows body.id)
  return demands.flatten

end QleisliKernel.SourceTypes.SourceProviders
