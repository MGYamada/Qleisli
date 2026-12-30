import QleisliKernel.SourceTypes.GenericCatalogue

/-! The finite-project source-judgment fragment. Original syntax, inference,
scope and static call premises come from the complete checked catalogue.
These rows expose a bounded comparison with a producer's claims. They confer
no evidence of emitted intervals, accepted handles or operational access.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes.Judgment

open SourceEffectClosure GenericTypeTrace Semantics.SymbolicBasis

inductive Failure where
  | unsupported | capacity | missing | invalid
  deriving BEq, DecidableEq, Repr

structure Signature where
  header : List LocatedToken
  exported : Bool
  formals : List StaticHeaders.Formal
  premises : List (StaticHeaders.Access × String)
  ports : List GenericValues.Value
  result : GenericValues.Value
  declared : Option Semantics.Raw.Effect
  inferred : Semantics.Raw.Effect
  references : List DefId
  deriving BEq, DecidableEq, Repr

inductive Node where
  | empty
  | literal (value : Bool)
  | move (term : QuantumMoves.Term)
  | group
  | call (callee : List LocatedToken)
  | binding (pattern : List LocatedToken)
  | sequence
  | conditional
  | matching (labels : List (List LocatedToken))
  | staticConditional
  | staticFold (first last : List LocatedToken) (index : LocatedToken) (pattern : QuantumMoves.Term)
  | coherent (selection : QuantumMatch.Parsed)
  | access (callee : List LocatedToken) (owners : List (LocatedToken × Bool))
  | workspace (logical : List LocatedToken) (data scratch : LocatedToken) (dirty : Bool)
  | record (name : List LocatedToken) (fields : List LocatedToken)
  | variant (name : List LocatedToken) (member : LocatedToken)
  | projection (member : LocatedToken)
  | basis
  deriving BEq, DecidableEq, Repr

/-- Header tokens retain the complete original `requires` clause. Natural
actuals are in the target's mixed ordinal space. Even a name-only provider
keeps its defining module and the source location where it was supplied. -/
inductive Row where
  | dependency (localName target : DefId)
  | nominal (id : DefId) (basis : Semantics.FiniteCarrier.Basis)
  | referenceMeaning (id reference : DefId) (tokens : List LocatedToken)
  | pendingMeaning (body : DefId) (original : Parameter) (offset : Nat)
      (id reference : DefId) (subject : GenericOperation.Node)
  | declaration (id : DefId) (signature : Signature)
  | expression (id : DefId) (path : List Nat) (span : Option SourceSpan) (node : Node)
  | application (caller target : DefId) (written : List LocatedToken) (scope : List String)
      (naturals : List (Parameter × Semantics.SourceAffine.Form))
      (operations : List (Parameter × DefId))
  | applicable (body origin : DefId) (offset : Nat) (kind : GenericOperation.RequirementKind)
      (subject : GenericOperation.Node)
  | capability (body origin : DefId) (offset : Nat) (kind : GenericOperation.RequirementKind)
      (paths : OperationPaths.Paths) (nodes : List GenericOperation.Node)
  deriving BEq, DecidableEq, Repr

private def extent (tokens : List LocatedToken) : Option SourceSpan := do
  return ⟨(← tokens.head?).span.startByte, (← tokens.getLast?).span.endByte⟩

/-- Paths index children in source order. Static selection never removes
the unchosen subtree. An exhausted traversal cannot return a partial list. -/
private def expressions (id : DefId) : Nat → List Nat → {tokens : List LocatedToken} →
    SourceSyntax.Tree tokens → Except Failure (List Row) :=
  Nat.rec (fun _ {_} _ => throw .capacity) (fun _ next path {tokens} tree => do
    let here := Row.expression id path (extent tokens)
    let child := fun (i : Nat) {ts : List LocatedToken} (t : SourceSyntax.Tree ts) => next (path ++ [i]) t
    let children := fun (trees : List (Sigma SourceSyntax.Tree)) =>
      (trees.zipIdx.mapM fun pair => child pair.2 pair.1.2).map List.flatten
    match tree with
    | .empty .. => return [here .empty]
    | .literal _ value _ => return [here (.literal value)]
    | .move _ term _ => return [here (.move term)]
    | .group _ args => return here .group :: (← children args.trees)
    | .call parsed args => return here (.call parsed.call.callee) :: (← children args.trees)
    | .exclusive call _ =>
      if call.hasOrdinary || call.arguments.any (fun a => !a.2.selector.isEmpty) then
        throw .unsupported
      let owners := call.arguments.map fun a => (a.2.owner,a.2.role == .ctrl)
      return [here (.access call.parsed.call.callee owners)]
    | .workspace written data dirty body =>
      let p := written.parts
      let row := here (.workspace p.logical.tokens p.dataBinder p.scratchBinder p.dirty.isSome)
      let scratch ← dirty.trees.mapM fun t => child 1 t.2
      return row :: ((← child 0 data) ++ scratch.flatten ++ (← child 2 body))
    | .variant written => return [here (.variant written.typeTokens written.member)]
    | .record written fields =>
      return here (.record written.typeTokens (written.initializers.map (·.name))) ::
        (← children fields.trees)
    | .projection written receiver =>
      return here (.projection written.member) :: (← child 0 receiver)
    | .binding parsed rhs rest =>
      return here (.binding parsed.statement.pattern) :: ((← child 0 rhs) ++ (← child 1 rest))
    | .sequence _ first rest => return here .sequence :: ((← child 0 first) ++ (← child 1 rest))
    | .basis _ input body => return here .basis :: ((← child 0 input) ++ (← child 1 body))
    | .conditional _ condition yes no =>
      return here .conditional :: ((← child 0 condition) ++ (← child 1 yes) ++ (← child 2 no))
    | .matching written selected arms =>
      let labels := written.parts.arms.map (fun arm => arm.label.typeTokens ++ [arm.label.member])
      let branches ← arms.trees.zipIdx.mapM fun pair => child (pair.2+1) pair.1.2
      return here (.matching labels) :: ((← child 0 selected) ++ branches.flatten)
    | .staticConditional _ yes no =>
      return here .staticConditional :: ((← child 0 yes) ++ (← child 1 no))
    | .staticFold written initial body =>
      let fold := Node.staticFold written.parts.first written.parts.last written.parts.index written.carryPattern
      return here fold :: ((← child 0 initial) ++ (← child 1 body))
    | .selection _ parsed _ => return [here (.coherent parsed)]
    | .selectionExpression _ parsed _ selector target =>
      return here (.coherent parsed) :: ((← child 0 selector) ++ (← child 1 target))
    | _ => throw .unsupported)

private def signature {sources} (c : GenericCatalogue.Checked sources)
    (i : Fin c.records.length) : Signature :=
  let body := c.records[i.val]'i.isLt
  let defn := body.definition
  let original := defn.original.envelope
  ⟨original.occurrence.header,original.declaration.isPublic,defn.original.header.formals,
    defn.original.header.access,defn.parameters,defn.result,original.parsedHeader.effect,
    (c.all.get i).inferredEffect,GenericCatalogue.bodyReferences body⟩

def bitOperation : StaticHeaders.Kind → Bool
  | .operation ["Bit"] => true
  | .operation ["Bit",",",name] => identifier name
  | _ => false

/-- Only a resolved, direct Bit reference enters the comparison. Keep the
original declaration and its actual target. This does not discharge the
equation on any supplier. -/
def directMeaning {sources} (graph : SourceMeaning.Graph sources) :
    Option (DefId × DefId × List LocatedToken) := do
  let [node] := graph.nodes | none
  let .reference f := node.action | none
  if graph.root != 0 || graph.input != [.bit] || graph.output != [.bit] then none
  else some ((node.owner,node.name),
    (f.resolution.result.moduleName,f.resolution.result.declaration.name),node.original.tokens)

private def eligible (s : Signature) : Bool :=
  s.formals.all fun f =>
    match f.kind with
    | .natural => true
    | kind => bitOperation kind

private def bitOwner : GenericValues.Value := [.owner [.fixed .bit]]

private def application {sources} (entries : List (DefId × Signature)) (caller : DefId)
    (a : GenericOperation.ApplicationSource sources) : Except Failure Row := do
  let target := (a.owner,a.name)
  let some s := entries.lookup target | throw .invalid
  let key := fun (f : StaticHeaders.Formal) => (⟨a.owner,a.name,f.ordinal⟩ : Parameter)
  let naturals := (s.formals.filter (·.kind == .natural)).map key
  let operations := (s.formals.filter (bitOperation ·.kind)).map key
  if !a.basisActuals.isEmpty || naturals.length != a.naturalActuals.length ||
      operations != a.operationActuals.map (·.original) then throw .invalid
  if !a.naturalActuals.all (fun n => n.coefficients.all (· == 0) && n.constant ≥ 0) then
    throw .unsupported
  let providers ← a.operationActuals.mapM fun actual => do
    let [.provider owner name [] [] [] []] := actual.subject.nodes | throw .unsupported
    let some p := entries.lookup (owner,name) | throw .invalid
    if actual.subject.root != 0 || !p.formals.isEmpty ||
        SourceEffect.visible caller.1 owner p.exported p.declared p.inferred != .unitary ||
        p.inferred != .unitary || p.ports != [bitOwner] || p.result != bitOwner then throw .invalid
    pure (actual.original,(owner,name))
  return .application caller target a.tokens a.scope (naturals.zip a.naturalActuals) providers

private def applicable {sources} (body : DefId) (duty : GenericOperation.Duty sources) :
    Except Failure Row := do
  if let .meaning request := duty.requirement then
    let .formalMeaning key := duty.kind | throw .unsupported
    let some (name,reference,_) := directMeaning request.meaning.graph | throw .unsupported
    if name != (request.moduleName,request.declarationName) || duty.subject.root != 0 then throw .invalid
    let [node] := duty.subject.nodes | throw .unsupported
    match node with
    | .formal original => if key != original then throw .invalid
    | .provider _ _ [] [] [] [] => pure ()
    | _ => throw .unsupported
    return .pendingMeaning body key duty.origin.offset name reference node
  let .access paths := duty.requirement | throw .unsupported
  let nodes := duty.subject.nodes
  if duty.subject.root + 1 != nodes.length then throw .invalid
  let env := duty.origin.state
  let origin := (env.owner,env.name)
  match paths,duty.kind,nodes with
  | ⟨true,false,false⟩,.formalAccess _,[.formal _]
  | ⟨true,false,false⟩,.formalAccess _,[.provider _ _ [] [] [] []]
  | ⟨true,false,false⟩,.application,[.formal _]
  | ⟨false,false,true⟩,.selectionControl,[.provider _ _ [] [] [] []]
  | ⟨false,false,true⟩,.selectionControl,[.primitive .h _] =>
    let [node] := nodes | throw .invalid
    return .applicable body origin duty.origin.offset duty.kind node
  | _,.formalAccess _,[.formal _]
  | _,.formalAccess _,[.provider _ _ [] [] [] []]
  | _,.inverseFormation,[.formal _]
  | _,.application,[.formal _,.inverse 0]
  | _,.application,[.formal _,.controlled 0]
  | _,.runtimeTransform,[.provider _ _ [] [] [] []] =>
    return .capability body origin duty.origin.offset duty.kind paths nodes
  | _,_,_ => throw .unsupported

/-- No traversal starts from an entry's reachability set. Include every
import and every original body in source-table order, including unused ones. -/
def rows {sources} (c : GenericCatalogue.Checked sources) : Except Failure (List Row) := do
  if c.records.length > 64 || c.auxiliary.length > 64 then throw .capacity
  if !c.modules.all (fun m => m.disabled && identifier m.owner) then throw .unsupported
  let entries := (List.finRange c.records.length).map fun i =>
    ((c.records[i.val]'i.isLt).id,signature c i)
  let some entry := entries.lookup ("main","main") | throw .invalid
  if !entry.exported || !entry.ports.isEmpty || !entry.formals.isEmpty ||
      entry.result != [.ordinary [.fixed .bit]] || entry.declared != some .observe then
    throw .unsupported
  let imports ← c.auxiliary.mapM fun item => do
    match item with
    | .meaning owner name checked =>
      let some (id,reference,tokens) := directMeaning checked.graph | throw .unsupported
      if id != (owner,name) then throw .invalid
      pure (Row.referenceMeaning id reference tokens)
    | .record owner name record _ => pure (Row.nominal (owner,name) record.original.basis)
    | .nominal owner name catalogue _ => pure (Row.nominal (owner,name) catalogue.basis)
    | .imported owner name resolved _ =>
      let target := (resolved.moduleName,resolved.declaration.name)
      if !resolved.declaration.isPublic then throw .invalid
      if !["struct","enum"].contains resolved.declaration.kind then
        let some s := entries.lookup target | throw .invalid
        if !s.exported then throw .invalid
      pure (.dependency (owner,name) target : Row)
    | _ => throw .unsupported
  let bodies ← c.records.mapM fun body => do
    let some s := entries.lookup body.id | throw .invalid
    if !eligible s || !body.outcome.recursions.isEmpty ||
        !(GenericCatalogue.bodyMeanings body).all (directMeaning · |>.isSome) then throw .unsupported
    let syntaxRows ← expressions body.id 65 [] body.tree
    let calls ← (GenericCatalogue.bodyApplications body).mapM (application entries body.id)
    pure (.declaration body.id s :: (syntaxRows ++ calls) : List Row)
  let access ← c.records.mapM fun body => (GenericCatalogue.bodyDuties body).mapM (applicable body.id)
  return imports ++ bodies.flatten ++ access.flatten

/-- Equality is decisive. Only an otherwise exact ordered omission is
classified as missing coverage. A replacement, duplicate or reorder fails. -/
def compare (supplied expected : List Row) : Except Failure Unit :=
  if supplied = expected then .ok ()
  else if supplied.isSublist expected then .error .missing
  else .error .invalid

theorem compare_exact (supplied expected : List Row) (ok : compare supplied expected = .ok ()) :
    supplied = expected := by
  unfold compare at ok
  split at ok
  · assumption
  · split at ok <;> cases ok

end QleisliKernel.SourceTypes.Judgment
