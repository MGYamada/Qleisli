import Protocol.LoweringTrace
import QleisliKernel.SourceTypes.SourceOwners

/-! Constructor-wise consumption of checked finite programs. No operation is
generated. A body succeeds only at the end of the original instruction block.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.StructuralLowering
open SourceTypes SourceEffectClosure GenericTypeTrace

abbrev Visitor := Frame → List Nat → Environment → {ts : List LocatedToken} →
  SourceSyntax.Tree ts → ReadM Operand

private def block {α : Type} (stream : Stream) (read : ReadM α) : ReadM α := do
  let previous := (← get).cursor
  modify fun s => {s with cursor := stream}
  let result ← read
  require (← get).cursor.pending.isEmpty
  modify fun s => {s with cursor := previous}
  return result

private def program {s} (d : SourceJudgment.Derivation s) (index : Nat) :
    ReadM Semantics.Observation.Program := do
  let some body := d.input.value.artifact.programs[index]? | throw .invalid
  modify fun st => {st with programs := index :: st.programs}
  return body

private def providerBody {s} (d : SourceJudgment.Derivation s) (next : Visitor)
    (id : DefId) (caller index bits : Nat) : ReadM Unit := do
  let body ← definition d id
  let p ← program d index
  let [input] := p.inputs | throw .invalid
  require (input.bits == bits && p.classicalInputs.isEmpty && p.classicalOutputs.isEmpty && p.effect == .unitary)
  let env ← parameters body [[.quantum input.token]]
  let result ← block ⟨⟨index,[]⟩,0,p.operations⟩
    (next {declaration := id, caller := some caller} [] env body.tree)
  require (result.ports == p.outputs.map Port.quantum && result.ports.length == 1)

private def interface {s} (d : SourceJudgment.Derivation s) (id : DefId) :
    ReadM Semantics.Finite.Basis := do
  let body ← definition d id
  require (body.definition.original.header.formals.isEmpty &&
    body.definition.parameters == [body.definition.result] && body.definition.declared.isNone)
  match body.definition.result with
  | [.owner [.fixed .unit]] => return [.unit]
  | [.owner [.fixed .bit]] => return [.bit]
  | _ => throw .unsupported

/-- Follow original references, including identity leaves and dormant
branches that emit no instruction. The same finite structural allowance
pays for this extra catalogue traversal. -/
def providerSources {sources} (catalogue : GenericCatalogue.Checked sources) (id : DefId) :
    ReadM (List Nat) := do
  let st ← get
  match (GenericCatalogue.selectRecords catalogue.records 512 [id] []).run (st.remaining * 4096) with
  | (.error .limit,_) => throw .capacity
  | (.error _,_) => throw .invalid
  | (.ok records,left) =>
    set {st with remaining := left / 4096}
    -- Resolution rows retain the original reexport chain for each
    -- selected body. Unused imports in the same module are unrelated.
    let owners := records.flatMap fun body =>
      body.owner :: (body.definition.rows ++ body.outcome.rows).map Prod.fst
    -- A provider lists modules by name. The artifact allocates indices
    -- on first use across all providers, so those indices may decrease.
    let selected := sources.toList.zipIdx.filter fun (row,_) => owners.contains row.1
    return (selected.mergeSort fun a b => a.1.1 ≤ b.1.1).map Prod.snd

/-- Both roles refer to the original provider in this fragment. Even if
its declaration is shared, replay both programs at every actual use. The
ordered target can have no axes while still having a live input owner. -/
private def applied {s} (d : SourceJudgment.Derivation s) (next : Visitor)
    (site : Site) (formal : Option String) (id : DefId) (args : List Ports)
    (access : SourceRuntimeTransformSyntax.Access) : ReadM Ports := do
  let basis ← interface d id
  let bits := Semantics.Finite.width basis
  let controlled := access == .controlled
  let cursor := (← get).cursor
  let offset : Nat := if controlled then 1 else 0
  let some (.pure (.applyUnitary _ _ [⟨controls,.contract axes index reverse⟩])) :=
    cursor.pending[offset]? | throw .invalid
  require (reverse == (access == .adjoint) && controls == (if controlled then [⟨0,true⟩] else []) &&
    axes == List.range' (if controlled then 1 else 0) bits)
  let some entry := d.input.value.artifact.entries[index]? | throw .invalid
  let .circuit target := entry.target | throw .invalid
  let name := id.1 ++ "::" ++ id.2
  require (entry.implementationName == name && entry.specificationName == name && entry.signature == basis)
  let kind := match formal,access with
    | some f,.forward => Kind.provider f id index entry.implementation target
    | _,_ => Kind.transformed access formal id index entry.implementation target
  interval site kind args.flatten fun caller => do
    let input ← if controlled then do
        let [[.quantum c],[.quantum t]] := args | throw .invalid
        let .pure (.join x y joined) ← instruction | throw .invalid
        require (c == x && t == y)
        pure joined
      else do
        let [[.quantum t]] := args | throw .invalid
        pure t
    let .pure (.applyUnitary a b _) ← instruction | throw .invalid
    require (input == a)
    modify fun st => {st with entries := index :: st.entries}
    providerBody d next id caller entry.implementation bits
    providerBody d next id caller target bits
    require (entry.sources == (← providerSources d.catalogue id))
    if controlled then
      let .pure (.split arg x y 1) ← instruction | throw .invalid
      require (arg == b)
      return [.quantum x,.quantum y]
    return [.quantum b]

/-- The direct adjoint lowering in this profile inlines the reversed scalar.
Read the actual named provider body as well as the exact inverse step. -/
private def inversePhase {s} (d : SourceJudgment.Derivation s) (site : Site)
    (id : DefId) (args : List Ports) : ReadM Ports := do
  let _ ← interface d id
  let body ← definition d id
  let .call parsed children := body.tree | throw .unsupported
  let written := parsed.call.callee
  require (written.map (·.text) == ["global_phase_eighth"] && (← named d id written).isNone)
  let [⟨_,.move _ term _⟩] := children.trees | throw .unsupported
  let [[.quantum q]] := args | throw .invalid
  require ((← moved (← parameters body args) term).ports == [.quantum q])
  interval site (.inversePhase id) [.quantum q] fun _ => do
    let .pure (.applyUnitary a b [⟨[],.monomial [] [0] [7]⟩]) ← instruction | throw .invalid
    require (a == q)
    return [.quantum b]

private def call {s} (d : SourceJudgment.Derivation s) (next : Visitor) (site : Site)
    (written : List LocatedToken) (args : List Ports) : ReadM Ports := do
  let frame := site.frame
  if let some (target,actuals) ← named d frame.declaration written then
    let body ← definition d target
    let env ← parameters body args
    return ← interval site (.invoke target actuals) args.flatten fun caller =>
      (next ⟨target,some caller,actuals,[]⟩ [] env body.tree).map Operand.ports
  let .ok transform := SourceRuntimeTransformSyntax.read written | throw .invalid
  let (base,access) ← match transform with
    | none => pure (written,SourceRuntimeTransformSyntax.Access.forward)
    | some op => do
      if !op.counts.isEmpty then throw .unsupported
      pure (op.base.1,op.access)
  if let some (target,actuals) ← named d frame.declaration base then
    require (actuals == {})
    if access == .adjoint then return ← inversePhase d site target args
    if access != .controlled then throw .unsupported
    return ← applied d next site none target args access
  let [name] := base.map (·.text) | throw .unsupported
  if let some provider := frame.actuals.providers.lookup name then
    let body ← definition d frame.declaration
    let some f := body.definition.original.header.formals.find? (·.name == name) | throw .invalid
    let key : Semantics.SymbolicBasis.Parameter := ⟨body.owner,body.name,f.ordinal⟩
    let paths : OperationPaths.Paths := ⟨true,false,false⟩
    let duty := match access with
      | .forward => Judgment.Row.applicable body.id body.id site.span.startByte .application (.formal key)
      | .adjoint => .capability body.id body.id site.span.startByte .application paths [.formal key,.inverse 0]
      | .controlled => .capability body.id body.id site.span.startByte .application paths [.formal key,.controlled 0]
    require (d.rows.contains duty)
    return ← applied d next site (some name) provider args access
  if access != .forward then throw .unsupported
  interval site (.primitive name) args.flatten fun _ => literal name args

private def lookupOperand (env : Environment) (tokens : List LocatedToken) : ReadM Operand := do
  let .ok term := QuantumMoves.parse 65 (tokens.map (·.text)) | throw .unsupported
  moved env term

/-- A temporary whole-owner call replaces exactly the suspended SSA token
in the caller. In this primitive subset only the scalar phase preserves
all control sectors. Distinct logical owners survive even at width zero. -/
private def accessCall {s tokens} (d : SourceJudgment.Derivation s) (site : Site)
    (env : Environment) (call : AccessSyntax.CheckedAccessCall tokens) : ReadM Environment := do
  let [⟨_,arg⟩] := call.arguments | throw .unsupported
  let .whole := arg.selection | throw .unsupported
  let written := call.parsed.call.callee
  if (← named d site.frame.declaration written).isSome || call.hasOrdinary then throw .unsupported
  let [name] := written.map (·.text) | throw .unsupported
  if site.frame.actuals.providers.lookup name |>.isSome then throw .unsupported
  if !["h","global_phase_eighth"].contains name then throw .unsupported
  let owner := arg.owner.text
  let control := arg.role == .ctrl
  require (!control || name == "global_phase_eighth")
  let some ⟨type,[.quantum input]⟩ := env.lookup owner | throw .invalid
  let out ← interval site (.access name owner control) [.quantum input] fun _ =>
    literal name [[.quantum input]]
  let [.quantum _] := out | throw .invalid
  return (owner,⟨type,out⟩) :: env.filter (·.1 != owner)

/-- Read the two one-bit workspace forms that implement H on the data
and return the named scratch owner. A clean scope retains the physical
ancilla and exact use/logical steps. A dirty scope retains both ports. -/
private def workspace {s tokens bodyTokens} (d : SourceJudgment.Derivation s) (site : Site)
    (written : SourceWorkspaceSyntax.Checked tokens) (data scratch : Ports)
    (body : SourceSyntax.Tree bodyTokens) : ReadM Ports := do
  let .workspace .. := d.input | throw .unsupported
  let p := written.parts
  let [.quantum q] := data | throw .unsupported
  let .group _ fields := body | throw .unsupported
  let [⟨callTokens,.call call args⟩,⟨_,.move _ returned _⟩] := fields.trees | throw .unsupported
  let [⟨_,.move _ used _⟩] := args.trees | throw .unsupported
  require (used == [.name p.dataBinder.text] && returned == [.name p.scratchBinder.text])
  for callee in [p.logical.tokens,call.call.callee] do
    if callee.map (·.text) != ["h"] || (← named d site.frame.declaration callee).isSome then
      throw .unsupported
  let dirty := p.dirty.isSome
  let steps : List Semantics.Finite.Step := [⟨[],.hadamard 0⟩]
  interval site (.workspace dirty) (data ++ scratch) fun parent => do
    let child ← atSite {site.frame with caller := some parent} (site.path ++ [2,0]) callTokens
    if dirty then
      let [.quantum r] := scratch | throw .invalid
      let .pure (.join a b joined) ← instruction | throw .invalid
      require (a == q && b == r)
      let [.quantum out] ← interval child (.workspaceUse 0) [.quantum joined] (fun _ => do
        let .pure (.applyUnitary x out actual) ← instruction | throw .invalid
        require (x == joined && actual == steps)
        return [.quantum out]) | throw .invalid
      let .pure (.split arg x y 1) ← instruction | throw .invalid
      require (arg == out)
      return [.quantum x,.quantum y]
    else
      require scratch.isEmpty
      interval child (.workspaceUse 0) data fun _ => do
        let .pure (.certifiedCompute a b [_] [0,0] physical logical) ← instruction | throw .invalid
        require (a == q && physical == steps && logical == steps)
        return [.quantum b]

/-- The two admitted arm bodies are an original identity and the primitive H.
Check both resolutions and the written labels even for an empty interval. -/
private def arm {s} (d : SourceJudgment.Derivation s) (site : Site)
    (caller ordinal count : Nat) (a : QuantumMatch.Arm) (steps : List Semantics.Finite.Step) :
    ReadM Nat := do
  let [label] := a.label.map (·.text) | throw .unsupported
  if label != toString ordinal then throw .unsupported
  let child ← atSite {site.frame with caller := some caller} (site.path ++ [ordinal+2]) a.operation
  let resolved ← named d site.frame.declaration a.operation
  let one := ordinal == 1
  let stop ← match resolved with
    | some (target,bindings) => do
      require (bindings == {})
      let body ← definition d target
      let .move _ term _ := body.tree | throw .unsupported
      let env ← parameters body [[.quantum 0]]
      require ((← moved env term).ports == [.quantum 0])
      pure count
    | none => do
      if a.operation.map (·.text) != ["h"] then throw .unsupported
      require (steps[count]? == some ⟨[⟨0,one⟩],.hadamard 1⟩)
      pure (count+1)
  let _ ← interval child (.arm one (resolved.map Prod.fst) count stop) [] fun _ => pure []
  return stop

private def coherent {s} (d : SourceJudgment.Derivation s) (site : Site)
    (p : QuantumMatch.Parsed) (selector target : Operand) : ReadM Operand := do
  if selector.value != SourceOwners.quantumBit then throw .unsupported
  let [.owner _] := target.value | throw .unsupported
  let [.quantum c] := selector.ports | throw .unsupported
  let [.quantum t] := target.ports | throw .unsupported
  let [zero,one] := p.arms | throw .unsupported
  let ports ← interval site (.coherent p.keyword.text) (selector.ports ++ target.ports) fun caller => do
    let .pure (.join a b joined) ← instruction | throw .invalid
    require (a == c && b == t)
    let .pure (.applyUnitary input output steps) :: _ := (← get).cursor.pending | throw .invalid
    require (input == joined)
    let split ← arm d site caller 0 0 zero steps
    let stop ← arm d site caller 1 split one steps
    require (stop == steps.length)
    let _ ← instruction
    let .pure (.split arg x y 1) ← instruction | throw .invalid
    require (arg == output)
    return [.quantum x,.quantum y]
  return ⟨.tuple 2 :: selector.value ++ target.value,ports⟩

private def branches (site : Site) (condition : Ports) (yes no : ReadM Operand) : ReadM Operand := do
  let [.classical id] := condition | throw .invalid
  intervalWith Operand.ports site .conditional condition fun _ => do
    let parent := (← get).cursor
    let .branch c thenOps elseOps quantum classical ← instruction | throw .invalid
    require (id == c)
    let sub := fun choice ops =>
      ({block := {parent.block with branches := parent.block.branches ++ [(parent.offset,choice)]},
        pending := ops} : Stream)
    let left ← block (sub true thenOps) yes
    let right ← block (sub false elseOps) no
    require (left.value == right.value)
    match left.ports,right.ports,quantum,classical with
    | [.quantum a],[.quantum b],[phi],[] =>
      require (phi.thenToken == a && phi.elseToken == b)
      return ⟨left.value,[.quantum phi.output]⟩
    | [.classical a],[.classical b],[],[phi] =>
      require (phi.thenId == a && phi.elseId == b)
      return ⟨left.value,[.classical phi.output]⟩
    | _,_,_,_ => throw .unsupported

private def naturalNames (frame : Frame) : Semantics.SourceNatural.Names
  | [key] => frame.actuals.naturals.lookup key
  | _ => none

private def bound (frame : Frame) (expr : Semantics.SourceNatural.Expr) : ReadM Nat := do
  let some n := Semantics.SourceNatural.evaluate 65 (naturalNames frame) (fun _ _ => none) expr
    | throw .unsupported
  if n > 4294967295 then throw .capacity
  return n

private def visit {s} (d : SourceJudgment.Derivation s) : Nat → Visitor :=
  Nat.rec (fun _ _ _ {_} _ => throw .capacity) (fun _ next frame path env {ts} tree => do
    tick
    let site := atSite frame path ts
    let child := fun (i : Nat) {tokens : List LocatedToken} (t : SourceSyntax.Tree tokens) =>
      next frame (path ++ [i]) env t
    let children := fun (trees : List (Sigma SourceSyntax.Tree)) =>
      trees.zipIdx.mapM fun pair => child pair.2 pair.1.2
    match tree with
    | .empty .. => return ⟨SourceOwners.ordinaryUnit,[]⟩
    | .move _ term _ => moved env term
    | .group written args =>
      let fields ← children args.trees
      if fields.isEmpty then return ⟨SourceOwners.ordinaryUnit,[]⟩
      if let [only] := fields then
        if (written.group.arguments.head?.bind (·.followingComma)).isNone then return only
      return ⟨.tuple fields.length :: fields.flatMap (·.value),fields.flatMap (·.ports)⟩
    | .binding written value rest =>
      let rhs ← child 0 value
      let .ok pattern := QuantumMoves.parsePattern 65 (written.statement.pattern.map (·.text)) | throw .unsupported
      let localEnv ← liftM (bindPattern env pattern rhs)
      next frame (path ++ [1]) localEnv rest
    | .sequence _ first rest =>
      if let .exclusive written _ := first then
        let here ← atSite frame (path ++ [0]) written.parsed.call.render
        let updated ← accessCall d here env written
        return ← next frame (path ++ [1]) updated rest
      require (← child 0 first).ports.isEmpty
      child 1 rest
    | .literal _ value _ =>
      let ports ← interval (← site) (.primitive "bit") [] fun _ => do
        let .constant actual out ← instruction | throw .invalid
        require (value == actual)
        return [.classical out]
      return ⟨SourceOwners.ordinaryBit,ports⟩
    | .basis written input body =>
      let ⟨_,[.quantum q]⟩ ← child 0 input | throw .unsupported
      let .literal _ value _ := body | throw .unsupported
      if written.parts.pattern.map (·.text) != ["_"] then throw .unsupported
      let ports ← interval (← site) (.primitive "basis") [.quantum q] fun _ => do
        let .pure (.liftBasis a b [_] [v]) ← instruction | throw .invalid
        require (a == q && v == (if value then 1 else 0))
        return [.quantum b]
      return ⟨SourceOwners.quantumBit,ports⟩
    | .record written fields =>
      let .ordinary .. := d.input | throw .unsupported
      if written.initializers.length > 1 then throw .unsupported
      let .ok value := SourceOwners.nominal d.rows frame.declaration written.typeTokens | throw .unsupported
      return ⟨value,(← children fields.trees).flatMap (·.ports)⟩
    | .projection written receiver =>
      let .ordinary .. := d.input | throw .unsupported
      -- A projection onto the only Bit field has no packing operation.
      -- Wider active records require their own storage correspondence.
      let value ← child 0 receiver
      let [.ordinary [.fixed (.record _ [name]),.fixed .bit]] := value.value | throw .unsupported
      require (name == written.member.text)
      let [.classical bit] := value.ports | throw .invalid
      return ⟨SourceOwners.ordinaryBit,[.classical bit]⟩
    | .workspace written data dirty body =>
      let q ← child 0 data
      let scratch ← dirty.trees.mapM fun t => child 1 t.2
      let ports ← workspace d (← site) written q.ports (scratch.flatMap (·.ports)) body
      let value := if scratch.isEmpty then q.value else .tuple 2 :: q.value ++ SourceOwners.quantumBit
      return ⟨value,ports⟩
    | .call parsed args =>
      let values ← children args.trees
      let .ok result := SourceOwners.application d.rows frame.declaration parsed.call.callee
        (values.map (·.value)) | throw .unsupported
      let ports ← call d next (← site) parsed.call.callee (values.map (·.ports))
      return ⟨result,ports⟩
    | .conditional _ predicate yes no =>
      let c ← child 0 predicate
      branches (← site) c.ports (child 1 yes) (child 2 no)
    | .staticConditional written yes no =>
      let some selected := written.predicate.evaluate 65 (naturalNames frame) (fun _ _ => none)
        | throw .unsupported
      intervalWith Operand.ports (← site) (.staticChoice selected) [] fun _ =>
        if selected then child 0 yes else child 1 no
    | .staticFold written initial body =>
      let first ← bound frame written.start
      let last ← bound frame written.stop
      if last < first || last-first > 64 then throw .capacity
      let seed ← child 0 initial
      intervalWith Operand.ports (← site) (.fold first last) seed.ports fun _ =>
        (List.range' first (last-first)).foldlM (fun carry i => do
          let localEnv ← liftM (bindPattern env written.carryPattern carry)
          let actuals := {frame.actuals with naturals := (written.parts.index.text,i) :: frame.actuals.naturals}
          next {frame with iterations := frame.iterations ++ [i],actuals} (path ++ [1]) localEnv body) seed
    | .selection _ parsed _ =>
      let c ← lookupOperand env parsed.selector
      let t ← lookupOperand env parsed.target
      coherent d (← site) parsed c t
    | .selectionExpression _ parsed _ selector target =>
      let c ← child 0 selector
      let t ← child 1 target
      coherent d (← site) parsed c t
    | _ => throw .unsupported)

private def root {s} (d : SourceJudgment.Derivation s) : ReadM Ports := do
  let graph := d.input.value.artifact
  let p ← program d graph.root
  require (p.inputs.isEmpty && p.classicalInputs.isEmpty && p.outputs.isEmpty &&
    p.effect == .observe && graph.rootInterface.isNone)
  let entry ← definition d s.entry
  let result ← visit d 96 {declaration := s.entry} [] [] entry.tree
  require (result.ports == p.classicalOutputs.map Port.classical && result.ports.length == 1)
  let st ← get
  require (st.cursor.pending.isEmpty && st.programs.eraseDups.length == graph.programs.size &&
    st.entries.eraseDups.length == graph.entries.size)
  return result.ports

/-- The public request budget has already paid for native validation, the
original catalogue and its duties. No cap is inferred from a proposed trace. -/
def read {s} (d : SourceJudgment.Derivation s) : Except Failure (List Event) := do
  let graph := d.input.value.artifact
  if graph.programs.size > 64 || graph.entries.size > 64 then throw .capacity
  let some p := graph.programs[graph.root]? | throw .invalid
  let initial : State := {cursor := ⟨⟨graph.root,[]⟩,0,p.operations⟩,remaining := min 512 (d.left / 4096)}
  let (_,st) ← (root d).run initial
  return st.events.toList

end QleisliKernel.Protocol.StructuralLowering
