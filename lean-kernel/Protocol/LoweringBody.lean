import Protocol.LoweringTrace

/-! Constructor-wise consumption of checked finite programs. No operation is
generated. A body succeeds only at the end of the original instruction block.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.StructuralLowering
open SourceTypes SourceEffectClosure GenericTypeTrace

abbrev Visitor := Frame → List Nat → Environment → {ts : List LocatedToken} →
  SourceSyntax.Tree ts → ReadM Ports

private def block (stream : Stream) (read : ReadM Ports) : ReadM Ports := do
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
    (id : DefId) (caller index : Nat) : ReadM Unit := do
  let body ← definition d id
  let p ← program d index
  let [input] := p.inputs | throw .invalid
  require (input.bits == 1 && p.classicalInputs.isEmpty && p.classicalOutputs.isEmpty && p.effect == .unitary)
  let env ← parameters body [[.quantum input.token]]
  let result ← block ⟨⟨index,[]⟩,0,p.operations⟩
    (next {declaration := id, caller := some caller} [] env body.tree)
  require (result == p.outputs.map Port.quantum && result.length == 1)

/-- Both roles refer to the original provider in this fragment. Even if
its declaration is shared, replay both programs at every actual use. -/
private def applied {s} (d : SourceJudgment.Derivation s) (next : Visitor)
    (site : Site) (formal : String) (id : DefId) (args : List Ports) : ReadM Ports := do
  let [[.quantum input]] := args | throw .unsupported
  let cursor := (← get).cursor
  let .pure (.applyUnitary _ _ [⟨[],.contract [0] index false⟩]) :: _ := cursor.pending | throw .invalid
  let some entry := d.input.value.artifact.entries[index]? | throw .invalid
  let .circuit target := entry.target | throw .unsupported
  let name := id.1 ++ "::" ++ id.2
  require (entry.implementationName == name && entry.specificationName == name && entry.signature == [.bit])
  interval site (.provider formal id index entry.implementation target) args.flatten fun caller => do
    let .pure (.applyUnitary a b _) ← instruction | throw .invalid
    require (input == a)
    modify fun st => {st with entries := index :: st.entries}
    let before := (← get).events.size
    providerBody d next id caller entry.implementation
    providerBody d next id caller target
    let visited := (← get).events.toList.drop before
    let owners := id.1 :: visited.map (·.site.frame.declaration.1)
    let sourceRows := s.sources.toList.zipIdx.filterMap fun (row,i) =>
      if owners.contains row.1 then some i else none
    require (entry.sources == sourceRows)
    return [.quantum b]

private def call {s} (d : SourceJudgment.Derivation s) (next : Visitor) (site : Site)
    (written : List LocatedToken) (args : List Ports) : ReadM Ports := do
  let frame := site.frame
  if let some (target,actuals) ← named d frame.declaration written then
    let body ← definition d target
    let env ← parameters body args
    return ← interval site (.invoke target actuals) args.flatten fun caller =>
      next ⟨target,some caller,actuals,[]⟩ [] env body.tree
  let [name] := written.map (·.text) | throw .unsupported
  if let some provider := frame.actuals.providers.lookup name then
    let body ← definition d frame.declaration
    let some f := body.definition.original.header.formals.find? (·.name == name) | throw .invalid
    let key : Semantics.SymbolicBasis.Parameter := ⟨body.owner,body.name,f.ordinal⟩
    require (d.rows.contains (.applicable body.id body.id site.span.startByte .application (.formal key)))
    return ← applied d next site name provider args
  interval site (.primitive name) args.flatten fun _ => literal name args

private def lookupOperand (env : Environment) (tokens : List LocatedToken) : ReadM Ports := do
  let .ok term := QuantumMoves.parse 65 (tokens.map (·.text)) | throw .unsupported
  moved env term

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
      require ((← moved env term) == [.quantum 0])
      pure count
    | none => do
      if a.operation.map (·.text) != ["h"] then throw .unsupported
      require (steps[count]? == some ⟨[⟨0,one⟩],.hadamard 1⟩)
      pure (count+1)
  let _ ← interval child (.arm one (resolved.map Prod.fst) count stop) [] fun _ => pure []
  return stop

private def coherent {s} (d : SourceJudgment.Derivation s) (site : Site)
    (p : QuantumMatch.Parsed) (selector target : Ports) : ReadM Ports := do
  let [.quantum c] := selector | throw .unsupported
  let [.quantum t] := target | throw .unsupported
  let [zero,one] := p.arms | throw .unsupported
  interval site (.coherent p.keyword.text) (selector ++ target) fun caller => do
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

private def branches (site : Site) (condition : Ports) (yes no : ReadM Ports) : ReadM Ports := do
  let [.classical id] := condition | throw .invalid
  interval site .conditional condition fun _ => do
    let parent := (← get).cursor
    let .branch c thenOps elseOps quantum classical ← instruction | throw .invalid
    require (id == c)
    let sub := fun choice ops =>
      ({block := {parent.block with branches := parent.block.branches ++ [(parent.offset,choice)]},
        pending := ops} : Stream)
    let left ← block (sub true thenOps) yes
    let right ← block (sub false elseOps) no
    match left,right,quantum,classical with
    | [.quantum a],[.quantum b],[phi],[] =>
      require (phi.thenToken == a && phi.elseToken == b)
      return [.quantum phi.output]
    | [.classical a],[.classical b],[],[phi] =>
      require (phi.thenId == a && phi.elseId == b)
      return [.classical phi.output]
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
    | .empty .. => return []
    | .move _ term _ => moved env term
    | .group _ args => return (← children args.trees).flatten
    | .binding written value rest =>
      let rhs ← child 0 value
      let .ok pattern := QuantumMoves.parsePattern 65 (written.statement.pattern.map (·.text)) | throw .unsupported
      let localEnv ← bindPattern env pattern rhs
      next frame (path ++ [1]) localEnv rest
    | .sequence _ first rest =>
      require (← child 0 first).isEmpty
      child 1 rest
    | .literal _ value _ =>
      interval (← site) (.primitive "bit") [] fun _ => do
        let .constant actual out ← instruction | throw .invalid
        require (value == actual)
        return [.classical out]
    | .basis written input body =>
      let [.quantum q] ← child 0 input | throw .unsupported
      let .literal _ value _ := body | throw .unsupported
      if written.parts.pattern.map (·.text) != ["_"] then throw .unsupported
      interval (← site) (.primitive "basis") [.quantum q] fun _ => do
        let .pure (.liftBasis a b [_] [v]) ← instruction | throw .invalid
        require (a == q && v == (if value then 1 else 0))
        return [.quantum b]
    | .call parsed args =>
      let values ← children args.trees
      call d next (← site) parsed.call.callee values
    | .conditional _ predicate yes no =>
      let c ← child 0 predicate
      branches (← site) c (child 1 yes) (child 2 no)
    | .staticConditional written yes no =>
      let some selected := written.predicate.evaluate 65 (naturalNames frame) (fun _ _ => none)
        | throw .unsupported
      interval (← site) (.staticChoice selected) [] fun _ =>
        if selected then child 0 yes else child 1 no
    | .staticFold written initial body =>
      let first ← bound frame written.start
      let last ← bound frame written.stop
      if last < first || last-first > 64 then throw .capacity
      let seed ← child 0 initial
      interval (← site) (.fold first last) seed fun _ =>
        (List.range' first (last-first)).foldlM (fun carry i => do
          let localEnv ← bindPattern env written.carryPattern carry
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
  require (result == p.classicalOutputs.map Port.classical && result.length == 1)
  let st ← get
  require (st.cursor.pending.isEmpty && st.programs.eraseDups.length == graph.programs.size &&
    st.entries.eraseDups.length == graph.entries.size)
  return result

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
