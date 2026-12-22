import QleisliKernel.SourceTypes.SourceOwners

/-! Catalogue-wide ownership and temporary access. Check every original
body before selecting an active specialization. All paths refer to the
same expression children as the source-judgment rows.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes.SourceOwners
open SourceEffectClosure GenericValues

private def moves (decl : DefId) (path : List Nat) (term : QuantumMoves.Term) :
    CheckM Value := do
  let parts ← term.mapM fun
    | .name name => use decl path name
    | .tuple count => pure [GenericValues.Atom.tuple count]
    | .wildcard => throw .ownership
  return parts.flatten

private def operand (decl : DefId) (path : List Nat) (tokens : List LocatedToken) :
    CheckM Value := do
  let .ok term := QuantumMoves.parse 65 (tokens.map (·.text)) | throw .invalid
  moves decl path term

/-- This fragment has atomic single-owner primitive calls. No ordinary
argument or callback can retain the suspended owner. In particular a
Hadamard has no control-sector preservation rule. -/
private def access {tokens} (rows : List Judgment.Row) (decl : DefId) (path : List Nat)
    (call : AccessSyntax.CheckedAccessCall tokens) : CheckM Value := do
  let [⟨_,arg⟩] := call.arguments | throw .unsupported
  let .whole := arg.selection | throw .unsupported
  let owner := arg.owner.text
  let control := arg.role == .ctrl
  let scope := (← get).scope
  let some cell := scope.live.find? (·.name == owner) | throw .ownership
  let [.owner _] := cell.value | throw .access
  let tokens := call.parsed.call.callee
  let [name] := tokens.map (·.text) | throw .unsupported
  if call.hasOrdinary || (callee rows decl tokens).isSome ||
      (← signature rows decl).formals.any (·.name == name) then throw .unsupported
  if scope.loans.contains (owner,true) && !control then throw .access
  if name != "global_phase_eighth" && (name != "h" || control) then throw .access
  record decl path cell (.suspend control)
  record decl path cell (.resume control)
  return ordinaryUnit

private def alternatives (arms : List (CheckM Value)) : CheckM Value := do
  let first :: rest := arms | throw .invalid
  let before := (← get).scope
  let value ← first
  let mut summary := (← get).scope
  for arm in rest do
    replace before
    let _ ← arm
    let .ok combined := merge before summary (← get).scope | throw .ownership
    summary := combined
  let .ok outer := merge before summary summary | throw .ownership
  replace outer
  return value

/-- No quantum capture crosses a carry or basis binder. An enclosing
affine value cannot be moved repeatedly. Unknown bounds are conservative. -/
private def ordinaryScope (before : Scope) : Scope :=
  {names := before.live.filter fun cell => !hasOwner cell.value}

private def captured (before after : Scope) : List Key :=
  (before.live.map key).filter after.spent.contains

private def visit (rows : List Judgment.Row) (decl : DefId) :
    Nat → List Nat → {tokens : List LocatedToken} → SourceSyntax.Tree tokens → CheckM Value :=
  Nat.rec (fun _ {_} _ => throw .capacity) (fun _ next path {_} tree => do
    spend
    let child := fun (i : Nat) {ts : List LocatedToken} (t : SourceSyntax.Tree ts) =>
      next (path ++ [i]) t
    let children := fun (trees : List (Sigma SourceSyntax.Tree)) =>
      trees.zipIdx.mapM fun pair => child pair.2 pair.1.2
    let readNode : CheckM Value := do
      match tree with
      | .empty .. => return ordinaryUnit
      | .literal .. => return ordinaryBit
      | .move _ term _ => moves decl path term
      | .projection written receiver =>
        if let some (name,fields) := place 65 tree then
          use decl path name fields
        else
          -- A call or constructor consumes its operands even when the
          -- selected result field is copyable. Retain its occurrence.
          field (← child 0 receiver) written.member.text
      | .record written fields =>
        let _ ← children fields.trees
        liftM (nominal rows decl written.typeTokens)
      | .variant written => liftM (nominal rows decl written.typeTokens)
      | .group written trees =>
        let values ← children trees.trees
        if values.isEmpty then return ordinaryUnit
        if values.length == 1 && (written.group.arguments.head?.bind (·.followingComma)).isNone then
          return values.flatten
        return .tuple values.length :: values.flatten
      | .call parsed args =>
        liftM (application rows decl parsed.call.callee (← children args.trees))
      | .exclusive call _ => access rows decl path call
      | .binding written value rest =>
        let rhs ← child 0 value
        introduce decl path (written.statement.pattern.map (·.text)) rhs
          (written.statement.keyword.span.startByte+1)
        child 1 rest
      | .sequence _ first rest =>
        if hasOwner (← child 0 first) then throw .ownership
        child 1 rest
      | .conditional _ condition yes no =>
        let _ ← child 0 condition
        alternatives [child 1 yes,child 2 no]
      | .matching _ selected arms =>
        let _ ← child 0 selected
        alternatives (arms.trees.zipIdx.map fun pair => child (pair.2+1) pair.1.2)
      | .staticConditional _ yes no => alternatives [child 0 yes,child 1 no]
      | .staticFold written initial body =>
        let seed ← child 0 initial
        let before := (← get).scope
        replace (ordinaryScope before)
        introduce decl path (written.parts.pattern.map (·.text)) seed
          (written.parts.carry.span.startByte+1)
        let _ ← child 1 body
        let after := (← get).scope
        if !after.quantum.isEmpty then throw .ownership
        let used := captured before after
        replace before
        if !used.isEmpty then
          let eval := Semantics.SourceNatural.evaluate 65 (fun _ => none) (fun _ _ => none)
          let some first := eval written.start | throw .unsupported
          let some last := eval written.stop | throw .unsupported
          if last > first+1 then throw .ownership
          if first < last then replace {before with spent := used ++ before.spent}
        return seed
      | .basis written input body =>
        let [.owner code] ← child 0 input | throw .ownership
        let .ok labels := ordinaryValue code | throw .invalid
        let before := (← get).scope
        replace (ordinaryScope before)
        introduce decl path (written.parts.pattern.map (·.text)) labels
          (written.parts.keyword.span.startByte+1)
        let result ← child 1 body
        if !(captured before (← get).scope).isEmpty || hasOwner result then throw .ownership
        replace before
        let output := result.flatMap fun
          | .ordinary c => c
          | .tuple n => [.fixed (if n == 2 then .pair else .tuple n)]
          | .owner _ => []
        return [.owner output]
      | .selection _ parsed _ =>
        let control ← operand decl (path ++ [0]) parsed.selector
        let target ← operand decl (path ++ [1]) parsed.target
        return .tuple 2 :: control ++ target
      | .selectionExpression _ _ _ control target =>
        let c ← child 0 control
        let t ← child 1 target
        return .tuple 2 :: c ++ t
      | .workspace written data dirty body =>
        let q ← child 0 data
        let scratch ← dirty.trees.mapM fun t => child 1 t.2
        let p := written.parts
        if scratch != (if p.dirty.isSome then [quantumBit] else []) then throw .ownership
        let outer := (← get).scope
        replace {}
        introduce decl path [p.dataBinder.text] q (p.dataBinder.span.startByte+1)
        introduce decl path [p.scratchBinder.text] quantumBit (p.scratchBinder.span.startByte+1)
        let pair := .tuple 2 :: q ++ quantumBit
        let used ← child 2 body
        if used != pair || !(← get).scope.quantum.isEmpty then throw .ownership
        replace outer
        return if p.dirty.isSome then pair else q
      | _ => throw .unsupported
    let value ← readNode
    modify fun state => {state with shapes := state.shapes.push ⟨decl,path,value⟩}
    return value)

private def body {sources} (rows : List Judgment.Row)
    (b : GenericTypeTrace.BodyRecord sources) : CheckM Unit := do
  let defn := b.definition
  let .ok patterns := ParameterPatterns.read defn.original.envelope | throw .invalid
  let .ok names := GenericValues.seed patterns defn.parameters | throw .ownership
  let loans := match defn.declared with
    | none => []
    | some params => params.parameters.filterMap fun parameter => match parameter.2 with
      | .ordinary _ => none
      | .access written => some (written.owner.text,written.role == .ctrl)
  replace {names,loans}
  for cell in names.reverse do record b.id [] cell .introduce
  let result ← visit rows b.id 65 [] b.tree
  if hasOwner result != hasOwner defn.result then throw .ownership
  let remaining := (← get).scope.quantum
  let returns := names.filter fun c => loans.any (·.1 == c.name)
  if remaining != returns then throw .ownership

def read {sources} (catalogue : GenericCatalogue.Checked sources)
    (rows : List Judgment.Row) (fuel : Nat) : Except Failure Trace := do
  let (_,state) ← (catalogue.records.forM (body rows)).run {left := min 2048 fuel}
  return ⟨state.events.toList,state.shapes.toList⟩

end QleisliKernel.SourceTypes.SourceOwners
