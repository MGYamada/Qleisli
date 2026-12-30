import Protocol.MeaningMatrix

/-! Bind each original named Meaning to the source supplying its operation.
Read the implementation, specification and use sites independently. A closed
but inactive supply still has to establish its source equation.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.SourceContracts
open SourceTypes SourceProviders SourceEffectClosure SourceUsage StructuralLowering
open Semantics.Finite Semantics.SourceMeaning
open Semantics.Observation (Program)

structure Premise where
  demand : Nat
  formal : Semantics.SymbolicBasis.Parameter
  name : DefId
  reference : Implementation
  supplier : Option Implementation
  deriving BEq, DecidableEq, Repr

def formalKind (rows : List Judgment.Row) (key : Semantics.SymbolicBasis.Parameter) :
    Except Failure StaticHeaders.Kind := do
  let some decl := signature rows (key.moduleName,key.declarationName) | throw .binding
  let some p := decl.formals.find? (·.ordinal == key.ordinal) | throw .binding
  return p.kind

private def premise {s} (d : SourceJudgment.Derivation s) (i : Nat) (demand : Demand)
    (duty : GenericOperation.Duty s.sources) : Except Failure (Option Premise) := do
  let .meaning request := duty.requirement | return none
  let .formalMeaning formal := demand.kind | throw .unsupported
  let .operation ["Bit",",",label] ← formalKind d.rows formal | throw .binding
  let some (name,provider,_) := Judgment.directMeaning request.meaning.graph | throw .unsupported
  if name != (formal.moduleName,label) then throw .binding
  let .ok ref := implementation d.catalogue d.rows 65 name.1 provider | throw .unsupported
  if ref.basis != [.fixed .bit] then throw .binding
  let supplied ← match demand.route with
    | .formal key _ => do
      if key != formal then throw .binding
      pure none
    | .named actual => do
      if actual.basis != ref.basis then throw .binding
      let meaning := fun recipe => (Operation.unary .bit recipe false).contract.logical
      if meaning actual.recipe != meaning ref.recipe then throw .equation
      pure (some actual)
    | .hadamard => throw .unsupported
  return some ⟨i,formal,name,ref,supplied⟩

def obligations {s} (d : SourceJudgment.Derivation s) (supplies : List Demand) :
    Except Failure (List Premise) := do
  let duties := d.catalogue.duties
  if supplies.length != duties.length then throw .binding
  return (← (supplies.zip duties).zipIdx.mapM fun ((demand,duty),i) =>
    premise d i demand duty).filterMap id

/-- A Meaning belongs to this formal at this exact application. A second
call of the same generic function must not donate its supplier. -/
private def required (rows : List Judgment.Row) (demands : List Demand) (premises : List Premise)
    (p : Provider) : Except Failure (Option Premise) := do
  let some key := p.formal | return none
  let kind ← formalKind rows key
  if kind == .operation ["Bit"] then return none
  let .operation ["Bit",",",_] := kind | throw .unsupported
  let some supplier := demands[p.supplier]? | throw .binding
  let [claim] := premises.filter (fun claim =>
    claim.formal == key && claim.supplier == some p.implementation &&
    demands[claim.demand]?.any (fun d =>
      d.body == supplier.body && !d.bindings.isEmpty && d.bindings == supplier.bindings))
    | throw .binding
  return some claim

inductive Role where
  | implementation (program : Nat)
  | specification (program : Nat)
  | application
  deriving BEq, DecidableEq, Repr

structure Subject where
  active : Instance
  site : Site
  role : Role
  premise : Option Premise
  operation : Operation
  deriving BEq, DecidableEq, Repr

structure Task where
  subject : Subject
  program : Program

def dependencies {s} : SourceJudgment.Input s → List Dependency
  | .caller _ original => original.value.result.root.dependencies
  | .ordinary _ ordinary => ordinary.decision.value.result.root.dependencies
  | .workspace _ workspace => workspace.decision.value.2.checked.root.dependencies

/-- Port relabelling is local. Retain the original ordered tokens, actual
branch interval and actual output order. A Unit port has zero wires. -/
private def intervalTask {s} (d : SourceJudgment.Derivation s) (event : Event)
    (active : Instance) (op : Operation) (claim : Option Premise) : Except Failure Task := do
  if (← active.inputs.mapM fun a => space a.basis) != op.ports ||
      (← active.outputs.mapM fun a => space a.basis) != op.ports then throw .binding
  let ports := (active.inputs.zip op.axes).map fun (arg,axes) =>
    Semantics.Raw.Port.mk arg.token axes axes.length
  let .ok ops := SourceUsage.interval d event | throw .binding
  return ⟨⟨active,event.site,.application,claim,op⟩,
    ⟨ports,[],ops,active.outputs.map (·.token),[],.unitary⟩⟩

private def providerTasks {s} (d : SourceJudgment.Derivation s) (demands : List Demand)
    (premises : List Premise) (event : Event) (active : Instance) : Except Failure (List Task) := do
  let some p := active.provider | throw .binding
  let claim ← required d.rows demands premises p
  let target ← space p.implementation.basis
  let recipe := (claim.map (·.reference.recipe)).getD p.implementation.recipe
  let base := Operation.unary target recipe false
  let applied := match p.mode with
    | .forward => base
    | .controlled => Operation.controlled target recipe
    | .adjoint => Operation.unary target recipe true
  let step ← intervalTask d event active applied claim
  let some (index,impl,spec) := p.programs | do
    let .inversePhase _ := event.kind | throw .binding
    return [step]
  let graph := d.input.value.artifact
  let some original := graph.entries[index]? | throw .binding
  let .circuit expected := original.target | throw .unsupported
  let name := p.implementation.provider.1 ++ "::" ++ p.implementation.provider.2
  if original.implementationName != name || original.specificationName != name ||
      original.signature != base.basis || original.implementation != impl || expected != spec then
    throw .binding
  let some dep := (dependencies d.input)[index]? | throw .binding
  if dep.signature != base.basis || dep.meaning != base.contract.logical then throw .equation
  let some actual := graph.programs[impl]? | throw .binding
  let some requested := graph.programs[spec]? | throw .binding
  return [⟨⟨active,event.site,.implementation impl,claim,base⟩,actual⟩,
          ⟨⟨active,event.site,.specification spec,claim,base⟩,requested⟩,step]

private def arms (events : List Event) (caller : Nat) : Except Failure (Recipe × Recipe) := do
  let children := events.filter (fun e => e.site.frame.caller == some caller)
  let [first,second] := children | throw .binding
  let .arm false a .. := first.kind | throw .binding
  let .arm true b .. := second.kind | throw .binding
  -- Stage 4 read both original arms. Only a named identity can emit no
  -- steps. An unresolved name here is exactly the primitive Hadamard.
  let readArm := fun (name : Option DefId) => if name.isSome then Recipe.identity else .hadamard
  return (readArm a,readArm b)

private def tasks {s} (d : SourceJudgment.Derivation s) (events : List Event) (ds : List Demand)
    (premises : List Premise) (active : Instance) : Except Failure (List Task) := do
  let some event := events[active.event]? | throw .binding
  let literal := fun op => (intervalTask d event active op none).map List.singleton
  match event.kind with
  | .provider .. | .transformed .. | .inversePhase _ => providerTasks d ds premises event active
  | .primitive "h" | .access "h" .. => literal (.unary .bit .hadamard false)
  | .primitive "global_phase_eighth" | .access "global_phase_eighth" .. =>
    let [input] := active.inputs | throw .binding
    literal (.unary (← space input.basis) .phaseEighth false)
  | .primitive "cnot" => literal .cnot
  | .coherent _ =>
    let [_,input] := active.inputs | throw .binding
    let (a,b) ← arms events active.event
    literal (.select (← space input.basis) a b)
  | .workspace _ | .workspaceUse _ => throw .unsupported
  | .primitive "unit" | .primitive "finish" | .primitive "basis" | .primitive "bit"
  | .primitive "join" | .primitive "split" | .primitive "discard" | .primitive "measure_z"
  | .invoke .. | .conditional | .staticChoice .. | .fold .. | .arm .. => return []
  | _ => throw .unsupported

structure Plan where
  premises : List Premise
  tasks : List Task

def taskBudget := 32768

def plan {s e} (c : SourceUsage.Checked s e) : Except Failure Plan := do
  let d := c.lowering.original.derivation
  -- Reserve even the unused portion of the stage 5 ownership allowance.
  let prior := SourceUsage.reserve d e.lowering.events + 2048 * 4096
  let count := c.trace.demands.countP (fun d => d.kind matches .formalMeaning _)
  if count > 64 || prior + count * taskBudget > d.left then throw .capacity
  let premises ← obligations d c.trace.demands
  if premises.length != count then throw .binding
  let active := c.trace.rows.filterMap fun
    | .occurrence a => some a
    | _ => none
  let work ← active.mapM (tasks d e.lowering.events c.trace.demands premises)
  let checks := work.flatten
  if checks.length > 128 || prior + (checks.length + count) * taskBudget > d.left then throw .capacity
  return ⟨premises,checks⟩

end QleisliKernel.Protocol.SourceContracts
