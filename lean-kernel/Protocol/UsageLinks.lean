import Protocol.UsageTrace
import QleisliKernel.SourceTypes.SourceProviders

/-! Per-application evidence. Event numbers index the exact structural
trace. The named provider and both of its actual circuit programs are kept
separate from the original formal's conditional access requirements.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.SourceUsage
open SourceTypes SourceEffectClosure SourceProviders StructuralLowering
open Semantics.SymbolicBasis

structure Bound where
  declaration : DefId
  declared : Option Semantics.Raw.Effect
  principal : Semantics.Raw.Effect
  deriving BEq, DecidableEq, Repr

structure Provider where
  mode : SourceRuntimeTransformSyntax.Access
  formal : Option Parameter
  demand : Nat
  supplier : Nat
  implementation : Implementation
  programs : Option (Nat × Nat × Nat)
  deriving BEq, DecidableEq, Repr

structure Instance where
  event : Nat
  caller : Bound
  callee : Option Bound
  effect : Semantics.Raw.Effect
  inputs : List Owner
  outputs : List Owner
  provider : Option Provider
  phaseEighths : Option Nat
  deriving BEq, DecidableEq, Repr

/-- A premise for subsequent preservation work. Clean release must hold on
every input. Dirty return must preserve arbitrary correlations with a
reference. Neither conclusion is derived from this record. -/
inductive Restoration where
  | clean (event input output scratchWire : Nat)
  | dirty (event input scratch output returned : Nat)
  deriving BEq, DecidableEq, Repr

inductive Row where
  | bound (original : Bound)
  | usage (action : SourceOwners.Event)
  | demand (request : Demand)
  | occurrence (active : Instance)
  | restoration (premise : Restoration)
  deriving BEq, DecidableEq, Repr

private def target : Kind → Option DefId
  | .invoke id _ | .provider _ id .. | .transformed _ _ id .. | .inversePhase id => some id
  | .arm _ id .. => id
  | _ => none

/-- A nested application can have the same formal and supplier. Only the
exact outer call's start identifies its corresponding substitution. -/
def beginsAt (site : Site) (occurrence : Occurrence) : Bool :=
  occurrence.declaration == site.frame.declaration &&
    occurrence.tokens.head?.any (·.span.startByte == site.span.startByte)

private def required : SourceRuntimeTransformSyntax.Access → OperationPaths.Paths
  | .forward => ⟨true,false,false⟩
  | .adjoint => ⟨false,true,false⟩
  | .controlled => ⟨false,false,true⟩

/-- A fold prepends one lexical Nat binding and appends one iteration
coordinate. The enclosing invocation binds only the original static
arguments. Check the paired coordinates before comparing those arguments. -/
private def callActuals (frame : Frame) : Except LinkFailure Actuals := do
  let count := frame.iterations.length
  let names := frame.actuals.naturals
  if (names.take count).map Prod.snd != frame.iterations.reverse then throw .provider
  return {frame.actuals with naturals := names.drop count}

private def provider (events : List Event) (ds : List Demand) (site : Site)
    (caller : Judgment.Signature) (id : DefId) (mode : SourceRuntimeTransformSyntax.Access)
    (name : Option String) (programs : Option (Nat × Nat × Nat)) : Except LinkFailure Provider := do
  let needed := required mode
  let frame := site.frame
  let indexed := ds.zipIdx
  match name with
  | none =>
    let some (d,i) := indexed.find? (fun (d,_) =>
      d.body == frame.declaration && beginsAt site d.origin && d.kind == .runtimeTransform &&
        d.requiredAtLeaf == needed) | throw .provider
    let .named impl := d.route | throw .provider
    if impl.provider != id then throw .provider
    return ⟨mode,none,i,i,impl,programs⟩
  | some formal =>
    let some f := caller.formals.find? (·.name == formal) | throw .provider
    let key : Parameter := ⟨frame.declaration.1,frame.declaration.2,f.ordinal⟩
    if frame.actuals.providers.lookup formal != some id then throw .provider
    let some parent := frame.caller.bind (events[·]?) | throw .provider
    if parent.kind != .invoke frame.declaration (← callActuals frame) then throw .provider
    let some (_,i) := indexed.find? (fun (d,_) =>
      d.body == frame.declaration && d.kind == .application && d.requiredAtLeaf == needed &&
        beginsAt site d.origin &&
        d.route == .formal key (premises caller formal)) | throw .provider
    let some (d,j) := indexed.find? (fun (d,_) =>
      d.body == parent.site.frame.declaration && d.kind == .formalAccess key &&
        d.bindings.any (fun b => b.formal == key && b.application.any (beginsAt parent.site)) &&
        covers d.requested needed) | throw .provider
    let .named impl := d.route | throw .provider
    if impl.provider != id then throw .provider
    return ⟨mode,some key,i,j,impl,programs⟩

private def authority (events : List Event) (ds : List Demand) (event : Event)
    (caller : Judgment.Signature) : Except LinkFailure (Option Provider) := do
  let resolve := provider events ds event.site caller
  match event.kind with
  | .provider f id index impl spec =>
    return some (← resolve id .forward (some f) (some (index,impl,spec)))
  | .transformed mode f id index impl spec =>
    return some (← resolve id mode f (some (index,impl,spec)))
  | .inversePhase id =>
    let result ← resolve id .adjoint none none
    if result.implementation.recipe != .phaseEighth then throw .provider
    return some result
  | .arm _ callee .. =>
    let some (d,i) := ds.zipIdx.find? (fun (d,_) =>
      d.kind == .selectionControl && beginsAt event.site d.origin) | throw .provider
    match d.route,callee with
    | .hadamard,none => return none
    | .named impl,some id =>
      if impl.provider != id || impl.recipe != .identity then throw .provider
      return some ⟨.controlled,none,i,i,impl,none⟩
    | _,_ => throw .provider
  | _ => return none

private def phase (kind : Kind) (route : Option Provider) : Option Nat :=
  match kind with
  | .primitive "global_phase_eighth" | .access "global_phase_eighth" .. => some 1
  | _ => route.bind fun p =>
    if p.implementation.recipe == .phaseEighth then some (if p.mode == .adjoint then 7 else 1) else none

private def pending (index : Nat) (event : Event) (operations : List Semantics.Observation.Op) :
    Except LinkFailure (List Row) := do
  match event.kind,operations with
  | .workspace false,[.pure (.certifiedCompute a b [scratch] ..)] =>
    return [.restoration (.clean index a b scratch)]
  | .workspace true,[.pure (.join a s _),.pure (.applyUnitary ..),.pure (.split _ b t _)] =>
    return [.restoration (.dirty index a s b t)]
  | .workspace ..,_ => throw .interval
  | _,_ => return []

def link {s} (d : SourceJudgment.Derivation s) (events : List Event) (trace : SourceOwners.Trace)
    (ds : List Demand) (event : Event) (index : Nat) : Except LinkFailure (List Row) := do
  let declaration := event.site.frame.declaration
  let some caller := signature d.rows declaration | throw .interval
  let operations ← interval d event
  let effect ← observed 65 operations
  if !SourceEffect.permits (some caller.inferred) effect then throw .effect
  let callee ← (target event.kind).mapM fun id => do
    let some b := signature d.rows id | throw .provider
    if !SourceEffect.permits (some b.inferred) effect then throw .effect
    pure (id,b)
  let (incoming,outgoing) ← owners trace events event (callee.map Prod.snd)
  let route ← authority events ds event caller
  let bound := callee.map fun (id,b) => Bound.mk id b.declared b.inferred
  let active : Instance := ⟨index,⟨declaration,caller.declared,caller.inferred⟩,bound,effect,
    incoming,outgoing,route,phase event.kind route⟩
  return Row.occurrence active :: (← pending index event operations)

end QleisliKernel.Protocol.SourceUsage
