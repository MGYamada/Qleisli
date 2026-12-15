import QleisliKernel.SourceTypes.SourceRuntimeContext
import QleisliKernel.SourceTypes.SourceRuntimeNominalValue
import QleisliKernel.SourceTypes.SourceRecursion
import QleisliKernel.SourceTypes.SourceCallStack

/-! Complete typed mixed-runtime traversal for the shared source syntax.
Ordinary copying, explicit owner discharge and allocation remain visible across
calls and qmatch surroundings. Every body is inferred before checking its effect
assertion. Source metadata alone grants neither arm equations nor execution.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes.SourceRuntimeTrace
open QleisliKernel QleisliKernel.SourceTypes
open SourceRuntimeValues SourceRuntimeContext SourceRuntimeContext.RuntimeCalleeTrace

abbrev Traced {sources owner name} (signature : Signature sources owner name) :=
  EvaluatedWithTrace signature

private def adapt {α : Type} (action : Except String α) : Finite.WorkM α :=
  Finite.lift (action.mapError fun _ => .request)

private def environmentCells (environment : Environment) : Nat :=
  (environment.map fun cell => cell.name.utf8ByteSize+valueFields cell.value+2).sum

/-- Original syntax/type setup for one exact checked signature. This retains
only the successful original parser/type-reader evidence, never a closed body
outcome or native result. Instantiation, catalogue and supplier context are
fixed by the signature index and the actual readWithTree witness. -/
structure OriginalSetup {sources owner name} (signature : Signature sources owner name) where
  tree : SourceSyntax.Tree signature.original.occurrence.body
  parsed : SourceSyntax.read (signature.original.occurrence.body.length+1) 0 true
    signature.original.occurrence.body = .ok tree
  reachable : Option (RuntimeGenericAnalysis.Reachable sources)
  generic : RuntimeGenericAnalysis.Checked signature.original
  genericRead : ∃ before after,
    (RuntimeGenericAnalysis.readParsed signature.instantiation tree parsed signature.operations.catalogue reachable).run before =
      (.ok generic,after)

private abbrev OriginalTree {sources owner name} (original : OrdinarySignature.Original sources owner name) :=
  {tree : SourceSyntax.Tree original.occurrence.body //
    SourceSyntax.read (original.occurrence.body.length+1) 0 true original.occurrence.body = .ok tree}

private def retainedOriginalTree {sources owner name} (original : OrdinarySignature.Original sources owner name)
    (reachable : Option (RuntimeGenericAnalysis.Reachable sources)) :
    Finite.WorkM (Option (OriginalTree original)) := do
  if let some scope := reachable then
    if let some entry ← scope.find owner name then
      return some (GenericCatalogue.parsedTree entry.body entry.sameOwner entry.sameName original
        (scope.parsed entry.body (List.getElem_mem entry.index.isLt)))
  return none

private def readOriginalSetup {sources owner name} (signature : Signature sources owner name)
    (reachable : Option (RuntimeGenericAnalysis.Reachable sources))
    (retained : Option (OriginalTree signature.original)) :
    Finite.WorkM (OriginalSetup signature) := do
  let ⟨tree,parsed⟩ ← match retained with
    | some tree => pure tree
    | none =>
      let tokens := signature.original.occurrence.body
      match parsed : SourceSyntax.read (tokens.length+1) 0 true tokens with
      | .error _ => throw .request
      | .ok tree => pure ⟨tree,by simpa only [tokens] using parsed⟩
  let generic ← NaturalAffine.witness
    (RuntimeGenericAnalysis.readParsed signature.instantiation tree parsed signature.operations.catalogue reachable)
  return ⟨tree,parsed,reachable,generic.val,by with_reducible exact generic.property⟩

def originalSetup {sources owner name signature} (summary : @Summary sources owner name signature) :
    OriginalSetup signature :=
  ⟨summary.tree,summary.parsed,summary.reachable,summary.generic,summary.genericRead⟩

private def callFrame {sources owner name} (signature : Signature sources owner name) : SourceCallStack.Frame :=
  ⟨owner,name,signature.arguments.naturals,!signature.original.parsedHeader.ordinaryOnly⟩

private def outcome {sources caller} (before : Environment) (value : Value) (remaining : Environment)
    (allocated consumed : List Semantics.SourceOwners.Owner) (nextOrdinal : Nat)
    (events : Events sources caller) (rows : List (String × String) := []) :
    Finite.WorkM (Outcome sources caller before) := do
  -- Each evaluated child already retained every row of its events. Callers
  -- add only the rows contributed by their own new event or source operation.
  let staticRows ← SourceTrace.retainStaticRows rows
  Finite.exactWork (Exact.charge (16*(environmentCells before+environmentCells remaining+valueFields value+
    events.events.length+1)+
    SourceTrace.Meter.permutationWork (owners before ++ allocated)
      (valueOwners value ++ owners remaining ++ consumed)))
  Finite.guard (value.length ≤ 3*128 && remaining.length ≤ 128) .limit
  if balanced : (owners before ++ allocated).Perm
      (valueOwners value ++ owners remaining ++ consumed) then
    return ⟨value,remaining,allocated,consumed,nextOrdinal,events.events,balanced,staticRows,events.trace⟩
  else throw .request

private def boundNames (pattern : List LocatedToken) : Except String (List String) := do
  let term ← QuantumMoves.parsePattern 65 (pattern.map (·.text))
  return term.filterMap fun atom => match atom with | .name name => some name | _ => none

private def move (tokens : List LocatedToken) (environment : Environment) :
    Except String (Value × Environment) := do
  let [token] := tokens | throw "runtime name expression shape"
  SourceRuntimeValues.take token.text environment

private def readComputedPredicate {sources owner name} (signature : Signature sources owner name)
    (naturals : PhaseApplication.Naturals sources) (scope : List String)
    (reference : SourceComputedSyntax.Reference) (basis : Semantics.FiniteCarrier.Basis)
    (readCallee : {callee calleeName : String} → (target : Signature sources callee calleeName) →
      Finite.WorkM (Summary target)) : Finite.WorkM (ComputedPredicate sources owner scope reference basis) := do
  let candidate ← CallName.read sources owner scope reference.written.callee
  let target ← readTarget signature naturals reference.written candidate
  if classical : target.signature.original.parsedHeader.ordinaryOnly = true then
    if input : target.signature.parameters.map (·.tree) = [Semantics.RuntimeType.ordinary basis] then
      if output : target.signature.result.tree = Semantics.RuntimeType.ordinary [.bit] then
        let canonical ← readCallee target.signature
        if pure : canonical.generic.quantumUse = false then
          Finite.guard (canonical.allocated.isEmpty && canonical.consumed.isEmpty) .request
          return ⟨target,canonical,classical,input,output,pure⟩
        else throw .request
      else throw .request
    else throw .request
  else throw .request

private def readComputedLogical {sources owner name} (signature : Signature sources owner name)
    (naturals : PhaseApplication.Naturals sources) (scope : List String) (basis : Semantics.FiniteCarrier.Basis) :
    (reference : Option SourceComputedSyntax.Reference) →
      Finite.WorkM (ComputedLogical signature naturals scope basis reference)
  | none => pure .protectedScope
  | some reference => do
    let operation ← SourceOperation.readWithInstantiation signature.instantiation naturals.helpers.val
      naturals.environment scope reference.argument.tokens naturals.generic (some basis) (some signature.supply)
    if applicable : operation.graph.root.paths.applicable = true then
      if input : operation.graph.root.input = basis then
        if output : operation.graph.root.output = basis then
          if unitary : operation.graph.root.effect = .unitary then
            return .certified operation applicable input output unitary
          else throw .request
        else throw .request
      else throw .request
    else throw .request

private def sourceModules {sources owner name} (signature : Signature sources owner name) :
    Option (SourceModules.Prepared sources) :=
  signature.operations.catalogue.map (·.modulesContext)

def inlineFrame {parsed : QuantumMatch.Parsed} {index : Fin parsed.arms.length}
    (arm : SourceSyntax.InlineArm parsed index) (target : Semantics.SourceOwners.Owner) : Environment :=
  [⟨arm.targetName,[.owner target],.coherentArmTarget arm.block.opening.span.startByte⟩]

/-- Every child is evaluated once in source argument order. A callee starts
with its own full original body fuel; this evaluator's fuel bounds only its
current original AST. -/
def evalWithReader {sources owner name} (signature : Signature sources owner name)
    (generic : RuntimeGenericAnalysis.Checked signature.original)
    (basis : SourceBasisBindings.Checked signature.instantiation generic.basisObligations)
    (computed : SourceComputedBindings.Checked signature.instantiation generic.computedObligations)
    (readCallee : {callee calleeName : String} → (target : Signature sources callee calleeName) →
      Finite.WorkM (EvaluatedWithTrace target)) : Nat → PhaseApplication.Naturals sources →
    List Semantics.SourceOwners.Owner → List String → Nat → (environment : Environment) →
    {tokens : List LocatedToken} → SourceSyntax.Tree tokens → SourceContext.Context sources owner →
    Finite.WorkM (Outcome sources owner environment × SourceContext.Context sources owner) :=
  Nat.rec (fun _ _ _ _ _ _ _ _ => throw .limit)
    (fun _ recurse naturals held scope nextOrdinal environment tokens tree context => do
      let evaluateChildren (children : List (Sigma SourceSyntax.Tree))
          (startContext : SourceContext.Context sources owner) := children.foldlM
        (fun (values,current,allocated,consumed,ordinal,events,rows,context) child => do
          let holding := held ++ values.flatMap valueOwners
          let (result,context) ← recurse naturals holding scope ordinal current child.2 context
          return (values ++ [result.value],result.remaining,allocated ++ result.allocated,
            consumed ++ result.consumed,result.nextOrdinal,events ++ result.tracedEvents,rows ++ result.staticRows,context))
        (([] : List Value),environment,[],[],nextOrdinal,(Events.empty : Events sources owner),
          ([] : List (String × String)),startContext)
      let evaluateSelection (originalTokens : List LocatedToken) (parsed : QuantumMatch.Parsed)
          (original : QuantumMatch.parse originalTokens = .ok (parsed,[]))
          (selectorTree : SourceSyntax.Tree parsed.selector) (targetTree : SourceSyntax.Tree parsed.target) :
          Finite.WorkM (Outcome sources owner environment × SourceContext.Context sources owner) := do
        let (first,context) ← recurse naturals held scope nextOrdinal environment selectorTree context
        let [.owner selector] := first.value | throw .request
        let (last,context) ← recurse naturals (held ++ [selector]) scope first.nextOrdinal first.remaining targetTree context
        let [.owner target] := last.value | throw .request
        let _ ← QuantumMatch.checkSelector parsed selector.basis
        Finite.guard (selector.ordinal != target.ordinal &&
          QuantumSequence.armsAllowed scope signature.operationNames parsed.arms) .request
        let references := selector :: held ++ owners last.remaining
        let offsets ← (List.finRange parsed.arms.length).mapM fun (index : Fin parsed.arms.length) => do
          let written : QuantumMatch.Arm := parsed.arms[index]
          if written.operation.head?.map (·.text) != some "{" then return ([],[])
          Finite.exactWork (Exact.charge (SourceTrace.Meter.syntaxWork written.operation))
          -- These keywords only decide whether an early traversal is needed.
          -- The arm reader compares both lists with its actual replay.
          if !written.operation.any (fun token => token.text == "basis" || token.text == "with_computed") then
            return ([],[])
          let arm ← adapt (SourceSyntax.readInlineArm parsed index)
          let (result,_) ← recurse naturals references scope last.nextOrdinal (inlineFrame arm target) arm.tree context
          return (result.events.flatMap Event.basisOffsets,result.events.flatMap Event.computedOffsets)
        return (← outcome environment [.tuple 2,.owner selector,.owner target] last.remaining
          (first.allocated ++ last.allocated) (first.consumed ++ last.consumed) last.nextOrdinal
          (first.tracedEvents ++ last.tracedEvents ++ Events.single (.local (.selection
            ⟨originalTokens,parsed,original,selector,target,scope,naturals,held,last.remaining,name,signature,
              generic,basis,computed,last.nextOrdinal,offsets⟩)))
          (first.staticRows ++ last.staticRows ++ naturals.sourceRows),context)
      let executeCall {callTokens : List LocatedToken} (call : CallSyntax.Checked callTokens)
          (callFrame : Environment)
          (readArguments : SourceContext.Context sources owner → Finite.WorkM
            (List Value × Environment × List Semantics.SourceOwners.Owner × List Semantics.SourceOwners.Owner ×
              Nat × Events sources owner × List (String × String) × SourceContext.Context sources owner))
          (access : List AccessSyntax.MarkedSlot := []) :
          Finite.WorkM (Outcome sources owner callFrame × SourceContext.Context sources owner) := do
        if let some written ← adapt (SourceRuntimeTransformSyntax.read call.call.callee) then
          let lookup ← SourceContext.read sources owner context scope written.base.2.callee (sourceModules signature)
          let candidate ← Finite.lift lookup.answer.checked
          -- Classification uses the original resolved name. Primitive and
          -- opaque-formal applications retain their separate unary Op rule.
          if (QuantumSignature.candidateResolution candidate).isSome then
            let bound ← readTargetWithWritten signature naturals written.base.2 candidate (reachable := generic.reachable?)
            let target := bound.target
            let (values,remaining,allocated,consumed,ordinal,events,rows,context) ←
              readArguments lookup.context
            -- The child is checked even when one of the original powers is
            -- zero. No selected-body effect is inferred from the prefix.
            let _ ← SourceRecursion.read generic scope written.base.1 target.signature.original
            let child ← readCallee target.signature
            let forward := child.evaluated.summary
            if visibleUnitary : SourceEffect.visible owner target.resolution.moduleName
                target.signature.original.declaration.isPublic target.signature.original.parsedHeader.effect
                forward.generic.inferredEffect = .unitary then
              let counts ← written.counts.mapM fun argument => do
                let checked ← SourceOperation.readCount signature.instantiation naturals.helpers.val
                  naturals.environment scope argument.tokens naturals.generic
                pure (⟨argument,checked⟩ : TransformCount signature naturals scope)
              if originalCounts : counts.map (·.argument) = written.counts then
                match multiplied : SourceRuntimeTransformPorts.product (counts.map (·.checked.value)) with
                | .error _ => throw .request
                | .ok copies =>
                  if access : (match written.access with
                      | .forward => true
                      | .adjoint => target.signature.operations.actuals.all (fun actual =>
                          actual.2.graph.root.paths.applicable && actual.2.graph.root.paths.adjointable)
                      | .controlled => target.signature.operations.actuals.all (fun actual =>
                          actual.2.graph.root.paths.applicable && actual.2.graph.root.paths.adjointable &&
                            actual.2.graph.root.paths.controllable)) = true then
                    let fields := (values.map valueFields).sum+
                      (target.signature.parameters.map fun part => SourceRuntimeTransformPorts.typeFields part.tree).sum+
                      SourceRuntimeTransformPorts.typeFields target.signature.result.tree
                    Finite.exactWork (Exact.charge (32*(fields+1)))
                    match portsRead : SourceRuntimeTransformPorts.read (target.signature.parameters.map (·.tree))
                        target.signature.result.tree written.access (!written.counts.isEmpty) with
                    | .error _ => throw .request
                    | .ok ports =>
                      match applied : SourceRuntimeTransformPorts.apply ports written.access values ordinal with
                      | .error _ => throw .request
                      | .ok (value,new,used,after) =>
                        let event : TransformEvent sources owner :=
                          ⟨callTokens,call,name,signature,naturals,scope,written,target,bound.originalWritten,forward,
                            visibleUnitary,counts,originalCounts,copies,multiplied,access,ports,portsRead,
                            values,ordinal,value,new,used,after,applied,held,remaining⟩
                        return (← outcome callFrame value remaining (allocated ++ new) (consumed ++ used)
                          after (events ++ Events.single (.transform event child.evaluated rfl child.sequence))
                          (rows ++ (Event.transform event).staticRows),context)
                  else throw .request
              else throw .request
            else throw .request
        if SourceOperationApplication.selected signature.operationNames call.call.callee then
          let (values,remaining,allocated,consumed,ordinal,events,rows,context) ← readArguments context
          let targetBasis ← adapt (SourceOperationApplication.targetBasis call.call.callee values)
          let application ← SourceOperation.readWithInstantiation signature.instantiation naturals.helpers.val
            naturals.environment scope call.call.callee naturals.generic (some targetBasis) (some signature.supply)
          if applicable : application.graph.root.paths.applicable = true then
            Finite.exactWork (Exact.charge (16*((values.map valueFields).sum+
              Raw.OwnerFlow.fields [⟨0,application.graph.root.input⟩,⟨0,application.graph.root.output⟩]+1)))
            match applied : SourceOperationApplication.apply application.graph.root.input application.graph.root.output
                (SourceOperationApplication.controlled call.call.callee) values ordinal with
            | .error _ => throw .request
            | .ok (value,new,used,after) =>
              let event : SourceOperationApplication.Event sources owner :=
                ⟨callTokens,call,name,signature.original,signature.instantiation,naturals,scope,application,applicable,
                  values,ordinal,value,new,used,after,applied,held,owners remaining⟩
              return (← outcome callFrame value remaining (allocated ++ new) (consumed ++ used) after
                (events ++ Events.single (.local (.operation event))) (rows ++ (Event.operation event).staticRows),context)
          else throw .request
        let written ← adapt (StaticApplication.readSyntax call.call.callee)
        let lookup ← SourceContext.read sources owner context scope written.callee (sourceModules signature)
        let candidate ← Finite.lift lookup.answer.checked
        let (values,remaining,allocated,consumed,ordinal,events,rows,context) ← readArguments lookup.context
        match selected : primitive candidate with
        | some .phase =>
          let application ← PhaseApplication.readWithCandidate sources owner naturals scope call candidate
          let [[.owner operand]] := values | throw .request
          if bit : operand.basis = [.bit] then
            let phase : PhaseEvent sources owner :=
              ⟨callTokens,call,scope,naturals,application,operand,bit,held,remaining⟩
            return (← outcome callFrame [.owner operand] remaining allocated consumed ordinal
              (events ++ Events.single (.local (.phase phase))) (rows ++ (Event.phase phase).staticRows),context)
          else throw .request
        | some kind =>
          if SourceRegisterApplication.selected kind then
            let application ← SourceRegisterApplication.read sources owner naturals scope written kind
            Finite.exactWork (Exact.charge (64*((values.map valueFields).sum+
              (application.arguments.map (·.value)).sum+1)))
            match applied : SourceRegisterApplication.apply kind (application.arguments.map (·.value)) values ordinal with
            | .error _ => throw .request
            | .ok (value,new,used,after) =>
              let event : RegisterEvent sources owner :=
                ⟨callTokens,call,scope,naturals,written,candidate,kind,selected,application,values,ordinal,
                  value,new,used,after,applied,held,remaining⟩
              return (← outcome callFrame value remaining (allocated ++ new) (consumed ++ used)
                after (events ++ Events.single (.local (.registerPrimitive event))) (rows ++ (Event.registerPrimitive event).staticRows),context)
          Finite.guard written.arguments.isEmpty .request
          match applied : SourceRuntimePrimitive.apply kind ⟨owner,name,call.calleeOffset⟩ values ordinal with
          | .error _ => throw .request
          | .ok (value,new,used,after) =>
            let event : PrimitiveEvent sources owner :=
              ⟨callTokens,call,scope,written,candidate,kind,selected,values,value,new,used,after,held,remaining,
                ⟨name,ordinal,applied⟩⟩
            return (← outcome callFrame value remaining (allocated ++ new) (consumed ++ used) after
              (events ++ Events.single (.local (.primitive event))) rows,context)
        | none =>
          let target ← readTarget signature naturals written candidate access generic.reachable?
          if matched : values.map typeOf = target.signature.parameters.map (·.tree) then
            let _ ← SourceRecursion.read generic scope call.call.callee target.signature.original
            let child ← readCallee target.signature
            let canonical := child.evaluated.summary
            let inputOwners := values.flatMap valueOwners
            let fresh := canonical.allocated.zipIdx.map fun (owner,index) =>
              (⟨ordinal+index,owner.basis⟩ : Semantics.SourceOwners.Owner)
            let mapping := inputOwners ++ fresh
            Finite.exactWork (Exact.charge (32*(canonical.value.length+1)*
              ((values.map valueFields).sum+valueFields canonical.value+1)))
            match transported : transport ⟨owner,target.callerName,call.calleeOffset⟩ mapping
                (values.flatMap ordinary) canonical.value with
            | .error _ => throw .request
            | .ok value =>
              match consumedRead : canonical.consumed.mapM (mappedOwner mapping) with
              | .error _ => throw .request
              | .ok used =>
                let event : NamedEvent sources owner :=
                  ⟨callTokens,call,scope,target,canonical,values,matched,inputOwners,rfl,fresh,mapping,rfl,
                    value,transported,used,consumedRead,held,remaining⟩
                return (← outcome callFrame value remaining (allocated ++ fresh) (consumed ++ used)
                  (ordinal+fresh.length) (events ++ Events.single (.named event child.evaluated rfl child.sequence))
                  (rows ++ (Event.named event).staticRows),context)
          else throw .request
      match tree with
      | .empty .. =>
        return (← outcome environment [.ordinary [.unit] .unit] environment [] [] nextOrdinal Events.empty,context)
      | .literal _ bit _ =>
        return (← outcome environment [.ordinary [.bit] (.bit bit)] environment [] [] nextOrdinal Events.empty,context)
      | .workspace written inputTree dirtyTrees bodyTree =>
        let (values,remaining,allocated,consumed,ordinal,events,rows,context) ←
          evaluateChildren (⟨written.parts.data.tokens,inputTree⟩ :: dirtyTrees.trees) context
        let (input,scratch,fresh) ← match values with
          | [[.owner input]] => pure (input,⟨ordinal,[.bit]⟩,true)
          | [[.owner input],[.owner scratch]] => pure (input,scratch,false)
          | _ => throw .request
        let dataName := written.parts.dataBinder.text
        let scratchName := written.parts.scratchBinder.text
        let offset := written.parts.header.calleeOffset
        Finite.guard (![dataName,scratchName].any signature.staticNames.contains) .request
        Finite.guard (input != scratch && !(held ++ owners remaining).contains scratch) .request
        let logical ← readComputedLogical signature naturals scope input.basis
          (some ⟨written.parts.logical,.name written.parts.logicalName⟩)
        if freshMode : fresh = !written.parts.dirty.isSome then
          if scratchType : scratch.basis = [.bit] then
            let seed : Except String Environment := do
              let data ← SourceRuntimeValues.bind [dataName] [.owner input] [] (.workspaceData offset)
              SourceRuntimeValues.bind [scratchName] [.owner scratch] data (.workspaceScratch offset)
            match seeded : seed with
            | .error _ => throw .request
            | .ok initial =>
              let (body,context) ← recurse naturals (held ++ owners remaining)
                (dataName :: scratchName :: scope) (if fresh then ordinal+1 else ordinal) initial bodyTree context
              match returned : body.value with
              | [.tuple 2,.owner dataOut,.owner scratchOut] =>
                if valid : inferredEffect body.events = .unitary ∧ owners body.remaining = [] ∧
                    dataOut.basis = input.basis ∧ scratchOut.basis = [.bit] then
                  match callsRead : bodyTree.calls with
                  | .error _ => throw .request
                  | .ok calls =>
                    Finite.guard (body.events.flatMap Event.callOffsets == calls &&
                      body.events.flatMap Event.qmatchOffsets == QuantumSequence.originalOffsets written.parts.body) .request
                    let arm : Arm sources owner initial written.parts.body :=
                      ⟨bodyTree,body.value,body.remaining,body.allocated,body.consumed,body.nextOrdinal,body.balanced,
                        inferredEffect body.events,body.events.any Event.quantumUse,body.staticRows,calls,callsRead,
                        body.events.flatMap Event.basisOffsets,body.events.flatMap Event.computedOffsets⟩
                    let event : WorkspaceEvent sources owner :=
                      ⟨tokens,written,name,signature,naturals,scope,input,scratch,fresh,ordinal,freshMode,scratchType,
                        logical,initial,seeded,arm,valid.1,valid.2.1,dataOut,scratchOut,
                        returned,valid.2.2.1,valid.2.2.2⟩
                    let value := if fresh then [.owner dataOut] else body.value
                    return (← outcome environment value remaining
                      (allocated ++ (if fresh then [scratch] else []) ++ body.allocated)
                      (consumed ++ body.consumed ++ (if fresh then [scratchOut] else [])) body.nextOrdinal
                      (events ++ Events.single (.workspace event body.trace)) (rows ++ (Event.workspace event body.events).staticRows),context)
                else throw .request
              | _ => throw .request
          else throw .request
        else throw .request
      | .computed written inputTree bodyTree =>
        let (inputResult,context) ← recurse naturals held scope nextOrdinal environment inputTree context
        let [.owner input] := inputResult.value | throw .request
        let binding ← SourceBasisBindings.activeAt computed (SourceRuntimeComputed.offset written)
        if inputType : binding.ports.input = input.basis then
          let predicate ← readComputedPredicate signature naturals scope written.parts.predicate input.basis
            (fun target => return (← readCallee target).evaluated.summary)
          let logical ← readComputedLogical signature naturals scope input.basis written.parts.logical
          match prepared : SourceRuntimeComputed.prepare written input inputResult.remaining inputResult.nextOrdinal signature.staticNames with
          | .error _ => throw .request
          | .ok initial =>
            let (body,context) ← recurse naturals
              (held ++ owners inputResult.remaining ++ initial.heldData)
              (SourceRuntimeComputed.names written ++ scope) initial.nextOrdinal initial.environment bodyTree context
            if pure : inferredEffect body.events = .unitary then
              if complete : owners body.remaining = [] then
                match returnedRead : SourceRuntimeComputed.returned written input body.value with
                | .error _ => throw .request
                | .ok returned =>
                  match callsRead : bodyTree.calls with
                  | .error _ => throw .request
                  | .ok calls =>
                    Finite.guard (body.events.flatMap Event.callOffsets == calls &&
                      body.events.flatMap Event.qmatchOffsets == QuantumSequence.originalOffsets written.parts.body) .request
                    let arm : Arm sources owner initial.environment written.parts.body :=
                      ⟨bodyTree,body.value,body.remaining,body.allocated,body.consumed,body.nextOrdinal,body.balanced,
                        inferredEffect body.events,body.events.any Event.quantumUse,body.staticRows,calls,callsRead,
                        body.events.flatMap Event.basisOffsets,body.events.flatMap Event.computedOffsets⟩
                    let event : ComputedEvent sources owner :=
                      ⟨tokens,written,name,signature,generic,computed,binding,naturals,scope,input,inputType,
                        predicate,logical,inputResult.remaining,inputResult.nextOrdinal,initial,prepared,arm,pure,
                        complete,returned,returnedRead,held⟩
                    return (← outcome environment [.owner returned.data] inputResult.remaining
                      (inputResult.allocated ++ [initial.auxiliary] ++ body.allocated)
                      (inputResult.consumed ++ body.consumed ++ [returned.auxiliary]) body.nextOrdinal
                      (inputResult.tracedEvents ++ Events.single (.computed event body.trace))
                      (inputResult.staticRows ++ body.staticRows ++ (Event.computed event body.events).staticRows),context)
              else throw .request
            else throw .request
        else throw .request
      | .matching written scrutinee children =>
        let (selected,context) ← recurse naturals held scope nextOrdinal environment scrutinee context
        let [.ordinary basis condition] := selected.value | throw .request
        let labels ← SourceMatchLabels.read sources owner naturals.helpers.val scope written basis
        let (arms,armEvents,ordinal,context) ← children.trees.foldlM
          (fun (arms,events,ordinal,context) child => do
            let (result,context) ← recurse naturals held scope ordinal selected.remaining child.2 context
            match callsRead : child.2.calls with
            | .error _ => throw .request
            | .ok calls =>
              Finite.guard (result.events.flatMap Event.callOffsets == calls &&
                result.events.flatMap Event.qmatchOffsets == QuantumSequence.originalOffsets child.1) .request
              let arm : Arm sources owner selected.remaining child.1 :=
                ⟨child.2,result.value,result.remaining,result.allocated,result.consumed,result.nextOrdinal,
                  result.balanced,inferredEffect result.events,result.events.any Event.quantumUse,
                  result.staticRows,calls,callsRead,result.events.flatMap Event.basisOffsets,
                  result.events.flatMap Event.computedOffsets⟩
              return (arms ++ [⟨child.1,arm⟩],events ++ [result.tracedEvents],result.nextOrdinal,context))
          (([] : List (Sigma (Arm sources owner selected.remaining))),
            ([] : List (Events sources owner)),selected.nextOrdinal,context)
        if originalBodies : arms.map (·.1) = written.parts.arms.map (·.body.tokens) then
          let some first := arms.head? | throw .request
          let remaining ← adapt (SourceRuntimeBranches.outer selected.remaining first.2.remaining)
          if projected : arms.all (fun arm =>
              SourceRuntimeBranches.exits selected.remaining arm.2.remaining remaining) = true then
            Finite.exactWork (Exact.charge (64*((arms.map fun arm => valueFields arm.2.value+
              environmentCells arm.2.remaining).sum+environmentCells remaining+1)))
            match merged : SourceRuntimeMatching.merge condition labels.labels.ordinals (arms.map (·.2.value)) ordinal with
            | .error _ => throw .request
            | .ok (value,phis) =>
              have exits : ∀ arm ∈ arms,SourceRuntimeBranches.outer selected.remaining arm.2.remaining = .ok remaining := by
                intro arm member
                exact SourceRuntimeBranches.exits_sound _ _ _ ((List.all_eq_true.mp projected) arm member)
              let event : MatchEvent sources owner :=
                ⟨tokens,written,name,signature,generic,naturals,scope,basis,condition,labels,
                  selected.remaining,selected.nextOrdinal,arms,originalBodies,remaining,exits,ordinal,value,phis,merged,held⟩
              let allocated := arms.flatMap (·.2.allocated)
              let consumed := SourceRuntimeBranches.retired selected.remaining remaining ++ allocated
              return (← outcome environment value remaining
                (selected.allocated ++ allocated ++ phis.map (·.output)) (selected.consumed ++ consumed)
                (ordinal+phis.length) (selected.tracedEvents ++ Events.single (.matching event (Events.iterations armEvents)))
                (selected.staticRows ++ labels.labels.sourceRows ++ arms.flatMap (·.2.staticRows) ++ naturals.sourceRows),context)
          else throw .request
        else throw .request
      | .staticFold written initial body =>
        let range ← NaturalAffine.witness (SourceStaticFold.read sources owner naturals scope written)
        let (seed,context) ← recurse naturals held scope nextOrdinal environment initial context
        let carryType := typeOf seed.value
        Finite.guard ((written.parts.keyword.text == "qfor") == !(valueOwners seed.value).isEmpty) .request
        let names ← adapt (boundNames written.parts.pattern)
        let index := written.parts.index.text
        Finite.guard (names.all fun binder => binder != index && !naturals.staticNames.contains binder) .request
        let ordinary := seed.remaining.filter fun cell => (valueOwners cell.value).isEmpty
        let bodyScope := names ++ index :: scope
        let holding := held ++ owners seed.remaining
        match originalCalls : body.calls with
        | .error _ => throw .request
        | .ok calls =>
          let qmatches := QuantumSequence.originalOffsets written.parts.body
          Finite.exactWork (Exact.charge (16*(range.val.count+1)+SourceTrace.Meter.syntaxWork written.parts.body))
          let (value,ordinal,iterations,events,context) ← (List.finRange range.val.count).foldlM
            (fun (carry,ordinal,iterations,events,context) step => do
              Finite.exactWork (Exact.charge (32*(environmentCells ordinary+valueFields carry+
                Raw.OwnerFlow.fields holding+SourceTrace.Meter.nameFields bodyScope+1)))
              let before ← adapt (SourceRuntimeValues.bind (written.parts.pattern.map (·.text)) carry ordinary
                (.staticFoldCarry written.parts.carry.span.startByte))
              let (result,context) ← recurse (range.val.environment step) holding bodyScope ordinal before body context
              Finite.exactWork (Exact.charge (32*(environmentCells result.remaining+valueFields result.value+
                result.events.length+calls.length+qmatches.length+1)))
              Finite.guard (typeOf carry == carryType && result.events.flatMap Event.callOffsets == calls &&
                result.events.flatMap Event.qmatchOffsets == qmatches) .request
              if shape : typeOf result.value = typeOf carry then
                if complete : owners result.remaining = [] then
                  let checked : Arm sources owner before written.parts.body :=
                    ⟨body,result.value,result.remaining,result.allocated,result.consumed,result.nextOrdinal,result.balanced,
                      inferredEffect result.events,result.events.any Event.quantumUse,result.staticRows,calls,originalCalls,
                      result.events.flatMap Event.basisOffsets,result.events.flatMap Event.computedOffsets⟩
                  let iteration : FoldIteration sources owner written.parts.body :=
                    ⟨range.val.coordinate step,carry,before,checked,shape,complete⟩
                  pure (result.value,result.nextOrdinal,iteration :: iterations,result.tracedEvents :: events,context)
                else throw .request
              else throw .request)
            (seed.value,seed.nextOrdinal,([] : List (FoldIteration sources owner written.parts.body)),
              ([] : List (Events sources owner)),context)
          let iterations := iterations.reverse
          let events := events.reverse
          let allocated := iterations.flatMap (·.seeded.allocated)
          let consumed := iterations.flatMap (·.seeded.consumed)
          Finite.exactWork (Exact.charge (32*(iterations.length+allocated.length+consumed.length+1)))
          if coordinates : iterations.map (·.coordinate) = (List.finRange range.val.count).map range.val.coordinate then
            let event : FoldEvent sources owner :=
              ⟨tokens,written,name,signature,generic,naturals,scope,range.val,by with_reducible exact range.property,
                body,calls,originalCalls,seed.value,seed.remaining,held,seed.nextOrdinal,iterations,coordinates,value,
                allocated,consumed,ordinal⟩
            let folded := Events.single (.fold event (events.map Events.events) (Events.iterations events))
            return (← outcome environment value seed.remaining (seed.allocated ++ allocated) (seed.consumed ++ consumed)
              ordinal (seed.tracedEvents ++ folded) (seed.staticRows ++ (Event.staticFold event (events.map Events.events)).staticRows),context)
          else throw .request
      | .staticConditional written thenTree elseTree =>
        let selection ← SourceStaticSelection.read sources owner naturals scope written
        let selected : Sigma SourceSyntax.Tree := if selection.selected then
          ⟨written.parts.thenBody,thenTree⟩ else ⟨written.parts.elseBody,elseTree⟩
        have selectedTokens : selected.1 = if selection.selected then written.parts.thenBody else written.parts.elseBody := by
          dsimp only [selected]
          split <;> rfl
        let (result,context) ← recurse selection.naturals held scope nextOrdinal environment selected.2 context
        Finite.exactWork (Exact.charge (32*(environmentCells environment+environmentCells result.remaining+
          valueFields result.value+1)))
        match projected : SourceRuntimeBranches.outer environment result.remaining with
        | .error _ => throw .request
        | .ok remaining =>
          match thenCallsRead : thenTree.calls with
          | .error _ => throw .request
          | .ok thenCalls =>
            match elseCallsRead : elseTree.calls with
            | .error _ => throw .request
            | .ok elseCalls =>
              match callsRead : selected.2.calls with
              | .error _ => throw .request
              | .ok calls =>
                Finite.guard (result.events.flatMap Event.callOffsets == calls &&
                  result.events.flatMap Event.qmatchOffsets == QuantumSequence.originalOffsets selected.1) .request
                let arm : Arm sources owner environment selected.1 :=
                  ⟨selected.2,result.value,result.remaining,result.allocated,result.consumed,result.nextOrdinal,
                    result.balanced,inferredEffect result.events,result.events.any Event.quantumUse,
                    result.staticRows,calls,callsRead,result.events.flatMap Event.basisOffsets,
                    result.events.flatMap Event.computedOffsets⟩
                let event : StaticEvent sources owner :=
                  ⟨tokens,written,name,signature,generic,naturals,scope,selection,thenTree,elseTree,
                    thenCalls,thenCallsRead,elseCalls,elseCallsRead,environment,nextOrdinal,⟨selected.1,arm⟩,
                    selectedTokens,remaining,projected,held⟩
                return (← outcome environment result.value remaining result.allocated result.consumed
                  result.nextOrdinal (Events.single (.staticBranch event result.trace))
                  (selection.naturals.sourceRows ++ result.staticRows),context)
      | .variant written =>
        let reference ← SourceNominal.readVariant sources owner scope written
        let rows ← NaturalRows.typeRead sources owner naturals.helpers.val scope
          (written.typeTokens.map (·.text)) reference.nominal.query
        return (← outcome environment [.ordinary reference.nominal.query.basis (.ordinal reference.ordinal)]
          environment [] [] nextOrdinal Events.empty rows,context)
      | .record written children =>
        let reference ← SourceNominal.readRecord sources owner scope written
        let (values,remaining,allocated,consumed,ordinal,events,rows,context) ←
          evaluateChildren children.trees context
        Finite.exactWork (Exact.charge (32*((values.map valueFields).sum+
          Raw.OwnerFlow.fields [⟨0,reference.nominal.query.basis⟩]+1)*(reference.fields.length+1)))
        let value ← adapt (SourceRuntimeNominalValue.construct reference values)
        let typeRows ← NaturalRows.recordTypeRead sources owner naturals.helpers.val scope
          (written.typeTokens.map (·.text)) reference.nominal.query reference.origin reference.definition
          reference.definitionRead reference.exactType
        return (← outcome environment value remaining allocated consumed ordinal events (rows ++ typeRows),context)
      | .projection written receiver =>
        let (result,context) ← recurse naturals held scope nextOrdinal environment receiver context
        let [.ordinary basis expression] := result.value | throw .request
        let reference ← SourceNominal.readProjection sources owner basis written
        Finite.exactWork (Exact.charge (32*(valueFields result.value+
          Raw.OwnerFlow.fields [⟨0,reference.field.basis⟩]+1)*(reference.definition.fields.length+1)))
        let value ← adapt (SourceRuntimeNominalValue.project reference expression)
        let typeRows ← NaturalRows.recordOrigins sources naturals.helpers.val reference.origin reference.definition
          reference.definitionRead
        return (← outcome environment value result.remaining result.allocated result.consumed
          result.nextOrdinal result.tracedEvents (result.staticRows ++ typeRows),context)
      | .bitIndex _ _ _ _ _ _ index _ receiver =>
        let (result,context) ← recurse naturals held scope nextOrdinal environment receiver context
        let [.ordinary [.bits width] expression] := result.value | throw .request
        Finite.guard (index < width) .request
        Finite.exactWork (Exact.charge (8*(index+1)))
        return (← outcome environment [.ordinary [.bit] (.field (2^index) 2 expression)]
          result.remaining result.allocated result.consumed result.nextOrdinal result.tracedEvents result.staticRows,context)
      | .move _ _ _ =>
        Finite.exactWork (Exact.charge (SourceTrace.Meter.moveWork tokens []+16*environmentCells environment))
        let (value,remaining) ← adapt (move tokens environment)
        return (← outcome environment value remaining [] [] nextOrdinal Events.empty,context)
      | .binding statement expression rest =>
        let (first,context) ← recurse naturals held scope nextOrdinal environment expression context
        let pattern := statement.statement.pattern
        Finite.exactWork (Exact.charge (SourceTrace.Meter.syntaxWork pattern+
          16*(environmentCells first.remaining+first.value.length+1)*(pattern.length+1)))
        let names ← adapt (boundNames pattern)
        Finite.guard (names.all fun name => !naturals.staticNames.contains name) .request
        let after ← adapt (SourceRuntimeValues.bind (pattern.map (·.text)) first.value first.remaining
          (.letBinding statement.statement.keyword.span.startByte))
        let (last,context) ← recurse naturals held (names ++ scope) first.nextOrdinal after rest context
        return (← outcome environment last.value last.remaining (first.allocated ++ last.allocated)
          (first.consumed ++ last.consumed) last.nextOrdinal (first.tracedEvents ++ last.tracedEvents)
          (first.staticRows ++ last.staticRows),context)
      | .sequence _ expression rest =>
        let (first,context) ← recurse naturals held scope nextOrdinal environment expression context
        Finite.guard (valueOwners first.value == []) .request
        let (last,context) ← recurse naturals held scope first.nextOrdinal first.remaining rest context
        return (← outcome environment last.value last.remaining (first.allocated ++ last.allocated)
          (first.consumed ++ last.consumed) last.nextOrdinal (first.tracedEvents ++ last.tracedEvents)
          (first.staticRows ++ last.staticRows),context)
      | .staticBindings leading _ rest =>
        let (naturals,scope) ← PhaseApplication.extend sources owner leading naturals scope
        let (result,context) ← recurse naturals held scope nextOrdinal environment rest context
        let staticRows ← SourceTrace.retainStaticRows (naturals.sourceRows ++ result.staticRows)
        return ({result with staticRows := staticRows},context)
      | .group group children =>
        let (values,remaining,allocated,consumed,ordinal,events,rows,context) ← evaluateChildren children.trees context
        let value := if values.isEmpty then [.ordinary [.unit] .unit]
          else if values.length == 1 && (group.group.arguments.head?.bind (·.followingComma)).isNone then
            values.flatten else .tuple values.length :: values.flatten
        return (← outcome environment value remaining allocated consumed ordinal events rows,context)
      | .boolean written children =>
        let (values,remaining,allocated,consumed,ordinal,events,rows,context) ← evaluateChildren children.trees context
        Finite.exactWork (Exact.charge (16*(values.map valueFields).sum+16))
        let expressions ← adapt (values.mapM fun value => do
          let [.ordinary basis expression] := value | throw "ordinary Boolean operand"
          if basis != [.bit] then throw "ordinary Boolean operand type"
          return expression)
        let expression ← adapt (match written.operator,expressions with
          | .not,[value] => pure (.not value)
          | .xor,[first,second] => pure (.xor first second)
          | .and,[first,second] => pure (.and first second)
          | _,_ => throw "ordinary Boolean arity")
        return (← outcome environment [.ordinary [.bit] expression] remaining allocated consumed ordinal events rows,context)
      | .selection _ parsed original =>
        let selector ← adapt (SourceSyntax.read (parsed.selector.length+1) 0 false parsed.selector)
        let target ← adapt (SourceSyntax.read (parsed.target.length+1) 0 false parsed.target)
        evaluateSelection tokens parsed original selector target
      | .selectionExpression _ parsed original selectorTree targetTree =>
        evaluateSelection tokens parsed original selectorTree targetTree
      | .basis written inputTree bodyTree =>
        let (inputResult,context) ← recurse naturals held scope nextOrdinal environment inputTree context
        let [.owner input] := inputResult.value | throw .request
        let (bound,_) ← adapt (SourceBasisFunction.boundValue input.basis)
        let ordinaryBefore := inputResult.remaining.filter (fun cell => (valueOwners cell.value).isEmpty)
        let names ← adapt (boundNames written.parts.pattern)
        Finite.guard (names.all fun name => !naturals.staticNames.contains name) .request
        match bodySeeded : SourceRuntimeValues.bind (written.parts.pattern.map (·.text)) bound ordinaryBefore
            (.basis written.parts.keyword.span.startByte) with
        | .error _ => throw .request
        | .ok bodyInitial =>
          let (body,context) ← recurse naturals (held ++ owners inputResult.remaining)
            (names ++ scope) inputResult.nextOrdinal bodyInitial bodyTree context
          if pureBody : inferredEffect body.events = .unitary then
            if classicalBody : body.events.any Event.quantumUse = false then
              Finite.guard (body.allocated.isEmpty && body.consumed.isEmpty && (valueOwners body.value).isEmpty) .request
              let some shape := Semantics.RuntimeType.shape (typeOf body.value) | throw .request
              let some outputBasis := shape.basis | throw .request
              let binding ← SourceBasisBindings.activeAt basis written.parts.keyword.span.startByte
              Finite.exactWork (Exact.charge (16*(Raw.OwnerFlow.fields
                [⟨0,binding.ports.input⟩,⟨0,binding.ports.output⟩,input,⟨0,outputBasis⟩]+1)))
              let inputType : PLift (binding.ports.input = input.basis) ←
                if exactInput : binding.ports.input = input.basis then
                  pure (⟨exactInput⟩ : PLift (binding.ports.input = input.basis)) else throw .request
              let outputType : PLift (binding.ports.output = outputBasis) ←
                if exactOutput : binding.ports.output = outputBasis then
                  pure (⟨exactOutput⟩ : PLift (binding.ports.output = outputBasis)) else throw .request
              let (parameters,_,_) ← adapt (seedValues signature.parameters)
              let inputTypes := (parameters.flatMap ordinary).map Prod.fst
              let function ← SourceBasisFunction.read input.basis outputBasis inputTypes body.value
              Finite.exactWork (Exact.charge (8*(valueFields function.bound+valueFields bound+1)))
              let sameBound : PLift (function.bound = bound) ←
                if same : function.bound = bound then pure (⟨same⟩ : PLift (function.bound = bound)) else throw .request
              let bodyCalls ← adapt bodyTree.calls
              Finite.guard (body.events.flatMap Event.callOffsets == bodyCalls) .request
              let output : Semantics.SourceOwners.Owner :=
                if input.basis == outputBasis then input else ⟨inputResult.nextOrdinal,outputBasis⟩
              let fresh := if input.basis == outputBasis then [] else [output]
              let used := if input.basis == outputBasis then [] else [input]
              let after := inputResult.nextOrdinal+fresh.length
              -- The bound value is reconstructed independently by the finite
              -- checker. Transport only its equality into the original pattern.
              have seeded : SourceRuntimeValues.bind (written.parts.pattern.map (·.text)) function.bound ordinaryBefore
                  (.basis written.parts.keyword.span.startByte) = .ok bodyInitial := by
                simpa only [sameBound.down] using bodySeeded
              let staticRows ← SourceTrace.retainStaticRows (naturals.sourceRows ++ body.staticRows)
              match originalCalls : bodyTree.calls with
              | .error _ => throw .request
              | .ok bodyCalls =>
                let event : BasisEvent sources owner :=
                  ⟨tokens,written,name,signature,generic,naturals,scope,input,ordinaryBefore,bodyInitial,inputResult.nextOrdinal,bodyTree,body.value,
                    inputTypes,outputBasis,binding,inputType.down,outputType.down,function,seeded,bodyCalls,originalCalls,inferredEffect body.events,
                    pureBody,body.events.any Event.quantumUse,classicalBody,output,held,inputResult.remaining,staticRows⟩
                return (← outcome environment [.owner output] inputResult.remaining
                  (inputResult.allocated ++ fresh) (inputResult.consumed ++ used) after
                  (inputResult.tracedEvents ++ Events.single (.local (.basis event))) (inputResult.staticRows ++ staticRows),context)
            else throw .request
          else throw .request
      | .conditional written conditionTree thenTree elseTree =>
        let (condition,context) ← recurse naturals held scope nextOrdinal environment conditionTree context
        let [.ordinary conditionType conditionValue] := condition.value | throw .request
        Finite.guard (conditionType == [.bit]) .request
        let (left,context) ← recurse naturals held scope condition.nextOrdinal condition.remaining thenTree context
        let (right,context) ← recurse naturals held scope left.nextOrdinal condition.remaining elseTree context
        let cells := condition.remaining.length+left.remaining.length+right.remaining.length+
          left.value.length+right.value.length
        Finite.exactWork (Exact.charge (32*(cells+1)*(environmentCells condition.remaining+
          environmentCells left.remaining+environmentCells right.remaining+valueFields left.value+
          valueFields right.value+1)))
        match thenOuter : SourceRuntimeBranches.outer condition.remaining left.remaining with
        | .error _ => throw .request
        | .ok remaining =>
          match elseOuter : SourceRuntimeBranches.outer condition.remaining right.remaining with
          | .error _ => throw .request
          | .ok other =>
            let same : PLift (other = remaining) ←
              if same : other = remaining then pure (⟨same⟩ : PLift (other = remaining)) else throw .request
            have elseOuter : SourceRuntimeBranches.outer condition.remaining right.remaining = .ok remaining := by
              simpa only [same.down] using elseOuter
            match merged : SourceRuntimeBranches.merge conditionValue left.value right.value right.nextOrdinal with
            | .error _ => throw .request
            | .ok (value,phis) =>
              match thenCalls : thenTree.calls with
              | .error _ => throw .request
              | .ok leftCalls =>
                match elseCalls : elseTree.calls with
                | .error _ => throw .request
                | .ok rightCalls =>
                  Finite.guard (left.events.flatMap Event.callOffsets == leftCalls &&
                    right.events.flatMap Event.callOffsets == rightCalls &&
                    left.events.flatMap Event.qmatchOffsets == QuantumSequence.originalOffsets written.parts.thenBody &&
                    right.events.flatMap Event.qmatchOffsets == QuantumSequence.originalOffsets written.parts.elseBody) .request
                  let leftArm : Arm sources owner condition.remaining written.parts.thenBody :=
                    ⟨thenTree,left.value,left.remaining,left.allocated,left.consumed,left.nextOrdinal,left.balanced,
                      inferredEffect left.events,left.events.any Event.quantumUse,left.staticRows,leftCalls,thenCalls,
                      left.events.flatMap Event.basisOffsets,left.events.flatMap Event.computedOffsets⟩
                  let rightArm : Arm sources owner condition.remaining written.parts.elseBody :=
                    ⟨elseTree,right.value,right.remaining,right.allocated,right.consumed,right.nextOrdinal,right.balanced,
                      inferredEffect right.events,right.events.any Event.quantumUse,right.staticRows,rightCalls,elseCalls,
                      right.events.flatMap Event.basisOffsets,right.events.flatMap Event.computedOffsets⟩
                  let event : BranchEvent sources owner :=
                    ⟨tokens,written,name,signature,generic,naturals,scope,conditionValue,condition.remaining,condition.nextOrdinal,
                      leftArm,rightArm,remaining,thenOuter,elseOuter,value,phis,merged,held⟩
                  let introduced := left.allocated ++ right.allocated ++ phis.map (·.output)
                  let retired := SourceRuntimeBranches.retired condition.remaining remaining ++
                    left.allocated ++ right.allocated
                  return (← outcome environment value remaining (condition.allocated ++ introduced)
                    (condition.consumed ++ retired) (right.nextOrdinal+phis.length)
                    (condition.tracedEvents ++ Events.single (.branch event left.trace right.trace))
                    (condition.staticRows ++ left.staticRows ++ right.staticRows ++ naturals.sourceRows),context)
      | .call call children => executeCall call environment (evaluateChildren children.trees)
      | .exclusive written _ =>
        let finishAccess {frame : Environment}
            {checked : SourceRuntimeAccess.Checked sources owner naturals scope environment written}
            {reservation : SourceRuntimeAccess.Reservation checked nextOrdinal}
            {activation : SourceRuntimeAccess.Activated reservation}
            (arguments : SourceRuntimeAccess.Arguments activation) (call : Outcome sources owner frame) :
            Finite.WorkM (Outcome sources owner environment) := do
          match recorded : call.events with
          | [child] =>
            let recordedTrace : Sequence sources owner [child] := recorded ▸ call.trace
            let childTrace := recordedTrace.at 0 rfl
            Finite.exactWork (Exact.charge (16*(environmentCells call.remaining+
              environmentCells activation.remaining+1)))
            Finite.guard (call.remaining == activation.remaining && child.effect == .unitary &&
              child.callOffset == some written.parsed.calleeOffset) .request
            if written.hasOrdinary then
              let .named named := child | throw .request
              Finite.exactWork (Exact.charge (16*((arguments.values.map valueFields).sum+
                (named.arguments.map valueFields).sum+1)))
              Finite.guard (named.arguments == arguments.values) .request
            let returned ← SourceRuntimeAccess.close reservation call.value
            let access : ExclusiveEvent sources owner :=
              ⟨_,written,naturals,scope,environment,held,nextOrdinal,checked,reservation,activation,arguments,call.value,
                returned,call.allocated,call.consumed,call.nextOrdinal⟩
            let rows := checked.entries.flatMap fun entry => entry.2.coordinates.rows
            outcome environment [.ordinary [.unit] .unit] returned.restored
              (reservation.temporary ++ call.allocated) (call.consumed ++ returned.retired)
              call.nextOrdinal (Events.single (.exclusive access childTrace)) (rows ++ call.staticRows)
          | _ => throw .request
        -- Indexed places and ctrl need their original scope even when the Raw
        -- program uses no physical routing.
        if !written.wholeExclusive then
          let checked ← SourceRuntimeAccess.read sources owner naturals scope environment written
          let reservation ← SourceRuntimeAccess.reserve checked nextOrdinal
          let activation ← SourceRuntimeAccess.activate reservation
          let arguments ← SourceRuntimeAccess.readArguments activation
          let (call,context) ← executeCall written.parsed activation.frame (fun context =>
            pure (arguments.values,activation.remaining,[],[],reservation.issued.nextOrdinal,Events.empty,[],context))
            written.markedSlots
          return (← finishAccess arguments call,context)
        let names := written.ownerNames
        Finite.exactWork (Exact.charge (16*(names.length+1)*(environmentCells environment+1)))
        Finite.guard (decide names.Nodup) .request
        let (values,remaining) ← names.foldlM (fun (values,remaining) key => do
          let (value,remaining) ← adapt (SourceRuntimeValues.take key remaining)
          let [.owner _] := value | throw .request
          return (values ++ [value],remaining)) (([] : List Value),environment)
        let (call,context) ← executeCall written.parsed environment (fun context =>
          pure (values,remaining,[],[],nextOrdinal,Events.empty,[],context)) written.markedSlots
        -- A declared Unit return threads owners through hidden ports. Keep its
        -- exact lexical access wrapper around the already evaluated call.
        if let [.named named] := call.events then
          if named.target.signature.checked.portView.declared.isSome then
            let checked ← SourceRuntimeAccess.read sources owner naturals scope environment written
            let reservation ← SourceRuntimeAccess.reserve checked nextOrdinal
            let activation ← SourceRuntimeAccess.activate reservation
            let arguments ← SourceRuntimeAccess.readArguments activation
            Finite.exactWork (Exact.charge (16*((values.map valueFields).sum+1)))
            Finite.guard (arguments.values == values && reservation.issued.nextOrdinal == nextOrdinal) .request
            return (← finishAccess arguments call,context)
        -- Whole-owner threading has no indexed reservation. It still needs
        -- the checked effect visible at this call, just like an indexed place.
        let [child] := call.events | throw .request
        Finite.guard (child.effect == .unitary) .request
        let outputs ← if values.length == 1 then pure [call.value] else do
          let .tuple count :: fields := call.value | throw .request
          Finite.guard (count == values.length && fields.length == count) .request
          pure (fields.map fun field => [field])
        Finite.exactWork (Exact.charge (16*(names.length+1)*
          (environmentCells call.remaining+valueFields call.value+1)))
        Finite.guard (call.remaining == remaining && outputs.map typeOf == values.map typeOf) .request
        let updated := names.zip outputs
        let restored := environment.map fun cell =>
          match updated.find? (fun entry => entry.1 == cell.name) with
          | some (_,value) => {cell with value}
          | none => cell
        return (← outcome environment [.ordinary [.unit] .unit] restored call.allocated call.consumed
          call.nextOrdinal call.tracedEvents call.staticRows,context))

def quantumUse {sources owner name} (signature : Signature sources owner name)
    (events : List (Event sources owner)) : Bool :=
  signature.parameters.any (fun part => !((Semantics.RuntimeType.ownerBases part.tree).getD []).isEmpty) ||
    !((Semantics.RuntimeType.ownerBases signature.result.tree).getD []).isEmpty ||
    events.any Event.quantumUse

/-- Close a written Unit body by threading its exact, still-live parameter
owners in the declared order. Read the original body and its effect first. -/
private def closeDeclared {sources owner name} (signature : Signature sources owner name)
    (parameters : List Value) {initial : Environment} (result : Outcome sources owner initial) :
    Finite.WorkM (Outcome sources owner initial) := do
  let some declared := signature.checked.portView.declared | return result
  Finite.exactWork (Exact.charge (16*(environmentCells result.remaining+result.events.length+
    (parameters.map valueFields).sum+1)*(declared.owners.length+1)))
  let [.ordinary [.unit] _] := result.value | throw .request
  Finite.guard (inferredEffect result.events == .unitary) .request
  let (returned,remaining) ← declared.owners.foldlM (init := ([],result.remaining))
      fun (returned,remaining) parameter => do
    let original ← Finite.lift (Finite.readOption parameters[parameter.ordinal]?)
    let (value,remaining) ← adapt (SourceRuntimeValues.take parameter.owner.text remaining)
    let [.owner actual] := value | throw .request
    Finite.guard (value == original && actual.basis == parameter.basis) .request
    return (.owner actual :: returned,remaining)
  let owners := returned.reverse
  let hidden := if owners.length == 1 then owners else .tuple owners.length :: owners
  outcome initial hidden remaining result.allocated result.consumed result.nextOrdinal
    result.tracedEvents result.staticRows

/-- Original guarded decrease is checked at each self-call occurrence before
this concrete specialization stack. Mutual and repeated instances refuse;
the existing depth capacity is independent of a caller expression's tokens. -/
private def readNestedTracedUsing (sources : Sources) : (fuel : Nat) → (active : List SourceCallStack.Frame) →
    {owner name : String} → (signature : Signature sources owner name) →
    Option (OriginalSetup signature) → Option (RuntimeGenericAnalysis.Reachable sources) →
    Finite.WorkM (Traced signature) :=
  Nat.rec (fun _ {_ _} _ _ _ => throw .limit) (fun _ previous active {_ _} signature provided reachable => do
    let frame := callFrame signature
    let _ ← SourceCallStack.read active frame
    let tokens := signature.original.occurrence.body
    let retained ← if provided.isNone then retainedOriginalTree signature.original reachable else pure none
    if provided.isNone && retained.isNone then
      Finite.exactWork (Exact.charge (SourceTrace.Meter.syntaxWork tokens))
    Finite.exactWork (Exact.charge (SourceTrace.Meter.syntaxWork signature.original.occurrence.header+
      64*((signature.parameters.map fun part => part.tree.length).sum+1)))
    match parameters : QuantumOperands.parameterPatterns signature.original with
    | .error _ => throw .request
    | .ok patterns =>
      match valuesRead : seedValues signature.parameters with
      | .error _ => throw .request
      | .ok (parameterValues,nextOwner,nextOrdinary) =>
        match seeded : seed patterns parameterValues with
        | .error _ => throw .request
        | .ok initial =>
          Finite.guard (initial.all fun cell => !signature.staticNames.contains cell.name) .request
          let setup ← match provided with
            | some setup => pure setup
            | none => readOriginalSetup signature reachable retained
          let tree := setup.tree
          let generic := setup.generic
          Finite.guard (!signature.original.parsedHeader.ordinaryOnly || !generic.quantumUse) .request
          Finite.guard (!signature.original.parsedHeader.ordinaryOnly || generic.recursiveCalls.isEmpty) .request
          Finite.guard (!signature.original.declaration.isPublic || !generic.quantumUse ||
            signature.original.parsedHeader.effect.isSome) .request
          let originalAsserted : PLift (SourceEffect.permits signature.original.parsedHeader.effect generic.inferredEffect = true) ←
            if asserted : SourceEffect.permits signature.original.parsedHeader.effect generic.inferredEffect = true then
              pure (⟨asserted⟩ : PLift (SourceEffect.permits signature.original.parsedHeader.effect generic.inferredEffect = true))
            else throw .request
          let basis ← SourceBasisBindings.prepare signature.instantiation generic.basisObligations
          let computed ← SourceComputedBindings.prepare signature.instantiation generic.computedObligations
          let naturals ← signature.naturals
          let (result,_) ← evalWithReader signature generic basis computed
            (fun callee => previous (frame :: active) callee none generic.reachable?)
            (tokens.length+1) naturals [] (signature.staticNames ++ initial.map (·.name))
            nextOwner initial tree {}
          let result ← closeDeclared signature parameterValues result
          let basisCovered : PLift (basis.covered (result.events.flatMap Event.basisOffsets) = true) ←
            if covered : basis.covered (result.events.flatMap Event.basisOffsets) = true then
              pure (⟨covered⟩ : PLift (basis.covered (result.events.flatMap Event.basisOffsets) = true))
            else throw .request
          let computedCovered : PLift (computed.covered (result.events.flatMap Event.computedOffsets) = true) ←
            if covered : computed.covered (result.events.flatMap Event.computedOffsets) = true then
              pure (⟨covered⟩ : PLift (computed.covered (result.events.flatMap Event.computedOffsets) = true))
            else throw .request
          Finite.exactWork (Exact.charge (32*(result.events.length+1)^2+
            32*(result.allocated.length+1)+SourceTrace.Meter.tokenFields tokens+
            SourceTrace.Meter.permutationWork (owners initial ++ result.allocated)
              (valueOwners result.value ++ result.consumed)+
            16*(SourceTrace.Meter.tokenFields tokens+valueFields result.value+
              (signature.result.tree.map fun atom => match atom with
                | .quantum => 1
                | .finite finite => Raw.OwnerFlow.fields [⟨0,[finite]⟩]).sum+1)))
          if complete : owners result.remaining = [] then
            if balanced : (owners initial ++ result.allocated).Perm (valueOwners result.value ++ result.consumed) then
              if typed : typeOf result.value = signature.result.tree then
                if issued : result.allocated.map (·.ordinal) =
                    (List.range result.allocated.length).map (nextOwner+·) then
                  if ordinalCount : result.nextOrdinal = nextOwner+result.allocated.length then
                    Finite.guard (result.events.flatMap Event.qmatchOffsets == QuantumSequence.originalOffsets tokens) .request
                    Finite.guard (decide ((QuantumSequence.originalOffsets tokens).Nodup)) .request
                    Finite.guard ((result.events.flatMap Event.qmatchOffsets).length ≤ 128) .limit
                    let calls ← adapt tree.calls
                    Finite.guard (result.events.flatMap Event.callOffsets == calls) .request
                    Finite.guard (decide calls.Nodup) .request
                    if asserted : SourceEffect.permits signature.original.parsedHeader.effect
                        (inferredEffect result.events) = true then
                      Finite.guard (!signature.original.parsedHeader.ordinaryOnly ||
                        !quantumUse signature result.events) .request
                      if publicQuantum : signature.original.declaration.isPublic = true →
                          quantumUse signature result.events = true →
                          signature.original.parsedHeader.effect.isSome = true then
                        let staticRows ← SourceTrace.retainStaticRows (generic.sourceRows ++ result.staticRows)
                        let summary : Summary signature :=
                          ⟨patterns,parameters,parameterValues,nextOwner,nextOrdinary,valuesRead,
                          initial,seeded,tree,setup.parsed,setup.reachable,generic,setup.genericRead,
                          originalAsserted.down,basis,computed,result.value,result.remaining,result.allocated,
                          result.consumed,result.nextOrdinal,issued,ordinalCount,complete,balanced,typed,
                          inferredEffect result.events,asserted,quantumUse signature result.events,publicQuantum,
                          staticRows⟩
                        return ⟨⟨summary,result.events,rfl,basisCovered.down,computedCovered.down⟩,result.trace⟩
                      else throw .request
                    else throw .request
                  else throw .request
                else throw .request
              else throw .request
            else throw .request
          else throw .request)

def readNestedTraced (sources : Sources) (fuel : Nat) (active : List SourceCallStack.Frame)
    {owner name : String} (signature : Signature sources owner name)
    (setup : Option (OriginalSetup signature)) : Finite.WorkM (Traced signature) :=
  readNestedTracedUsing sources fuel active signature setup none

def readNestedWithSetup (sources : Sources) (fuel : Nat) (active : List SourceCallStack.Frame)
    {owner name : String} (signature : Signature sources owner name)
    (setup : Option (OriginalSetup signature)) : Finite.WorkM (Evaluated signature) := do
  return (← readNestedTraced sources fuel active signature setup).evaluated

/-- The fresh public source-body wrapper retains its original action identity.
Only explicitly supplied exact setup evidence takes the separate path above. -/
def readNested (sources : Sources) (fuel : Nat) (active : List SourceCallStack.Frame)
    {owner name : String} (signature : Signature sources owner name) : Finite.WorkM (Evaluated signature) :=
  readNestedWithSetup sources fuel active signature none

inductive Traversal (sources : Sources) :
    {owner name : String} → (signature : Signature sources owner name) → Traced signature → Type where
  | fresh {owner name : String} {signature : Signature sources owner name} {traced : Traced signature}
      (original : ∃ before after,
        (readNestedTraced sources (SourceTrace.sourceFuel sources) [] signature none).run before = (.ok traced,after)) :
      Traversal sources signature traced
  | prepared {owner name : String} {signature : Signature sources owner name} {traced : Traced signature}
      (setup : OriginalSetup signature)
      (original : ∃ before after,
        (readNestedTraced sources (SourceTrace.sourceFuel sources) [] signature (some setup)).run before =
          (.ok traced,after)) : Traversal sources signature traced
  | named {owner name : String} {signature : Signature sources owner name} {traced : Traced signature}
      (parent : Traversal sources signature traced)
      {event : NamedEvent sources owner} {actual : Evaluated event.target.signature}
      {canonical : actual.summary = event.canonical}
      {sequence : RuntimeCalleeTrace.Sequence sources event.target.resolution.moduleName actual.events}
      (path : RuntimeCalleeTrace.Path traced.evaluated.events (.named event))
      (selected : path.find traced.sequence = some (.named event actual canonical sequence)) :
      Traversal sources event.target.signature ⟨actual,sequence⟩
  | transform {owner name : String} {signature : Signature sources owner name} {traced : Traced signature}
      (parent : Traversal sources signature traced)
      {event : TransformEvent sources owner} {actual : Evaluated event.target.signature}
      {forward : actual.summary = event.forward}
      {sequence : RuntimeCalleeTrace.Sequence sources event.target.resolution.moduleName actual.events}
      (path : RuntimeCalleeTrace.Path traced.evaluated.events (.transform event))
      (selected : path.find traced.sequence = some (.transform event actual forward sequence)) :
      Traversal sources event.target.signature ⟨actual,sequence⟩

structure Checked (sources : Sources) (owner name : String) where
  signature : Signature sources owner name
  traced : Traced signature
  traversed : Traversal sources signature traced

def Checked.evaluated {sources owner name} (checked : Checked sources owner name) : Evaluated checked.signature :=
  checked.traced.evaluated

def Checked.summary {sources owner name} (checked : Checked sources owner name) : Summary checked.signature :=
  checked.evaluated.summary

def Checked.events {sources owner name} (checked : Checked sources owner name) : List (Event sources owner) :=
  checked.evaluated.events

structure Body {sources owner name} (signature : Signature sources owner name) where
  checked : Checked sources owner name
  originalSignature : checked.signature = signature

/-- The only retained callee is the occurrence selected from a checked
ancestor and this exact named call. The parent's verified run is preserved. -/
def readRetainedNamed {sources owner name}
    (caller : Checked sources owner name) {event : NamedEvent sources owner}
    (path : RuntimeCalleeTrace.Path caller.events (.named event)) :
    Finite.WorkM (Body event.target.signature) := do
  Finite.exactWork (Exact.charge (16*path.work))
  match found : path.find caller.traced.sequence with
  | some (.named _ actual _ sequence) =>
    return ⟨⟨event.target.signature,⟨actual,sequence⟩,.named caller.traversed path found⟩,rfl⟩
  | _ => throw .request

def readRetainedTransform {sources owner name}
    (caller : Checked sources owner name) {event : TransformEvent sources owner}
    (path : RuntimeCalleeTrace.Path caller.events (.transform event)) :
    Finite.WorkM (Body event.target.signature) := do
  Finite.exactWork (Exact.charge (16*path.work))
  match found : path.find caller.traced.sequence with
  | some (.transform _ actual _ sequence) =>
    return ⟨⟨event.target.signature,⟨actual,sequence⟩,.transform caller.traversed path found⟩,rfl⟩
  | _ => throw .request

/-- The continuation retains the exact already-checked original signature and
its instantiation/supply context. No equal-width replacement is selected. -/
def readBodyWithSignature {sources owner name} (signature : Signature sources owner name) :
    Finite.WorkM (Body signature) := do
  let summary ← NaturalAffine.witness (readNestedTraced sources (SourceTrace.sourceFuel sources) [] signature none)
  let checked : Checked sources owner name :=
    ⟨signature,summary.val,.fresh (by with_reducible exact summary.property)⟩
  return ⟨checked,rfl⟩

/-- Reuse only an actual original setup for this identical signature. Closed
body evaluation, recursion/stack checks, owner history, effects, row relevance
and every finite basis/computed coverage check all run again. The retained
traversal records this real prepared invocation, not a fictitious fresh run. -/
def readBodyWithOriginalSetup {sources owner name} (signature : Signature sources owner name)
    (setup : OriginalSetup signature) : Finite.WorkM (Body signature) := do
  let evaluated ← NaturalAffine.witness
    (readNestedTraced sources (SourceTrace.sourceFuel sources) [] signature (some setup))
  let checked : Checked sources owner name :=
    ⟨signature,evaluated.val,.prepared setup (by with_reducible exact evaluated.property)⟩
  return ⟨checked,rfl⟩

def readWithSignature {sources owner name} (signature : Signature sources owner name) :
    Finite.WorkM (Checked sources owner name) := do
  return (← readBodyWithSignature signature).checked

def read (sources : Sources) (owner name : String) (arguments : StaticTypes.Arguments := {})
    (original : Option (OrdinarySignature.Original sources owner name) := none) :
    Finite.WorkM (Checked sources owner name) := do
  readWithSignature (← readSignature sources owner name arguments (original := original))

structure InlineArmBody {sources owner} (site : SelectionEvent sources owner) (index : Nat) where
  armIndex : index < site.parsed.arms.length
  arm : SourceSyntax.InlineArm site.parsed ⟨index,armIndex⟩
  result : Outcome sources owner (inlineFrame arm site.target)
  output : Semantics.SourceOwners.Owner
  outputValue : result.value = [.owner output]
  outputType : output.basis = site.target.basis
  complete : owners result.remaining = []
  allocated : result.allocated.map (·.ordinal) = (List.range result.allocated.length).map (site.nextOrdinal+·)
  nextOrdinal : result.nextOrdinal = site.nextOrdinal+result.allocated.length
  unitary : inferredEffect result.events = .unitary
  calls : arm.tree.calls = .ok (result.events.flatMap Event.callOffsets)
  selections : result.events.flatMap Event.qmatchOffsets = QuantumSequence.originalOffsets arm.block.body
  offsets : site.inlineOffsets[index]? =
    some (result.events.flatMap Event.basisOffsets,result.events.flatMap Event.computedOffsets)

/-- Replay the exact selected block using the static bindings and owner issuance
retained at the original event. Both an enclosing function and a nested arm
supply events through the same source evaluator. -/
def readInlineArmBody {sources owner} (site : SelectionEvent sources owner) (index : Nat) :
    Finite.WorkM (InlineArmBody site index) := do
  if armIndex : index < site.parsed.arms.length then
    let written := site.parsed.arms[index]
    Finite.exactWork (Exact.charge (SourceTrace.Meter.syntaxWork written.operation))
    let arm ← adapt (SourceSyntax.readInlineArm site.parsed ⟨index,armIndex⟩)
    let reference := site.selector :: site.held ++ owners site.remaining
    Finite.guard (site.target.ordinal < site.nextOrdinal &&
      reference.all (fun owner => owner.ordinal < site.nextOrdinal && owner.ordinal != site.target.ordinal)) .request
    let (result,_) ← evalWithReader site.signature site.generic site.basis site.computed
      (fun callee => readNestedTraced sources (SourceTrace.sourceFuel sources) [callFrame site.signature] callee none)
      (arm.block.body.length+1) site.naturals reference site.scope site.nextOrdinal (inlineFrame arm site.target) arm.tree {}
    let result ← if arm.implicitResult then do
      Finite.guard (result.value == [.ordinary [.unit] .unit]) .request
      let some cell := result.remaining.find? (fun cell => cell.name == arm.targetName) | throw .request
      Finite.guard (cell.origin == .coherentArmTarget arm.block.opening.span.startByte) .request
      let (value,remaining) ← adapt (SourceRuntimeValues.take arm.targetName result.remaining)
      outcome (inlineFrame arm site.target) value remaining result.allocated result.consumed
        result.nextOrdinal result.tracedEvents result.staticRows
    else pure result
    match outputValue : result.value, originalCalls : arm.tree.calls with
    | [.owner output], .ok offsets =>
      if checked : output.basis = site.target.basis ∧ owners result.remaining = [] ∧
          result.allocated.map (·.ordinal) = (List.range result.allocated.length).map (site.nextOrdinal+·) ∧
          result.nextOrdinal = site.nextOrdinal+result.allocated.length ∧
          inferredEffect result.events = .unitary ∧
          offsets = result.events.flatMap Event.callOffsets ∧
          result.events.flatMap Event.qmatchOffsets = QuantumSequence.originalOffsets arm.block.body ∧
          site.inlineOffsets[index]? =
            some (result.events.flatMap Event.basisOffsets,result.events.flatMap Event.computedOffsets) then
        let ⟨outputType,complete,allocated,nextOrdinal,unitary,calls,selections,offsets⟩ := checked
        return ⟨armIndex,arm,result,output,outputValue,outputType,complete,allocated,nextOrdinal,unitary,
          originalCalls.trans (congrArg Except.ok calls),selections,offsets⟩
      else throw .request
    | _,_ => throw .request
  else throw .request

/-- A native continuation must freshly recover each original callee, using this
same reader and its own nested source coordinates. No flattened event list or
caller-supplied history can stand in for that independent traversal. -/
def readNamedBody {sources caller} (event : NamedEvent sources caller) :
    Finite.WorkM (Body event.target.signature) := do
  let body ← readBodyWithOriginalSetup event.target.signature (originalSetup event.canonical)
  let checked := body.checked
  Finite.exactWork (Exact.charge (16*(valueFields checked.summary.value+
    valueFields event.canonical.value+checked.events.length+
    Raw.OwnerFlow.fields (checked.summary.allocated ++ checked.summary.consumed ++
      event.canonical.allocated ++ event.canonical.consumed)+1)))
  Finite.guard (checked.summary.value == event.canonical.value &&
    checked.summary.consumed == event.canonical.consumed &&
    checked.summary.allocated == event.canonical.allocated &&
    checked.summary.inferredEffect == event.canonical.inferredEffect &&
    checked.summary.generic.inferredEffect == event.canonical.generic.inferredEffect &&
    checked.summary.quantumUse == event.canonical.quantumUse) .request
  return body

def readNamedSource {sources caller} (event : NamedEvent sources caller) :
    Finite.WorkM (Checked sources event.target.resolution.moduleName event.target.resolution.declaration.name) := do
  return (← readNamedBody event).checked

/-- The complete original forward body remains mandatory for a direct group
transform, including under zero powers. The continuation must separately bind
its ordered ports and transformed operator to the actual emitted interval. -/
def readTransformBody {sources caller} (event : TransformEvent sources caller) :
    Finite.WorkM (Body event.target.signature) := do
  let body ← readBodyWithOriginalSetup event.target.signature (originalSetup event.forward)
  let checked := body.checked
  Finite.exactWork (Exact.charge (16*(valueFields checked.summary.value+
    valueFields event.forward.value+checked.events.length+
    Raw.OwnerFlow.fields (checked.summary.allocated ++ checked.summary.consumed ++
      event.forward.allocated ++ event.forward.consumed)+1)))
  Finite.guard (checked.summary.value == event.forward.value &&
    checked.summary.consumed == event.forward.consumed &&
    checked.summary.allocated == event.forward.allocated &&
    checked.summary.inferredEffect == event.forward.inferredEffect &&
    checked.summary.generic.inferredEffect == event.forward.generic.inferredEffect &&
    checked.summary.quantumUse == event.forward.quantumUse) .request
  return body

def readTransformSource {sources caller} (event : TransformEvent sources caller) :
    Finite.WorkM (Checked sources event.target.resolution.moduleName event.target.resolution.declaration.name) := do
  return (← readTransformBody event).checked

/-- A native body plan can retain the original read from the source pass or
independently replay the exact callee. Either form keeps its actual witness. -/
inductive NamedRead {sources caller} (event : NamedEvent sources caller)
    (body : Body event.target.signature) : Type where
  | replayed (original : ∃ before after,(readNamedBody event).run before = (.ok body,after)) :
      NamedRead event body
  | retained {name : String} (parent : Checked sources caller name)
      (path : RuntimeCalleeTrace.Path parent.events (.named event))
      (original : ∃ before after,(readRetainedNamed parent path).run before = (.ok body,after)) :
      NamedRead event body

inductive TransformRead {sources caller} (event : TransformEvent sources caller)
    (body : Body event.target.signature) : Type where
  | replayed (original : ∃ before after,(readTransformBody event).run before = (.ok body,after)) :
      TransformRead event body
  | retained {name : String} (parent : Checked sources caller name)
      (path : RuntimeCalleeTrace.Path parent.events (.transform event))
      (original : ∃ before after,(readRetainedTransform parent path).run before = (.ok body,after)) :
      TransformRead event body

/-- Coherent body calls are source/reference dependencies, not invented runtime
call intervals. A native basis continuation freshly recovers their original
ordinary evaluation and source rows through this same evaluator. -/
def readBasisSource {sources caller} (event : BasisEvent sources caller) :
    Finite.WorkM (Outcome sources caller event.bodyInitial) := do
  let names ← adapt (boundNames event.written.parts.pattern)
  let basis ← SourceBasisBindings.prepare event.signature.instantiation event.generic.basisObligations
  let computed ← SourceComputedBindings.prepare event.signature.instantiation event.generic.computedObligations
  let (body,_) ← evalWithReader event.signature event.generic basis computed
    (fun callee => readNestedTraced sources (SourceTrace.sourceFuel sources) [callFrame event.signature] callee none)
    (event.written.parts.body.length+1) event.naturals
    (event.held ++ owners event.remaining) (names ++ event.scope) event.bodyOrdinal
    event.bodyInitial event.bodyTree {}
  Finite.exactWork (Exact.charge (16*(valueFields body.value+valueFields event.bodyValue+body.events.length+1)))
  Finite.guard (body.value == event.bodyValue && inferredEffect body.events == .unitary &&
    !(body.events.any Event.quantumUse) && body.allocated.isEmpty && body.consumed.isEmpty) .request
  return body

structure BranchBodies {sources caller} (event : BranchEvent sources caller) where
  thenResult : Outcome sources caller event.before
  elseResult : Outcome sources caller event.before
  thenValue : thenResult.value = event.thenArm.value
  elseValue : elseResult.value = event.elseArm.value
  thenEffect : inferredEffect thenResult.events = event.thenArm.inferredEffect
  elseEffect : inferredEffect elseResult.events = event.elseArm.inferredEffect
  thenRemaining : thenResult.remaining = event.thenArm.remaining
  elseRemaining : elseResult.remaining = event.elseArm.remaining
  thenAllocated : thenResult.allocated = event.thenArm.allocated
  elseAllocated : elseResult.allocated = event.elseArm.allocated
  thenConsumed : thenResult.consumed = event.thenArm.consumed
  elseConsumed : elseResult.consumed = event.elseArm.consumed
  thenOrdinal : thenResult.nextOrdinal = event.thenArm.nextOrdinal
  elseOrdinal : elseResult.nextOrdinal = event.elseArm.nextOrdinal
  thenBasis : thenResult.events.flatMap Event.basisOffsets = event.thenArm.basisOffsets
  elseBasis : elseResult.events.flatMap Event.basisOffsets = event.elseArm.basisOffsets
  thenComputed : thenResult.events.flatMap Event.computedOffsets = event.thenArm.computedOffsets
  elseComputed : elseResult.events.flatMap Event.computedOffsets = event.elseArm.computedOffsets

/-- Both original branches are recovered under the same original environment.
The second branch uses a disjoint issued-identity interval; no condition value
selects or suppresses an original effect, type check or owner obligation. -/
def readBranchSource {sources caller} (event : BranchEvent sources caller) :
    Finite.WorkM (BranchBodies event) := do
  let readCallee := fun {owner name} (callee : Signature sources owner name) =>
    readNestedTraced sources (SourceTrace.sourceFuel sources) [callFrame event.signature] callee none
  let basis ← SourceBasisBindings.prepare event.signature.instantiation event.generic.basisObligations
  let computed ← SourceComputedBindings.prepare event.signature.instantiation event.generic.computedObligations
  let (left,_) ← evalWithReader event.signature event.generic basis computed readCallee
    (event.written.parts.thenBody.length+1) event.naturals event.held event.scope event.nextOrdinal
    event.before event.thenArm.tree {}
  let (right,_) ← evalWithReader event.signature event.generic basis computed readCallee
    (event.written.parts.elseBody.length+1) event.naturals event.held event.scope left.nextOrdinal
    event.before event.elseArm.tree {}
  Finite.exactWork (Exact.charge (32*(valueFields left.value+valueFields right.value+
    valueFields event.thenArm.value+valueFields event.elseArm.value+left.events.length+right.events.length+
    environmentCells left.remaining+environmentCells right.remaining+
    environmentCells event.thenArm.remaining+environmentCells event.elseArm.remaining+
    Raw.OwnerFlow.fields (left.allocated ++ right.allocated ++ left.consumed ++ right.consumed ++
      event.thenArm.allocated ++ event.elseArm.allocated ++ event.thenArm.consumed ++ event.elseArm.consumed)+1)))
  if checked : left.value = event.thenArm.value ∧ right.value = event.elseArm.value ∧
      inferredEffect left.events = event.thenArm.inferredEffect ∧
      inferredEffect right.events = event.elseArm.inferredEffect ∧
      left.remaining = event.thenArm.remaining ∧ right.remaining = event.elseArm.remaining ∧
      left.allocated = event.thenArm.allocated ∧ right.allocated = event.elseArm.allocated ∧
      left.consumed = event.thenArm.consumed ∧ right.consumed = event.elseArm.consumed ∧
      left.nextOrdinal = event.thenArm.nextOrdinal ∧ right.nextOrdinal = event.elseArm.nextOrdinal ∧
      left.events.flatMap Event.basisOffsets = event.thenArm.basisOffsets ∧
      right.events.flatMap Event.basisOffsets = event.elseArm.basisOffsets ∧
      left.events.flatMap Event.computedOffsets = event.thenArm.computedOffsets ∧
      right.events.flatMap Event.computedOffsets = event.elseArm.computedOffsets then
    let ⟨thenValue,elseValue,thenEffect,elseEffect,thenRemaining,elseRemaining,thenAllocated,
      elseAllocated,thenConsumed,elseConsumed,thenOrdinal,elseOrdinal,thenBasis,elseBasis,thenComputed,elseComputed⟩ := checked
    return ⟨left,right,thenValue,elseValue,thenEffect,elseEffect,thenRemaining,elseRemaining,
      thenAllocated,elseAllocated,thenConsumed,elseConsumed,thenOrdinal,elseOrdinal,thenBasis,elseBasis,thenComputed,elseComputed⟩
  else throw .request

structure StaticBody {sources caller} (event : StaticEvent sources caller) where
  result : Outcome sources caller event.before
  value : result.value = event.selected.2.value
  remaining : result.remaining = event.selected.2.remaining
  allocated : result.allocated = event.selected.2.allocated
  consumed : result.consumed = event.selected.2.consumed
  nextOrdinal : result.nextOrdinal = event.selected.2.nextOrdinal
  effect : inferredEffect result.events = event.selected.2.inferredEffect
  quantumUse : result.events.any Event.quantumUse = event.selected.2.quantumUse
  basis : result.events.flatMap Event.basisOffsets = event.selected.2.basisOffsets
  computed : result.events.flatMap Event.computedOffsets = event.selected.2.computedOffsets

/-- Static selection contributes no runtime condition or phi. Its selected
original child is freshly traversed in the containing block, while the retained
whole original generic judgment checks both source arms independently. -/
def readStaticSource {sources caller} (event : StaticEvent sources caller) :
    Finite.WorkM (StaticBody event) := do
  let basis ← SourceBasisBindings.prepare event.signature.instantiation event.generic.basisObligations
  let computed ← SourceComputedBindings.prepare event.signature.instantiation event.generic.computedObligations
  let (result,_) ← evalWithReader event.signature event.generic basis computed
    (fun callee => readNestedTraced sources (SourceTrace.sourceFuel sources) [callFrame event.signature] callee none)
    (event.selected.1.length+1) event.selection.naturals event.held event.scope event.nextOrdinal
    event.before event.selected.2.tree {}
  Finite.exactWork (Exact.charge (32*(valueFields result.value+valueFields event.selected.2.value+
    environmentCells result.remaining+environmentCells event.selected.2.remaining+
    result.events.length+Raw.OwnerFlow.fields (result.allocated ++ result.consumed ++
      event.selected.2.allocated ++ event.selected.2.consumed)+1)))
  if checked : result.value = event.selected.2.value ∧ result.remaining = event.selected.2.remaining ∧
      result.allocated = event.selected.2.allocated ∧ result.consumed = event.selected.2.consumed ∧
      result.nextOrdinal = event.selected.2.nextOrdinal ∧
      inferredEffect result.events = event.selected.2.inferredEffect ∧
      result.events.any Event.quantumUse = event.selected.2.quantumUse ∧
      result.events.flatMap Event.basisOffsets = event.selected.2.basisOffsets ∧
      result.events.flatMap Event.computedOffsets = event.selected.2.computedOffsets then
    let ⟨value,remaining,allocated,consumed,nextOrdinal,effect,quantumUse,basis,computed⟩ := checked
    return ⟨result,value,remaining,allocated,consumed,nextOrdinal,effect,quantumUse,basis,computed⟩
  else throw .request

structure MatchBodies {sources caller} (event : MatchEvent sources caller) where
  results : List (Outcome sources caller event.before)
  original : results.map Outcome.description = event.arms.map (fun arm => arm.2.description)

/-- Every ordinary match arm is freshly traversed at its original slice with
the same pre-environment. No known constructor suppresses an inactive arm's
effect, source row, owner, measurement history or native body obligation. -/
def readMatchSource {sources caller} (event : MatchEvent sources caller) :
    Finite.WorkM (MatchBodies event) := do
  let basis ← SourceBasisBindings.prepare event.signature.instantiation event.generic.basisObligations
  let computed ← SourceComputedBindings.prepare event.signature.instantiation event.generic.computedObligations
  let (results,_) ← event.arms.foldlM (fun (results,ordinal) arm => do
    let (result,_) ← evalWithReader event.signature event.generic basis computed
      (fun callee => readNestedTraced sources (SourceTrace.sourceFuel sources) [callFrame event.signature] callee none)
      (arm.1.length+1) event.naturals event.held event.scope ordinal event.before arm.2.tree {}
    return (results ++ [result],result.nextOrdinal))
    (([] : List (Outcome sources caller event.before)),event.nextOrdinal)
  Finite.exactWork (Exact.charge (64*((results.map fun result => valueFields result.value+
    environmentCells result.remaining+result.events.length+
    Raw.OwnerFlow.fields (result.allocated ++ result.consumed)).sum+1)))
  if original : results.map Outcome.description = event.arms.map (fun arm => arm.2.description) then
    return ⟨results,original⟩
  else throw .request

structure ComputedBody {sources caller} (event : ComputedEvent sources caller) where
  result : Outcome sources caller event.initial.environment
  original : result.description = event.body.description

/-- Recover the exact original scoped use body, including its full owner
frame, ordinary expressions and nested source obligations. This read supplies
no protected diagonal or certified computed-relation equation. -/
def readComputedSource {sources caller} (event : ComputedEvent sources caller) :
    Finite.WorkM (ComputedBody event) := do
  let basis ← SourceBasisBindings.prepare event.signature.instantiation event.generic.basisObligations
  let (result,_) ← evalWithReader event.signature event.generic basis event.bindings
    (fun callee => readNestedTraced sources (SourceTrace.sourceFuel sources) [callFrame event.signature] callee none)
    (event.written.parts.body.length+1) event.naturals
    (event.held ++ owners event.before ++ event.initial.heldData)
    (SourceRuntimeComputed.names event.written ++ event.scope) event.initial.nextOrdinal
    event.initial.environment event.body.tree {}
  Finite.exactWork (Exact.charge (64*(valueFields result.value+valueFields event.body.value+
    environmentCells result.remaining+environmentCells event.body.remaining+result.events.length+
    Raw.OwnerFlow.fields (result.allocated ++ result.consumed ++ event.body.allocated ++ event.body.consumed)+1)))
  if original : result.description = event.body.description then return ⟨result,original⟩
  else throw .request

/-- The predicate is an original total classical body with one explicit exact
basis parameter. Its complete finite table still needs independent agreement
with the actual native compute/uncompute operation. -/
def readComputedPredicateBody {sources caller} (event : ComputedEvent sources caller) :
    Finite.WorkM (Body event.predicate.target.signature) := do
  let body ← readBodyWithOriginalSetup event.predicate.target.signature (originalSetup event.predicate.canonical)
  Finite.exactWork (Exact.charge (32*(valueFields body.checked.summary.value+
    valueFields event.predicate.canonical.value+body.checked.events.length+1)))
  Finite.guard (body.checked.summary.value == event.predicate.canonical.value &&
    body.checked.summary.allocated.isEmpty && body.checked.summary.consumed.isEmpty &&
    !body.checked.summary.generic.quantumUse) .request
  return body

theorem Checked.effectAssertion {sources owner name} (checked : Checked sources owner name) :
    SourceEffect.permits checked.signature.original.parsedHeader.effect checked.summary.inferredEffect = true :=
  checked.summary.asserted

theorem Checked.completeOwnerHistory {sources owner name} (checked : Checked sources owner name) :
    (owners checked.summary.initial ++ checked.summary.allocated).Perm
      (valueOwners checked.summary.value ++ checked.summary.consumed) := checked.summary.balanced

theorem Checked.unitaryNoObservation {sources owner name} (checked : Checked sources owner name)
    (annotation : checked.signature.original.parsedHeader.effect = some .unitary)
    (event : Event sources owner) (member : event ∈ checked.events) : event.effect ≠ .observe := by
  have pureEffect : checked.summary.inferredEffect = .unitary :=
    SourceEffect.unitary_permits _ (by simpa only [annotation] using checked.summary.asserted)
  have bound := SourceEffect.member_accumulate Event.effect checked.events .unitary event member
  change SourceEffect.rank event.effect ≤ SourceEffect.rank (inferredEffect checked.events) at bound
  have inferred : inferredEffect checked.events = checked.summary.inferredEffect := checked.evaluated.inferred
  rw [inferred,pureEffect] at bound
  intro observed
  simp [observed,SourceEffect.rank] at bound

end QleisliKernel.SourceTypes.SourceRuntimeTrace
