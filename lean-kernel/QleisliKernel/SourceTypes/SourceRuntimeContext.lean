import QleisliKernel.SourceTypes.RuntimeGenericAnalysis
import QleisliKernel.SourceTypes.SourceRuntimeValues
import QleisliKernel.SourceTypes.SourceRuntimePrimitive
import QleisliKernel.SourceTypes.SourceTrace
import QleisliKernel.SourceTypes.StaticRuntimeSignature
import QleisliKernel.SourceTypes.SourceOperationApplication
import QleisliKernel.SourceTypes.SourceBasisFunction
import QleisliKernel.SourceTypes.SourceRuntimeBranches
import QleisliKernel.SourceTypes.SourceRuntimeTransformPorts
import QleisliKernel.SourceTypes.SourceBasisBindings
import QleisliKernel.SourceTypes.SourceStaticSelection
import QleisliKernel.SourceTypes.SourceStaticFold
import QleisliKernel.SourceTypes.SourceMatchLabels
import QleisliKernel.SourceTypes.SourceRuntimeMatching
import QleisliKernel.SourceTypes.SourceRuntimeComputed
import QleisliKernel.SourceTypes.SourceComputedBindings
import QleisliKernel.SourceTypes.SourceRegisterApplication
import QleisliKernel.SourceTypes.SourceRuntimeAccess

/-! Original mixed runtime signatures, call targets and owner/effect histories.
Runtime metadata grants no native execution or qmatch arm capability. The actual
body traversal and native history/equation continuations remain distinct.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.SourceTypes.SourceRuntimeContext
open QleisliKernel QleisliKernel.SourceTypes
open SourceRuntimeValues

structure Signature (sources : Sources) (owner name : String) where
  arguments : StaticTypes.Arguments
  checked : StaticRuntimeSignature.Checked sources owner name arguments
  context : StaticOperation.Context
  operations : StaticOperation.ArgumentsCheckedWithInstantiation
    (.static arguments checked.environment rfl) context

def Signature.original {sources owner name} (signature : Signature sources owner name) :=
  signature.checked.original

def Signature.parameters {sources owner name} (signature : Signature sources owner name) :=
  signature.checked.parameters

def Signature.result {sources owner name} (signature : Signature sources owner name) :=
  signature.checked.result

def Signature.staticNames {sources owner name} (signature : Signature sources owner name) : List String :=
  signature.checked.environment.numeric.original.header.formals.map (·.name)

def Signature.instantiation {sources owner name} (signature : Signature sources owner name) :
    StaticInstantiation.Checked signature.original :=
  .static signature.arguments signature.checked.environment rfl

def Signature.naturals {sources owner name} (signature : Signature sources owner name) :
    Finite.WorkM (PhaseApplication.Naturals sources) :=
  PhaseApplication.prepareWithInstantiation signature.instantiation

def Signature.operationNames {sources owner name} (signature : Signature sources owner name) : List String :=
  signature.instantiation.operationNames

def Signature.supply {sources owner name} (signature : Signature sources owner name) :
    StaticOperation.Supply signature.instantiation := ⟨signature.context,signature.operations⟩

structure WithPrepared {sources owner name arguments}
    (checked : StaticRuntimeSignature.Checked sources owner name arguments) (context : StaticOperation.Context)
    (actuals : List (Sigma (StaticOperation.Actual sources context))) where
  signature : Signature sources owner name
  originalArguments : signature.arguments = arguments
  originalChecked : HEq signature.checked checked
  originalContext : signature.context = context
  originalActuals : HEq signature.operations.actuals actuals

/-- Rebind the original formal obligations to the same checked actual receipts.
Their per-occurrence supply authority is never reconstructed in the callee. -/
def fromPreparedWithArguments {sources owner name arguments}
    (checked : StaticRuntimeSignature.Checked sources owner name arguments) (context : StaticOperation.Context)
    (actuals : List (Sigma (StaticOperation.Actual sources context)))
    (catalogue : Option (GenericCatalogue.Checked sources) := none) :
    Finite.WorkM (WithPrepared checked context actuals) := do
  let instantiation : StaticInstantiation.Checked checked.original := .static arguments checked.environment rfl
  let operations ← StaticOperation.checkArgumentsFromWithActuals instantiation context actuals catalogue
  let signature : Signature sources owner name := ⟨arguments,checked,context,operations.val⟩
  return ⟨signature,rfl,HEq.rfl,rfl,heq_of_eq operations.property⟩

def readSignature (sources : Sources) (owner name : String) (arguments : StaticTypes.Arguments)
    (context : StaticOperation.Context := .external)
    (catalogue : Option (GenericCatalogue.Checked sources) := none)
    (original : Option (OrdinarySignature.Original sources owner name) := none) :
    Finite.WorkM (Signature sources owner name) := do
  let checked ← match original with
    | none => do
      StaticRuntimeSignature.prepareWithArguments sources owner name arguments
        (catalogue.map (·.originals)) (catalogue.map (·.helpers))
    | some original => do
      let header ← StaticHeaders.readOriginal original
      let helpers ← match catalogue with
        | some catalogue => pure catalogue.helpers
        | none => NaturalHelpers.read sources
      StaticRuntimeSignature.fromEnvironment
        (← StaticTypes.prepareOriginalWithObligations header arguments helpers (catalogue.map (·.originals)))
  let instantiation : StaticInstantiation.Checked checked.original := .static arguments checked.environment rfl
  let operations ← StaticOperation.checkArgumentsWithInstantiation instantiation context catalogue
  return ⟨arguments,checked,context,operations⟩

def Signature.sourceRows {sources owner name} (signature : Signature sources owner name) :
    List (String × String) := signature.checked.sourceRows ++ signature.operations.sourceRows

/-- The supply context comes from the original source/host selection. It is
never replaced by the provider's module merely to recheck its body. -/
structure CoreBinding {sources owner name} (core : QuantumSignatureCore.Checked sources owner name)
    (context : StaticOperation.Context)
    (supply : StaticOperation.ArgumentsCheckedWithInstantiation core.instantiation context) where
  signature : Signature sources owner name
  source : signature.original.source = core.original.source
  declaration : signature.original.declaration = core.original.declaration
  header : signature.original.occurrence.header = core.original.occurrence.header
  body : signature.original.occurrence.body = core.original.occurrence.body
  opening : signature.original.occurrence.openBrace = core.original.occurrence.openBrace
  closing : signature.original.occurrence.closeBrace = core.original.occurrence.closeBrace
  bases : signature.arguments.bases = core.staticArguments.bases
  naturals : signature.arguments.naturals = core.staticArguments.naturals
  operations : signature.arguments.operations = core.staticArguments.operations
  inputTrees : signature.parameters.map (·.tree) = core.inputs.map Semantics.RuntimeType.owner
  outputOwners : Semantics.RuntimeType.ownerBases signature.result.tree = some core.outputs
  sameContext : signature.context = context
  sameActuals : HEq signature.operations.actuals supply.actuals

/-- A static core already retains the independently checked original numeric
environment, including every actual and ordered premise. Read the full mixed
types and conditions from that exact environment rather than preparing it a
second time. A closed core has no such environment and keeps its original
preparation path. Neither branch substitutes an operation graph or supplier. -/
private def runtimeFromCore {sources owner name}
    (core : QuantumSignatureCore.Checked sources owner name)
    (catalogue : Option (GenericCatalogue.Checked sources)) :
    Finite.WorkM (StaticRuntimeSignature.Checked sources owner name core.staticArguments) := do
  match original : core.instantiation with
  | .closed _ =>
    StaticRuntimeSignature.prepareWithArguments sources owner name core.staticArguments
      (catalogue.map (·.originals)) (catalogue.map (·.helpers))
  | .static arguments environment _ =>
    let checked ← StaticRuntimeSignature.fromEnvironment environment
    have sameArguments : core.staticArguments = arguments := by
      change StaticInstantiation.Checked.arguments core.instantiation = arguments
      rw [original]
      rfl
    return sameArguments.symm ▸ checked

def fromQuantumCore {sources owner name} (core : QuantumSignatureCore.Checked sources owner name)
    (context : StaticOperation.Context)
    (supply : StaticOperation.ArgumentsCheckedWithInstantiation core.instantiation context) :
    Finite.WorkM (CoreBinding core context supply) := do
  let checked ← runtimeFromCore core supply.catalogue
  let prepared ← fromPreparedWithArguments checked context supply.actuals supply.catalogue
  let signature := prepared.signature
  -- Both readers retain the unique original at this sources/owner/name.
  -- The prepared signature also retains the exact arguments and supplier.
  have original : signature.original = core.original :=
    signature.original.sameSource core.original
  let arguments := prepared.originalArguments
  Finite.exactWork (Exact.charge (16*(
    Raw.OwnerFlow.fields (core.inputs.zipIdx.map fun (basis,index) => ⟨index,basis⟩)+
    Raw.OwnerFlow.fields (core.outputs.zipIdx.map fun (basis,index) => ⟨index,basis⟩)+1)))
  if inputTrees : signature.parameters.map (·.tree) = core.inputs.map Semantics.RuntimeType.owner then
    if outputOwners : Semantics.RuntimeType.ownerBases signature.result.tree = some core.outputs then
      return ⟨signature,congrArg (·.source) original,congrArg (·.declaration) original,
        congrArg (·.occurrence.header) original,congrArg (·.occurrence.body) original,
        congrArg (·.occurrence.openBrace) original,congrArg (·.occurrence.closeBrace) original,
        congrArg (·.bases) arguments,congrArg (·.naturals) arguments,congrArg (·.operations) arguments,
        inputTrees,outputOwners,prepared.originalContext,prepared.originalActuals⟩
    else throw .request
  else throw .request

structure Target (sources : Sources) (caller : String) (scope : List String)
    (tokens : List LocatedToken) where
  callerName : String
  callerSignature : Signature sources caller callerName
  naturals : PhaseApplication.Naturals sources
  written : StaticApplication.Syntax tokens
  candidate : CallName.Checked sources caller scope written.callee
  resolution : Resolved
  selected : QuantumSignature.candidateResolution candidate = some resolution
  operationReader : StaticApplication.OperationReader
  actuals : StaticApplication.Checked callerSignature.instantiation naturals.helpers.val
    naturals.environment scope operationReader written resolution.moduleName resolution.declaration.name
  operationActuals : SourceOperation.ApplicationActuals actuals callerSignature.supply
  signature : Signature sources resolution.moduleName resolution.declaration.name
  arguments : signature.arguments = actuals.arguments
  original : signature.original.source = resolution.source ∧
    signature.original.declaration = resolution.declaration
  originalActuals : actuals.target.envelope.source = signature.original.source ∧
    actuals.target.envelope.declaration = signature.original.declaration
  supplierContext : signature.context = .source caller
  supplierActuals : HEq signature.operations.actuals operationActuals.actuals

/-- The graphs bound in the named callee are the same graphs read from the
caller's ordered argument slices. Each retained source slice carries its own
original formal ordinal and checked assertion markers. -/
theorem Target.originalOperationActuals {sources caller scope tokens}
    (target : Target sources caller scope tokens) :
    HEq target.signature.operations.actuals
      (target.operationActuals.sourceActuals.map SourceOperation.ActualSource.native) :=
  target.supplierActuals.trans (heq_of_eq target.operationActuals.sameActuals)

private theorem operationSlot {α β : Type} (type : α = β) {left : List α} {right : List β}
    (same : HEq left right) (index : Nat) : HEq left[index]? right[index]? := by
  subst β
  cases eq_of_heq same
  rfl

theorem Target.originalOperationAt {sources caller scope tokens}
    (target : Target sources caller scope tokens) (index : Fin target.operationActuals.sourceActuals.length) :
    HEq target.signature.operations.actuals[index.val]?
      (some (target.operationActuals.sourceActuals[index].native)) := by
  have type := congrArg (fun ctx => Sigma (StaticOperation.Actual sources ctx)) target.supplierContext
  have same := operationSlot type target.originalOperationActuals index.val
  simp only [List.getElem?_map,List.getElem?_eq_getElem index.isLt,Option.map_some] at same
  exact same

structure WithWritten {sources caller scope tokens} (written : StaticApplication.Syntax tokens) where
  target : Target sources caller scope tokens
  originalWritten : target.written = written

def readTargetWithWritten {sources caller callerName scope tokens}
    (callerSignature : Signature sources caller callerName) (naturals : PhaseApplication.Naturals sources)
    (written : StaticApplication.Syntax tokens)
    (candidate : CallName.Checked sources caller scope written.callee)
    (access : List AccessSyntax.MarkedSlot := [])
    (reachable : Option (RuntimeGenericAnalysis.Reachable sources) := none) :
    Finite.WorkM (WithWritten (sources := sources) (caller := caller) (scope := scope) written) := do
  match selected : QuantumSignature.candidateResolution candidate with
  | none => throw .request
  | some resolution =>
    let operationReader := SourceOperation.buildWithInstantiation callerSignature.instantiation
      naturals.helpers.val naturals.environment scope naturals.generic 65
    let readHeader := StaticHeaders.read sources resolution.moduleName resolution.declaration.name
      callerSignature.instantiation.originals
    let targetHeader ← match reachable with
      | none => readHeader
      | some bodies => do
        match ← bodies.find resolution.moduleName resolution.declaration.name with
        | none => readHeader
        | some entry => pure entry.header
    let actualsWithState ← StaticApplication.readWithTargetAndState callerSignature.instantiation naturals.helpers.val
      naturals.environment scope written targetHeader operationReader naturals.generic
    let actuals := actualsWithState.val
    let operationActuals ← SourceOperation.checkApplicationActualsWithBuilder actuals callerSignature.supply (by
      change SourceOperation.buildWithInstantiation callerSignature.instantiation naturals.helpers.val
          naturals.environment scope naturals.generic 65 =
        SourceOperation.buildWithInstantiation callerSignature.instantiation naturals.helpers.val
          naturals.environment scope actualsWithState.val.genericState 65
      rw [actualsWithState.property])
    let helpers : NaturalHelpers.Checked sources := ⟨naturals.helpers.val,naturals.helpers.property⟩
    let environment ← StaticTypes.prepareOriginalWithObligations actuals.target actuals.arguments helpers
      (callerSignature.operations.catalogue.map (·.originals))
    let checked ← StaticRuntimeSignature.fromEnvironment environment access
    let prepared ← fromPreparedWithArguments checked (.source caller) operationActuals.actuals callerSignature.operations.catalogue
    let signature := prepared.signature
    if arguments : signature.arguments = actuals.arguments then
      if original : signature.original.source = resolution.source ∧
          signature.original.declaration = resolution.declaration then
        if originalActuals : actuals.target.envelope.source = signature.original.source ∧
            actuals.target.envelope.declaration = signature.original.declaration then
          return ⟨⟨callerName,callerSignature,naturals,written,candidate,resolution,selected,
            operationReader,actuals,operationActuals,signature,arguments,original,originalActuals,
            prepared.originalContext,prepared.originalActuals⟩,rfl⟩
        else throw .request
      else throw .request
    else throw .request

def readTarget {sources caller callerName scope tokens}
    (callerSignature : Signature sources caller callerName) (naturals : PhaseApplication.Naturals sources)
    (written : StaticApplication.Syntax tokens)
    (candidate : CallName.Checked sources caller scope written.callee)
    (access : List AccessSyntax.MarkedSlot := [])
    (reachable : Option (RuntimeGenericAnalysis.Reachable sources) := none) :
    Finite.WorkM (Target sources caller scope tokens) := do
  return (← readTargetWithWritten callerSignature naturals written candidate access reachable).target

def Target.sourceRows {sources caller scope tokens} (target : Target sources caller scope tokens) :
    List (String × String) :=
  target.naturals.sourceRows ++ target.signature.sourceRows ++ target.operationActuals.rows ++
    target.actuals.actuals.flatMap (·.sourceRows) ++ ResolutionProvenance.sourceRows target.resolution

structure Summary {sources owner name} (signature : Signature sources owner name) where
  patterns : List (List String)
  parameters : QuantumOperands.parameterPatterns signature.original = .ok patterns
  parameterValues : List Value
  nextOwner : Nat
  nextOrdinary : Nat
  valuesRead : seedValues signature.parameters = .ok (parameterValues,nextOwner,nextOrdinary)
  initial : Environment
  seeded : seed patterns parameterValues = .ok initial
  tree : SourceSyntax.Tree signature.original.occurrence.body
  parsed : SourceSyntax.read (signature.original.occurrence.body.length+1) 0 true
    signature.original.occurrence.body = .ok tree
  reachable : Option (RuntimeGenericAnalysis.Reachable sources)
  generic : RuntimeGenericAnalysis.Checked signature.original
  genericRead : ∃ before after,
    (RuntimeGenericAnalysis.readParsed signature.instantiation tree parsed signature.operations.catalogue reachable).run before =
      (.ok generic,after)
  originalAsserted : SourceEffect.permits signature.original.parsedHeader.effect generic.inferredEffect = true
  basis : SourceBasisBindings.Checked signature.instantiation generic.basisObligations
  computed : SourceComputedBindings.Checked signature.instantiation generic.computedObligations
  value : Value
  remaining : Environment
  allocated : List Semantics.SourceOwners.Owner
  consumed : List Semantics.SourceOwners.Owner
  nextOrdinal : Nat
  issued : allocated.map (·.ordinal) = (List.range allocated.length).map (nextOwner+·)
  ordinalCount : nextOrdinal = nextOwner+allocated.length
  complete : owners remaining = []
  balanced : (owners initial ++ allocated).Perm (valueOwners value ++ consumed)
  typed : typeOf value = signature.result.tree
  inferredEffect : Semantics.Raw.Effect
  asserted : SourceEffect.permits signature.original.parsedHeader.effect inferredEffect = true
  quantumUse : Bool
  publicQuantum : signature.original.declaration.isPublic = true → quantumUse = true →
    signature.original.parsedHeader.effect.isSome = true
  staticRows : List (String × String)

structure NamedEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  call : CallSyntax.Checked tokens
  scope : List String
  target : Target sources caller scope call.call.callee
  canonical : Summary target.signature
  arguments : List Value
  matched : arguments.map typeOf = target.signature.parameters.map (·.tree)
  inputOwners : List Semantics.SourceOwners.Owner
  inputs : inputOwners = arguments.flatMap valueOwners
  allocated : List Semantics.SourceOwners.Owner
  ownerMap : List Semantics.SourceOwners.Owner
  mapping : ownerMap = inputOwners ++ allocated
  value : Value
  transported : transport ⟨caller,target.callerName,call.calleeOffset⟩ ownerMap
    (arguments.flatMap ordinary) canonical.value = .ok value
  consumed : List Semantics.SourceOwners.Owner
  consumedRead : canonical.consumed.mapM (mappedOwner ownerMap) = .ok consumed
  held : List Semantics.SourceOwners.Owner
  remaining : Environment

def NamedEvent.effect {sources caller} (event : NamedEvent sources caller) : Semantics.Raw.Effect :=
  SourceEffect.visible caller event.target.resolution.moduleName
    event.target.signature.original.declaration.isPublic
    event.target.signature.original.parsedHeader.effect event.canonical.generic.inferredEffect

def primitive {sources caller scope tokens}
    (candidate : CallName.Checked sources caller scope tokens) : Option CallName.Primitive :=
  match candidate.decision with | .primitive _ _ _ _ _ _ kind _ => some kind | _ => none

def primitiveEffect : CallName.Primitive → Semantics.Raw.Effect
  | .measureZ | .discard => .observe
  | _ => .unitary

structure PrimitiveEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  call : CallSyntax.Checked tokens
  scope : List String
  written : StaticApplication.Syntax call.call.callee
  candidate : CallName.Checked sources caller scope written.callee
  kind : CallName.Primitive
  selected : primitive candidate = some kind
  arguments : List Value
  value : Value
  allocated : List Semantics.SourceOwners.Owner
  consumed : List Semantics.SourceOwners.Owner
  nextOrdinal : Nat
  held : List Semantics.SourceOwners.Owner
  remaining : Environment
  /-- The same original successful evaluation, retained only for its result
  properties. The enclosing body read authenticates the actual function name. -/
  evaluated : ∃ (callerName : String) (initialOrdinal : Nat),
    SourceRuntimePrimitive.apply kind ⟨caller,callerName,call.calleeOffset⟩ arguments initialOrdinal =
      .ok (value,allocated,consumed,nextOrdinal)

structure RegisterEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  call : CallSyntax.Checked tokens
  scope : List String
  naturals : PhaseApplication.Naturals sources
  written : StaticApplication.Syntax call.call.callee
  candidate : CallName.Checked sources caller scope written.callee
  kind : CallName.Primitive
  selected : primitive candidate = some kind
  application : SourceRegisterApplication.Checked sources caller naturals scope written kind
  arguments : List Value
  nextOrdinal : Nat
  value : Value
  allocated : List Semantics.SourceOwners.Owner
  consumed : List Semantics.SourceOwners.Owner
  afterOrdinal : Nat
  applied : SourceRegisterApplication.apply kind (application.arguments.map (·.value)) arguments nextOrdinal =
    .ok (value,allocated,consumed,afterOrdinal)
  held : List Semantics.SourceOwners.Owner
  remaining : Environment

structure PhaseEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  call : CallSyntax.Checked tokens
  scope : List String
  naturals : PhaseApplication.Naturals sources
  application : PhaseApplication.Checked sources caller naturals scope call
  operand : Semantics.SourceOwners.Owner
  bit : operand.basis = [.bit]
  held : List Semantics.SourceOwners.Owner
  remaining : Environment

structure BasisEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  written : SourceControlSyntax.CheckedBasis tokens
  callerName : String
  signature : Signature sources caller callerName
  generic : RuntimeGenericAnalysis.Checked signature.original
  naturals : PhaseApplication.Naturals sources
  scope : List String
  input : Semantics.SourceOwners.Owner
  ordinaryBefore : Environment
  bodyInitial : Environment
  bodyOrdinal : Nat
  bodyTree : SourceSyntax.Tree written.parts.body
  bodyValue : Value
  inputTypes : List Semantics.FiniteCarrier.Basis
  outputBasis : Semantics.FiniteCarrier.Basis
  binding : SourceBasisBindings.ActiveAt signature.instantiation generic.basisObligations written.parts.keyword.span.startByte
  inputType : binding.ports.input = input.basis
  outputType : binding.ports.output = outputBasis
  function : SourceBasisFunction.Checked input.basis outputBasis inputTypes bodyValue
  bodySeeded : SourceRuntimeValues.bind (written.parts.pattern.map (·.text)) function.bound ordinaryBefore
    (.basis written.parts.keyword.span.startByte) = .ok bodyInitial
  bodyCalls : List Nat
  originalCalls : bodyTree.calls = .ok bodyCalls
  bodyEffect : Semantics.Raw.Effect
  pureBody : bodyEffect = .unitary
  bodyQuantum : Bool
  classicalBody : bodyQuantum = false
  output : Semantics.SourceOwners.Owner
  held : List Semantics.SourceOwners.Owner
  remaining : Environment
  staticRows : List (String × String)

structure Arm (sources : Sources) (caller : String) (before : Environment) (tokens : List LocatedToken) where
  tree : SourceSyntax.Tree tokens
  value : Value
  remaining : Environment
  allocated : List Semantics.SourceOwners.Owner
  consumed : List Semantics.SourceOwners.Owner
  nextOrdinal : Nat
  balanced : (owners before ++ allocated).Perm (valueOwners value ++ owners remaining ++ consumed)
  inferredEffect : Semantics.Raw.Effect
  quantumUse : Bool
  staticRows : List (String × String)
  calls : List Nat
  originalCalls : tree.calls = .ok calls
  basisOffsets : List Nat
  computedOffsets : List Nat

structure ComputedPredicate (sources : Sources) (caller : String) (scope : List String)
    (reference : SourceComputedSyntax.Reference) (basis : Semantics.FiniteCarrier.Basis) where
  target : Target sources caller scope reference.argument.tokens
  canonical : Summary target.signature
  classical : target.signature.original.parsedHeader.ordinaryOnly = true
  input : target.signature.parameters.map (·.tree) = [Semantics.RuntimeType.ordinary basis]
  output : target.signature.result.tree = Semantics.RuntimeType.ordinary [.bit]
  pure : canonical.generic.quantumUse = false

inductive ComputedLogical {sources caller callerName} (signature : Signature sources caller callerName)
    (naturals : PhaseApplication.Naturals sources) (scope : List String) (basis : Semantics.FiniteCarrier.Basis) :
    Option SourceComputedSyntax.Reference → Type where
  | protectedScope : ComputedLogical signature naturals scope basis none
  | certified {reference : SourceComputedSyntax.Reference}
      (operation : SourceOperation.CheckedWithInstantiation signature.instantiation naturals.helpers.val
        naturals.environment scope reference.argument.tokens)
      (applicable : operation.graph.root.paths.applicable = true)
      (input : operation.graph.root.input = basis) (output : operation.graph.root.output = basis)
      (unitary : operation.graph.root.effect = .unitary) :
      ComputedLogical signature naturals scope basis (some reference)

def ComputedLogical.sourceRows {sources caller callerName signature naturals scope basis reference} :
    @ComputedLogical sources caller callerName signature naturals scope basis reference → List (String × String)
  | .protectedScope => []
  | .certified operation .. => operation.rows

structure ComputedEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  written : SourceComputedSyntax.Checked tokens
  callerName : String
  signature : Signature sources caller callerName
  generic : RuntimeGenericAnalysis.Checked signature.original
  bindings : SourceComputedBindings.Checked signature.instantiation generic.computedObligations
  binding : SourceBasisBindings.ActiveAt signature.instantiation
    (generic.computedObligations.map SourceComputedBindings.port) (SourceRuntimeComputed.offset written)
  naturals : PhaseApplication.Naturals sources
  scope : List String
  input : Semantics.SourceOwners.Owner
  inputType : binding.ports.input = input.basis
  predicate : ComputedPredicate sources caller scope written.parts.predicate input.basis
  logical : ComputedLogical signature naturals scope input.basis written.parts.logical
  before : Environment
  nextOrdinal : Nat
  initial : SourceRuntimeComputed.Initial
  prepared : SourceRuntimeComputed.prepare written input before nextOrdinal signature.staticNames = .ok initial
  body : Arm sources caller initial.environment written.parts.body
  pure : body.inferredEffect = .unitary
  complete : owners body.remaining = []
  returned : SourceRuntimeComputed.Returned input
  returnedRead : SourceRuntimeComputed.returned written input body.value = .ok returned
  held : List Semantics.SourceOwners.Owner

structure WorkspaceEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  written : SourceWorkspaceSyntax.Checked tokens
  callerName : String
  signature : Signature sources caller callerName
  naturals : PhaseApplication.Naturals sources
  scope : List String
  input : Semantics.SourceOwners.Owner
  scratch : Semantics.SourceOwners.Owner
  fresh : Bool
  nextOrdinal : Nat
  freshMode : fresh = !written.parts.dirty.isSome
  scratchType : scratch.basis = [.bit]
  logical : ComputedLogical signature naturals scope input.basis
    (some ⟨written.parts.logical,.name written.parts.logicalName⟩)
  bodyInitial : Environment
  seeded : (do
    let data ← SourceRuntimeValues.bind [written.parts.dataBinder.text] [.owner input] []
      (.workspaceData written.parts.header.calleeOffset)
    SourceRuntimeValues.bind [written.parts.scratchBinder.text] [.owner scratch] data
      (.workspaceScratch written.parts.header.calleeOffset)) = .ok bodyInitial
  body : Arm sources caller bodyInitial written.parts.body
  pure : body.inferredEffect = .unitary
  complete : owners body.remaining = []
  dataOut : Semantics.SourceOwners.Owner
  scratchOut : Semantics.SourceOwners.Owner
  returned : body.value = [.tuple 2,.owner dataOut,.owner scratchOut]
  dataType : dataOut.basis = input.basis
  scratchOutType : scratchOut.basis = [.bit]

structure BranchEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  written : SourceControlSyntax.CheckedConditional tokens
  callerName : String
  signature : Signature sources caller callerName
  generic : RuntimeGenericAnalysis.Checked signature.original
  naturals : PhaseApplication.Naturals sources
  scope : List String
  condition : Expression
  before : Environment
  nextOrdinal : Nat
  thenArm : Arm sources caller before written.parts.thenBody
  elseArm : Arm sources caller before written.parts.elseBody
  remaining : Environment
  thenOuter : SourceRuntimeBranches.outer before thenArm.remaining = .ok remaining
  elseOuter : SourceRuntimeBranches.outer before elseArm.remaining = .ok remaining
  value : Value
  phis : List SourceRuntimeBranches.Phi
  merged : SourceRuntimeBranches.merge condition thenArm.value elseArm.value elseArm.nextOrdinal = .ok (value,phis)
  held : List Semantics.SourceOwners.Owner

structure StaticEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  written : SourceStaticControlSyntax.Checked tokens
  callerName : String
  signature : Signature sources caller callerName
  generic : RuntimeGenericAnalysis.Checked signature.original
  naturals : PhaseApplication.Naturals sources
  scope : List String
  selection : SourceStaticSelection.Checked sources caller naturals scope written
  thenTree : SourceSyntax.Tree written.parts.thenBody
  elseTree : SourceSyntax.Tree written.parts.elseBody
  thenCalls : List Nat
  thenCallsRead : thenTree.calls = .ok thenCalls
  elseCalls : List Nat
  elseCallsRead : elseTree.calls = .ok elseCalls
  before : Environment
  nextOrdinal : Nat
  selected : Sigma (Arm sources caller before)
  selectedTokens : selected.1 = if selection.selected then written.parts.thenBody else written.parts.elseBody
  remaining : Environment
  projected : SourceRuntimeBranches.outer before selected.2.remaining = .ok remaining
  held : List Semantics.SourceOwners.Owner

structure FoldIteration (sources : Sources) (caller : String) (tokens : List LocatedToken) where
  coordinate : Nat
  carry : Value
  before : Environment
  seeded : Arm sources caller before tokens
  shape : typeOf seeded.value = typeOf carry
  complete : owners seeded.remaining = []

structure FoldEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  written : SourceStaticFoldSyntax.Checked tokens
  callerName : String
  signature : Signature sources caller callerName
  generic : RuntimeGenericAnalysis.Checked signature.original
  naturals : PhaseApplication.Naturals sources
  scope : List String
  bounds : SourceStaticFold.Checked sources caller naturals scope written
  boundsRead : ∃ before after,
    (SourceStaticFold.read sources caller naturals scope written).run before = (.ok bounds,after)
  tree : SourceSyntax.Tree written.parts.body
  calls : List Nat
  originalCalls : tree.calls = .ok calls
  initial : Value
  outer : Environment
  held : List Semantics.SourceOwners.Owner
  nextOrdinal : Nat
  iterations : List (FoldIteration sources caller written.parts.body)
  coordinates : iterations.map (·.coordinate) = (List.finRange bounds.count).map bounds.coordinate
  value : Value
  allocated : List Semantics.SourceOwners.Owner
  consumed : List Semantics.SourceOwners.Owner
  finalOrdinal : Nat

structure MatchEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  written : SourceMatchSyntax.Checked tokens
  callerName : String
  signature : Signature sources caller callerName
  generic : RuntimeGenericAnalysis.Checked signature.original
  naturals : PhaseApplication.Naturals sources
  scope : List String
  basis : Semantics.FiniteCarrier.Basis
  condition : Expression
  labels : SourceMatchLabels.Checked sources caller scope written basis
  before : Environment
  nextOrdinal : Nat
  arms : List (Sigma (Arm sources caller before))
  originalBodies : arms.map (·.1) = written.parts.arms.map (·.body.tokens)
  remaining : Environment
  projected : ∀ arm ∈ arms,SourceRuntimeBranches.outer before arm.2.remaining = .ok remaining
  afterArms : Nat
  value : Value
  phis : List SourceRuntimeMatching.Phi
  merged : SourceRuntimeMatching.merge condition labels.labels.ordinals (arms.map (·.2.value)) afterArms = .ok (value,phis)
  held : List Semantics.SourceOwners.Owner

structure TransformCount {sources caller callerName}
    (signature : Signature sources caller callerName) (naturals : PhaseApplication.Naturals sources)
    (scope : List String) where
  argument : CallSyntax.Argument
  checked : SourceOperation.Count signature.instantiation naturals.helpers.val naturals.environment scope argument.tokens

structure TransformEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  call : CallSyntax.Checked tokens
  callerName : String
  signature : Signature sources caller callerName
  naturals : PhaseApplication.Naturals sources
  scope : List String
  written : SourceRuntimeTransformSyntax.Checked call.call.callee
  target : Target sources caller scope written.base.1
  sameBase : target.written = written.base.2
  forward : Summary target.signature
  visibleUnitary : SourceEffect.visible caller target.resolution.moduleName target.signature.original.declaration.isPublic
    target.signature.original.parsedHeader.effect forward.generic.inferredEffect = .unitary
  counts : List (TransformCount signature naturals scope)
  originalCounts : counts.map (·.argument) = written.counts
  copies : Nat
  multiplied : SourceRuntimeTransformPorts.product (counts.map (·.checked.value)) = .ok copies
  access : (match written.access with
    | .forward => true
    | .adjoint => target.signature.operations.actuals.all (fun actual =>
        actual.2.graph.root.paths.applicable && actual.2.graph.root.paths.adjointable)
    | .controlled => target.signature.operations.actuals.all (fun actual =>
        actual.2.graph.root.paths.applicable && actual.2.graph.root.paths.adjointable &&
          actual.2.graph.root.paths.controllable)) = true
  ports : SourceRuntimeTransformPorts.Ports
  portsRead : SourceRuntimeTransformPorts.read (target.signature.parameters.map (·.tree))
    target.signature.result.tree written.access (!written.counts.isEmpty) = .ok ports
  arguments : List Value
  nextOrdinal : Nat
  value : Value
  allocated : List Semantics.SourceOwners.Owner
  consumed : List Semantics.SourceOwners.Owner
  afterOrdinal : Nat
  applied : SourceRuntimeTransformPorts.apply ports written.access arguments nextOrdinal =
    .ok (value,allocated,consumed,afterOrdinal)
  held : List Semantics.SourceOwners.Owner
  remaining : Environment

structure SelectionEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  parsed : QuantumMatch.Parsed
  original : QuantumMatch.parse tokens = .ok (parsed,[])
  selector : Semantics.SourceOwners.Owner
  target : Semantics.SourceOwners.Owner
  scope : List String
  naturals : PhaseApplication.Naturals sources
  held : List Semantics.SourceOwners.Owner
  remaining : Environment
  callerName : String
  signature : Signature sources caller callerName
  generic : RuntimeGenericAnalysis.Checked signature.original
  basis : SourceBasisBindings.Checked signature.instantiation generic.basisObligations
  computed : SourceComputedBindings.Checked signature.instantiation generic.computedObligations
  nextOrdinal : Nat
  /-- Active basis and computed events indexed by the written arm order. -/
  inlineOffsets : List (List Nat × List Nat)

structure ExclusiveEvent (sources : Sources) (caller : String) where
  tokens : List LocatedToken
  written : AccessSyntax.CheckedAccessCall tokens
  naturals : PhaseApplication.Naturals sources
  scope : List String
  before : Environment
  held : List Semantics.SourceOwners.Owner
  nextOrdinal : Nat
  checked : SourceRuntimeAccess.Checked sources caller naturals scope before written
  reservation : SourceRuntimeAccess.Reservation checked nextOrdinal
  activation : SourceRuntimeAccess.Activated reservation
  arguments : SourceRuntimeAccess.Arguments activation
  value : Value
  returned : SourceRuntimeAccess.Returned reservation value
  allocated : List Semantics.SourceOwners.Owner
  consumed : List Semantics.SourceOwners.Owner
  innerOrdinal : Nat

inductive Event (sources : Sources) (caller : String) where
  | selection (event : SelectionEvent sources caller)
  | primitive (event : PrimitiveEvent sources caller)
  | phase (event : PhaseEvent sources caller)
  | named (event : NamedEvent sources caller)
  | operation (event : SourceOperationApplication.Event sources caller)
  | basis (event : BasisEvent sources caller)
  | conditional (event : BranchEvent sources caller) (thenEvents elseEvents : List (Event sources caller))
  | transform (event : TransformEvent sources caller)
  | staticConditional (event : StaticEvent sources caller) (events : List (Event sources caller))
  | staticFold (event : FoldEvent sources caller) (iterations : List (List (Event sources caller)))
  | matching (event : MatchEvent sources caller) (arms : List (List (Event sources caller)))
  | computed (event : ComputedEvent sources caller) (body : List (Event sources caller))
  | workspace (event : WorkspaceEvent sources caller) (body : List (Event sources caller))
  | registerPrimitive (event : RegisterEvent sources caller)
  | exclusive (access : ExclusiveEvent sources caller) (child : Event sources caller)

def Event.callOffset {sources caller} : Event sources caller → Option Nat
  | .selection .. => none
  | .primitive event => some event.call.calleeOffset
  | .phase event => some event.call.calleeOffset
  | .named event => some event.call.calleeOffset
  | .operation event => some event.call.calleeOffset
  | .basis _ => none
  | .conditional .. => none
  | .transform event => some event.call.calleeOffset
  | .staticConditional .. | .staticFold .. => none
  | .matching .. => none
  | .computed .. => none
  | .workspace .. => none
  | .registerPrimitive event => some event.call.calleeOffset
  | .exclusive access _ => some access.written.parsed.calleeOffset

def Event.callOffsets {sources caller} (event : Event sources caller) : List Nat :=
  match event with
  | .basis event => event.bodyCalls
  | .conditional event .. => event.thenArm.calls ++ event.elseArm.calls
  | .staticConditional event .. => event.thenCalls ++ event.elseCalls
  | .staticFold event .. => event.calls
  | .matching event .. => event.arms.flatMap (·.2.calls)
  | .computed event .. => event.body.calls
  | .workspace event .. => event.body.calls
  | _ => event.callOffset.toList

def Event.qmatchOffset {sources caller} : Event sources caller → Option Nat
  | .selection event => some event.parsed.keyword.span.startByte
  | _ => none

def Event.qmatchOffsets {sources caller} (event : Event sources caller) : List Nat :=
  match event with
  | .selection selected => selected.parsed.keyword.span.startByte ::
      selected.parsed.arms.flatMap (fun arm => QuantumSequence.originalOffsets arm.operation)
  | .conditional event .. => QuantumSequence.originalOffsets event.written.parts.thenBody ++
      QuantumSequence.originalOffsets event.written.parts.elseBody
  | .staticConditional event .. => QuantumSequence.originalOffsets event.written.parts.thenBody ++
      QuantumSequence.originalOffsets event.written.parts.elseBody
  | .staticFold event .. => QuantumSequence.originalOffsets event.written.parts.body
  | .matching event .. => event.written.parts.arms.flatMap (fun arm => QuantumSequence.originalOffsets arm.body.tokens)
  | .computed event .. => QuantumSequence.originalOffsets event.written.parts.body
  | .workspace event .. => QuantumSequence.originalOffsets event.written.parts.body
  | _ => event.qmatchOffset.toList

def Event.basisOffsets {sources caller} : Event sources caller → List Nat
  | .basis event => [event.written.parts.keyword.span.startByte]
  | .selection event => event.inlineOffsets.flatMap (·.1)
  | .conditional event .. => event.thenArm.basisOffsets ++ event.elseArm.basisOffsets
  | .staticConditional event .. => event.selected.2.basisOffsets
  | .staticFold event .. => (event.iterations.flatMap (·.seeded.basisOffsets)).eraseDups
  | .matching event .. => event.arms.flatMap (·.2.basisOffsets)
  | .computed event .. => event.body.basisOffsets
  | .workspace event .. => event.body.basisOffsets
  | _ => []

def Event.computedOffsets {sources caller} : Event sources caller → List Nat
  | .computed event .. => event.body.computedOffsets ++ [SourceRuntimeComputed.offset event.written]
  | .selection event => event.inlineOffsets.flatMap (·.2)
  | .workspace event .. => event.body.computedOffsets
  | .conditional event .. => event.thenArm.computedOffsets ++ event.elseArm.computedOffsets
  | .staticConditional event .. => event.selected.2.computedOffsets
  | .staticFold event .. => (event.iterations.flatMap (·.seeded.computedOffsets)).eraseDups
  | .matching event .. => event.arms.flatMap (·.2.computedOffsets)
  | _ => []

def Event.offset {sources caller} : Event sources caller → Nat
  | .selection event => event.parsed.keyword.span.startByte
  | .primitive event => event.call.calleeOffset
  | .phase event => event.call.calleeOffset
  | .named event => event.call.calleeOffset
  | .operation event => event.call.calleeOffset
  | .basis event => event.written.parts.keyword.span.startByte
  | .conditional event .. => event.written.parts.keyword.span.startByte
  | .transform event => event.call.calleeOffset
  | .staticConditional event .. => event.written.parts.keyword.span.startByte
  | .staticFold event .. => event.written.parts.keyword.span.startByte
  | .matching event .. => event.written.parts.keyword.span.startByte
  | .computed event .. => SourceRuntimeComputed.offset event.written
  | .workspace event .. => event.written.parts.header.calleeOffset
  | .registerPrimitive event => event.call.calleeOffset
  | .exclusive access _ => access.written.parsed.calleeOffset

def Event.effect {sources caller} (source : Event sources caller) : Semantics.Raw.Effect :=
  WellFounded.fix (measure (fun event : Event sources caller => sizeOf event)).wf
    (C := fun _ => Semantics.Raw.Effect) (fun event next => match event with
      | .primitive event => primitiveEffect event.kind
      | .named event => event.effect
      | .operation event => event.effect
      | .basis event => event.function.effect
      | .conditional event .. => SourceEffect.join event.thenArm.inferredEffect event.elseArm.inferredEffect
      | .transform _ => .unitary
      | .staticConditional event .. => event.selected.2.inferredEffect
      | .staticFold event .. => event.iterations.foldl (fun effect iteration =>
          SourceEffect.join effect iteration.seeded.inferredEffect) .unitary
      | .matching event .. => event.arms.foldl (fun effect arm => SourceEffect.join effect arm.2.inferredEffect) .unitary
      | .computed _ _ => .unitary
      | .registerPrimitive _ => .unitary
      | .exclusive _ child => next child (by decreasing_tactic)
      | _ => .unitary) source

def Event.quantumUse {sources caller} : Event sources caller → Bool
  | .primitive event => event.kind != .emptyBits && event.kind != .prependBit
  | .registerPrimitive event => event.kind != .prependBit
  | .named event =>
    if caller != event.target.resolution.moduleName && event.target.signature.original.declaration.isPublic then
      (!event.target.signature.original.parsedHeader.ordinaryOnly &&
        event.target.signature.original.parsedHeader.effect.isSome) || event.canonical.generic.quantumUse
    else event.canonical.generic.quantumUse
  | .conditional event .. => event.thenArm.quantumUse || event.elseArm.quantumUse
  | .staticConditional event .. => event.selected.2.quantumUse
  | .staticFold event .. => !((valueOwners event.initial).isEmpty) || event.iterations.any (·.seeded.quantumUse)
  | .matching event .. => event.arms.any (·.2.quantumUse)
  | _ => true

def Event.staticRows {sources caller} (source : Event sources caller) : List (String × String) :=
  WellFounded.fix (measure (fun event : Event sources caller => sizeOf event)).wf
    (C := fun _ => List (String × String)) (fun event next => match event with
      | .selection event => event.naturals.sourceRows
      | .primitive _ => []
      | .phase event => event.naturals.sourceRows
      | .named event => event.target.sourceRows ++ event.canonical.staticRows
      | .operation event => event.naturals.sourceRows ++ event.operation.rows
      | .basis event => event.staticRows
      | .conditional event .. => event.naturals.sourceRows ++ event.thenArm.staticRows ++ event.elseArm.staticRows
      | .transform event => event.target.sourceRows ++ event.forward.staticRows ++
          event.counts.flatMap (·.checked.rows)
      | .staticConditional event .. => event.selection.naturals.sourceRows ++ event.selected.2.staticRows
      | .staticFold event .. => event.naturals.sourceRows ++ event.bounds.rows ++
          event.iterations.flatMap (·.seeded.staticRows)
      | .matching event .. => event.naturals.sourceRows ++ event.labels.labels.sourceRows ++ event.arms.flatMap (·.2.staticRows)
      | .computed event .. => event.naturals.sourceRows ++ event.predicate.target.sourceRows ++
          event.predicate.canonical.staticRows ++ event.logical.sourceRows ++ event.body.staticRows
      | .workspace event .. => event.naturals.sourceRows ++ event.logical.sourceRows ++ event.body.staticRows
      | .registerPrimitive event => event.naturals.sourceRows ++ CallName.sourceRows event.candidate ++
          event.application.arguments.flatMap (·.rows)
      | .exclusive access child => access.checked.entries.flatMap (fun entry => entry.2.coordinates.rows) ++
          next child (by decreasing_tactic)) source

def inferredEffect {sources caller} (events : List (Event sources caller)) : Semantics.Raw.Effect :=
  events.foldl (fun effect event => SourceEffect.join effect event.effect) .unitary

structure Evaluated {sources owner name} (signature : Signature sources owner name) where
  summary : Summary signature
  events : List (Event sources owner)
  inferred : inferredEffect events = summary.inferredEffect
  basisCovered : summary.basis.covered (events.flatMap Event.basisOffsets) = true
  computedCovered : summary.computed.covered (events.flatMap Event.computedOffsets) = true

namespace RuntimeCalleeTrace

/- A child result is retained at its actual evaluated occurrence. The index
includes the original declaration, complete instantiation and supplying context.
Iterations retain distinct ordered sequences even when their offsets repeat. -/
mutual
inductive Sequence (sources : Sources) :
    (owner : String) → List (Event sources owner) → Type where
  | nil (owner : String) : Sequence sources owner []
  | cons {owner : String} {event : Event sources owner} {tail : List (Event sources owner)}
      (head : Occurrence sources owner event) (rest : Sequence sources owner tail) :
      Sequence sources owner (event :: tail)

inductive Occurrence (sources : Sources) :
    (owner : String) → Event sources owner → Type where
  | local {owner : String} (event : Event sources owner) : Occurrence sources owner event
  | named {caller : String} (event : NamedEvent sources caller)
      (body : Evaluated event.target.signature) (canonical : body.summary = event.canonical)
      (trace : Sequence sources event.target.resolution.moduleName body.events) :
      Occurrence sources caller (.named event)
  | transform {caller : String} (event : TransformEvent sources caller)
      (body : Evaluated event.target.signature) (forward : body.summary = event.forward)
      (trace : Sequence sources event.target.resolution.moduleName body.events) :
      Occurrence sources caller (.transform event)
  | branch {owner : String} (event : BranchEvent sources owner)
      {left right : List (Event sources owner)}
      (thenTrace : Sequence sources owner left) (elseTrace : Sequence sources owner right) :
      Occurrence sources owner (.conditional event left right)
  | staticBranch {owner : String} (event : StaticEvent sources owner)
      {events : List (Event sources owner)} (trace : Sequence sources owner events) :
      Occurrence sources owner (.staticConditional event events)
  | computed {owner : String} (event : ComputedEvent sources owner)
      {events : List (Event sources owner)} (trace : Sequence sources owner events) :
      Occurrence sources owner (.computed event events)
  | workspace {owner : String} (event : WorkspaceEvent sources owner)
      {events : List (Event sources owner)} (trace : Sequence sources owner events) :
      Occurrence sources owner (.workspace event events)
  | matching {owner : String} (event : MatchEvent sources owner)
      {arms : List (List (Event sources owner))} (trace : Iterations sources owner arms) :
      Occurrence sources owner (.matching event arms)
  | fold {owner : String} (event : FoldEvent sources owner)
      (iterations : List (List (Event sources owner))) (trace : Iterations sources owner iterations) :
      Occurrence sources owner (.staticFold event iterations)
  | exclusive {owner : String} (access : ExclusiveEvent sources owner) {child : Event sources owner}
      (trace : Occurrence sources owner child) : Occurrence sources owner (.exclusive access child)

inductive Iterations (sources : Sources) :
    (owner : String) → List (List (Event sources owner)) → Type where
  | nil (owner : String) : Iterations sources owner []
  | cons {owner : String} {events : List (Event sources owner)} {tail : List (List (Event sources owner))}
      (trace : Sequence sources owner events) (rest : Iterations sources owner tail) :
      Iterations sources owner (events :: tail)
end

/-- Loop bounds use the aligned ordinary lists so executable recursion is on
`Nat`. The length premise proves that exhaustion cannot truncate a trace. -/
private def Sequence.appendWith {sources owner} {b : List (Event sources owner)}
    (right : Sequence sources owner b) (fuel : Nat) :
    {a : List (Event sources owner)} → Sequence sources owner a → a.length ≤ fuel →
      Sequence sources owner (a ++ b) :=
  Nat.rec
    (motive := fun n => {a : List (Event sources owner)} → Sequence sources owner a →
      a.length ≤ n → Sequence sources owner (a ++ b))
    (fun {_} trace => match trace with
      | .nil _ => fun _ => right
      | .cons _ _ => fun enough => False.elim (by simp at enough))
    (fun _ append {_} trace => match trace with
      | .nil _ => fun _ => right
      | .cons first rest => fun enough => .cons first (append rest (Nat.le_of_succ_le_succ enough)))
    fuel

def Sequence.append {sources owner} {a b : List (Event sources owner)}
    (left : Sequence sources owner a) (right : Sequence sources owner b) :
    Sequence sources owner (a ++ b) :=
  appendWith right a.length left (Nat.le_refl _)

private def Iterations.flattenWith {sources owner} (fuel : Nat) :
    {iterations : List (List (Event sources owner))} → Iterations sources owner iterations →
      iterations.length ≤ fuel → Sequence sources owner iterations.flatten :=
  Nat.rec
    (motive := fun n => {iterations : List (List (Event sources owner))} →
      Iterations sources owner iterations → iterations.length ≤ n →
        Sequence sources owner iterations.flatten)
    (fun {_} trace => match trace with
      | .nil _ => fun _ => .nil owner
      | .cons _ _ => fun enough => False.elim (by simp at enough))
    (fun _ flatten {_} trace => match trace with
      | .nil _ => fun _ => .nil owner
      | .cons current rest => fun enough => current.append (flatten rest (Nat.le_of_succ_le_succ enough)))
    fuel

def Iterations.flatten {sources owner} {iterations : List (List (Event sources owner))}
    (trace : Iterations sources owner iterations) : Sequence sources owner iterations.flatten :=
  flattenWith iterations.length trace (Nat.le_refl _)

private def Sequence.atIndex {sources owner} {event : Event sources owner} (index : Nat) :
    {events : List (Event sources owner)} → Sequence sources owner events →
      events[index]? = some event → Occurrence sources owner event :=
  Nat.rec
    (motive := fun n => {events : List (Event sources owner)} → Sequence sources owner events →
      events[n]? = some event → Occurrence sources owner event)
    (fun {_} trace => match trace with
      | .nil _ => fun found => False.elim (by cases found)
      | .cons first _ => fun found => Option.some.inj found ▸ first)
    (fun _ lookup {_} trace => match trace with
      | .nil _ => fun found => False.elim (by cases found)
      | .cons _ rest => fun found => lookup rest found)
    index

def Sequence.at {sources owner} {events : List (Event sources owner)}
    (trace : Sequence sources owner events) {event : Event sources owner} (index : Nat)
    (found : events[index]? = some event) : Occurrence sources owner event :=
  atIndex index trace found

structure Events (sources : Sources) (owner : String) where
  events : List (Event sources owner)
  trace : Sequence sources owner events

def Events.empty {sources owner} : Events sources owner :=
  ⟨[],.nil owner⟩

def Events.single {sources owner} {event : Event sources owner}
    (entry : Occurrence sources owner event) : Events sources owner :=
  ⟨[event],.cons entry (.nil owner)⟩

def Events.append {sources owner} (left right : Events sources owner) : Events sources owner :=
  ⟨left.events ++ right.events,left.trace.append right.trace⟩

instance {sources owner} : Append (Events sources owner) := ⟨Events.append⟩

private def Events.iterationsFrom {sources owner} (fuel : Nat) :
    (entries : List (Events sources owner)) → entries.length ≤ fuel →
      Iterations sources owner (entries.map Events.events) :=
  Nat.rec
    (motive := fun n => (entries : List (Events sources owner)) → entries.length ≤ n →
      Iterations sources owner (entries.map Events.events))
    (fun entries => match entries with
      | [] => fun _ => .nil owner
      | _ :: _ => fun enough => False.elim (by simp at enough))
    (fun _ build entries => match entries with
      | [] => fun _ => .nil owner
      | first :: rest => fun enough => .cons first.trace (build rest (Nat.le_of_succ_le_succ enough)))
    fuel

def Events.iterations {sources owner} (entries : List (Events sources owner)) :
    Iterations sources owner (entries.map Events.events) :=
  iterationsFrom entries.length entries (Nat.le_refl _)

/-- A path uses executed event ordinals, including across a compound fold.
Repeated source offsets do not participate in lookup. The private
constructor retains composition of the checked ordinals. -/
structure Path {sources : Sources} {owner : String} (events : List (Event sources owner))
    (event : Event sources owner) where
  private mk ::
  cost : Unit → Nat
  find : Sequence sources owner events → Option (Occurrence sources owner event)

def Path.work {sources owner} {events : List (Event sources owner)}
    {event : Event sources owner} (path : Path events event) : Nat :=
  path.cost ()

def Path.direct {sources owner} {events : List (Event sources owner)}
    {event : Event sources owner} (ordinal : Nat)
    (selected : events[ordinal]? = some event) : Path events event :=
  ⟨fun _ => ordinal+1,fun trace => some (trace.at ordinal selected)⟩

def Path.folded {sources owner} {events : List (Event sources owner)}
    {event : Event sources owner} {fold : FoldEvent sources owner}
    {iterations : List (List (Event sources owner))}
    (parent : Path events (.staticFold fold iterations)) (ordinal : Nat)
    (selected : iterations.flatten[ordinal]? = some event) : Path events event :=
  ⟨fun _ => parent.work+iterations.length+(iterations.map List.length).sum+ordinal+1,
   fun trace => do
    let .fold _ _ children ← parent.find trace | none
    pure (children.flatten.at ordinal selected)⟩

/-- Open the exact routed source call recorded at this wrapper occurrence.
The access event itself still supplies the separate owner-routing checks. -/
def Path.exclusive {sources owner} {events : List (Event sources owner)}
    {access : ExclusiveEvent sources owner} {child : Event sources owner}
    (parent : Path events (.exclusive access child)) : Path events child :=
  ⟨fun _ => parent.work+1,fun trace => do
    let .exclusive _ childTrace ← parent.find trace | none
    pure childTrace⟩

structure EvaluatedWithTrace {sources owner name} (signature : Signature sources owner name) where
  evaluated : Evaluated signature
  sequence : Sequence sources owner evaluated.events

end RuntimeCalleeTrace

structure Outcome (sources : Sources) (caller : String) (before : Environment) where
  value : Value
  remaining : Environment
  allocated : List Semantics.SourceOwners.Owner
  consumed : List Semantics.SourceOwners.Owner
  nextOrdinal : Nat
  events : List (Event sources caller)
  balanced : (owners before ++ allocated).Perm (valueOwners value ++ owners remaining ++ consumed)
  staticRows : List (String × String)
  trace : RuntimeCalleeTrace.Sequence sources caller events

def Outcome.tracedEvents {sources caller before} (result : Outcome sources caller before) :
    RuntimeCalleeTrace.Events sources caller :=
  ⟨result.events,result.trace⟩

/-- Actual data compared when a native continuation freshly recovers an
original arm. Proof fields are retained by the arm and outcome themselves. -/
structure ArmDescription where
  value : Value
  remaining : Environment
  allocated : List Semantics.SourceOwners.Owner
  consumed : List Semantics.SourceOwners.Owner
  nextOrdinal : Nat
  inferredEffect : Semantics.Raw.Effect
  quantumUse : Bool
  staticRows : List (String × String)
  calls : List Nat
  qmatches : List Nat
  basis : List Nat
  computed : List Nat
  deriving DecidableEq, Repr

def Arm.description {sources caller before tokens} (arm : Arm sources caller before tokens) : ArmDescription :=
  ⟨arm.value,arm.remaining,arm.allocated,arm.consumed,arm.nextOrdinal,arm.inferredEffect,
    arm.quantumUse,arm.staticRows,arm.calls,QuantumSequence.originalOffsets tokens,arm.basisOffsets,arm.computedOffsets⟩

def Outcome.description {sources caller before} (result : Outcome sources caller before) : ArmDescription :=
  ⟨result.value,result.remaining,result.allocated,result.consumed,result.nextOrdinal,inferredEffect result.events,
    result.events.any Event.quantumUse,result.staticRows,result.events.flatMap Event.callOffsets,
    result.events.flatMap Event.qmatchOffsets,result.events.flatMap Event.basisOffsets,result.events.flatMap Event.computedOffsets⟩


end QleisliKernel.SourceTypes.SourceRuntimeContext
