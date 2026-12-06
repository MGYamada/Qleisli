import Init.Data.List.Nat.TakeDrop
import QleisliKernel.Qirf.RuntimeBodyPlan
import QleisliKernel.Qirf.RuntimeSourceEvent

/-! Fixed source queries for the common native runtime traversal.
Fresh readers retain live context queues. Planned readers consume exact original
Body/Event indices, never search by a descriptor or recover missing evidence.
These queries supply no native action or acceptance; the common native handlers
must still check every interval, owner, effect, SSA map and hidden history.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Qirf.RuntimeBodyQueries
open QleisliKernel Finite SourceTypes
open RuntimeBodyPlan (Queues Context Position)

inductive Mode (artifact : Artifact) where
  | fresh
  | planned (preparation : RuntimeGraphOperation.Preparation artifact)

def Mode.Cursor {artifact} : Mode artifact → Type
  | .fresh => Queues
  | .planned _ => Unit

def Mode.BodyData {artifact owner name} (mode : Mode artifact)
    (source : SourceRuntimeScope.Subject artifact.sources owner name) (request : Context) : Type :=
  match mode with
  | .fresh => Unit
  | .planned preparation => RuntimeBodyPlan.Body preparation source request

def Mode.EventData {artifact owner name} (mode : Mode artifact)
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.Event artifact.sources owner) (position : Position) : Type :=
  match mode with
  | .fresh => Unit
  | .planned preparation => Sigma fun before : Queues =>
      Sigma fun after : Queues => RuntimeBodyPlan.Event preparation source event position before after

/-- Use exactly the plan and queues of the original wrapped call. The fresh
reader checks the same single-call binding without creating a second slot. -/
def exclusiveChild {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (access : SourceRuntimeContext.ExclusiveEvent artifact.sources owner)
    (child : SourceRuntimeContext.Event artifact.sources owner) (position : Position)
    (data : mode.EventData source (.exclusive access child) position) :
    WorkM (mode.EventData source child position) :=
  match mode with
  | .fresh => do
    guard (RuntimeBodyPlan.exclusiveBinding access child position) .request
    pure ()
  | .planned _ =>
    match data with
    | ⟨before,after,.exclusive _ inner⟩ => pure ⟨before,after,inner⟩
    | ⟨_,_,.unsupported _⟩ => throw .request

def Mode.EventsData {artifact owner name} (mode : Mode artifact)
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (pairs : List (SourceRuntimeContext.Event artifact.sources owner × Position)) : Type :=
  match mode with
  | .fresh => Unit
  | .planned preparation => Sigma fun before : Queues =>
      Sigma fun after : Queues => RuntimeBodyPlan.Events preparation source pairs before after

def Mode.ArmsData {artifact owner name offset selector target} (mode : Mode artifact)
    (table : QuantumArms.Table artifact.sources owner name offset selector target) : Type :=
  match mode with
  | .fresh => Unit
  | .planned preparation => Sigma fun before : Queues =>
      Sigma fun after : Queues => RuntimeBodyPlan.Arms preparation table (List.finRange table.arms.length) before after

def Mode.MixedArmsData {artifact owner} (mode : Mode artifact)
    {event : SourceRuntimeContext.SelectionEvent artifact.sources owner} (position : Position)
    (table : QuantumArms.RuntimeTable event event.parsed.keyword.span.startByte event.selector.basis event.target.basis) : Type :=
  match mode with
  | .fresh => Empty
  | .planned preparation => Sigma fun before : Queues => Sigma fun after : Queues =>
      RuntimeBodyPlan.MixedArms preparation event position table (List.finRange table.arms.length) before after

def Mode.GraphData {artifact context description} (mode : Mode artifact)
    (graph : StaticOperation.CheckedGraph artifact.sources context description) (demand : StaticOperation.Paths)
    (origin : RuntimeGraphOperation.Origin graph := .unlocated) : Type :=
  match mode with
  | .fresh => Unit
  | .planned preparation => Sigma fun implementations : List RuntimeProviderHeader.Request =>
      Sigma fun references : List (List RuntimeProviderHeader.Request) =>
        RuntimeBodyPlan.Graph preparation graph demand implementations references origin

def Mode.PrefixData {artifact owner name} (mode : Mode artifact)
    (signature : SourceRuntimeContext.Signature artifact.sources owner name)
    (actuals : List (Sigma (StaticOperation.Actual artifact.sources signature.context))) : Type :=
  match mode with
  | .fresh => Unit
  | .planned preparation => Sigma fun before : Queues => Sigma fun after : Queues =>
      RuntimeBodyPlan.Prefixes preparation signature actuals before after

structure Opening {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name) (request : Context) where
  actuals : List (Sigma (StaticOperation.Actual artifact.sources source.signature.context))
  prefixes : mode.PrefixData source.signature actuals
  events : mode.EventsData source (source.events.zip request.positions)
  cursor : mode.Cursor

def openBody {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name) (request : Context)
    (data : mode.BodyData source request) : WorkM (Opening mode source request) :=
  match mode with
  | .fresh => do
    let actuals ← if source.prefixRequired then
      RuntimeProviderHeaders.originalActuals source.signature.operations else pure []
    return ⟨actuals,(),(),Queues.ofContext request⟩
  | .planned _ => do
    match data with
    | .mk _ _ actuals _ _ prefixes _ events _ =>
      return ⟨actuals.map Subtype.val,⟨_,_,prefixes⟩,⟨_,_,events⟩,()⟩

/-- The full original formal list, including unused and zero-power actuals,
drives prefix consumption. Prepared evidence is never found by graph search. -/
def foldPrefixes {artifact : Artifact} (mode : Mode artifact) {owner name}
    (signature : SourceRuntimeContext.Signature artifact.sources owner name) {State : Type}
    (step : (actual : Sigma (StaticOperation.Actual artifact.sources signature.context)) →
      (origin : RuntimeGraphOperation.Origin actual.2.graph) →
      mode.GraphData actual.2.graph (RuntimeGraphOperation.required signature actual.1.1) origin → State → WorkM State)
    (actuals : List (Sigma (StaticOperation.Actual artifact.sources signature.context)))
    (data : mode.PrefixData signature actuals) (initial : State) : WorkM State :=
  match mode with
  | .fresh => actuals.foldlM (fun state actual => step actual .unlocated () state) initial
  | .planned preparation =>
    let visit : Nat → (remaining : List (Sigma (StaticOperation.Actual artifact.sources signature.context))) →
        {before after : Queues} → RuntimeBodyPlan.Prefixes preparation signature remaining before after →
        State → WorkM State :=
      Nat.rec (fun remaining {_ _} plans state => match remaining,plans with
        | [],.nil _ => pure state
        | _ :: _,.cons _ _ _ _ => throw .limit)
        (fun _ next remaining {_ _} plans state => match remaining,plans with
          | [],.nil _ => pure state
          | actual :: rest,.cons cut origin graph tail => do
            let checked ← step actual origin ⟨cut.implementations,cut.references,graph⟩ state
            next rest tail checked)
    visit actuals.length actuals data.2.2 initial

/-- Every original arm is consumed at its exact table index in canonical order.
The native sector checks subsequently use that same complete indexed order. -/
def foldArms {artifact : Artifact} (mode : Mode artifact) {owner name offset selector target}
    (table : QuantumArms.Table artifact.sources owner name offset selector target) {State : Type}
    (step : (index : Fin table.arms.length) →
      mode.GraphData (table.arms[index]).operation.graph OperationAccess.controllable
        (.arm (table.arms[index]).operation) → State → WorkM State)
    (data : mode.ArmsData table) (initial : State) : WorkM State :=
  match mode with
  | .fresh => (List.finRange table.arms.length).foldlM (fun state index => step index () state) initial
  | .planned preparation =>
    let visit : Nat → (remaining : List (Fin table.arms.length)) → {before after : Queues} →
        RuntimeBodyPlan.Arms preparation table remaining before after → State → WorkM State :=
      Nat.rec (fun remaining {_ _} plans state => match remaining,plans with
        | [],.nil _ => pure state
        | _ :: _,.cons _ _ _ => throw .limit)
        (fun _ next remaining {_ _} plans state => match remaining,plans with
          | [],.nil _ => pure state
          | index :: rest,.cons cut graph tail => do
            let checked ← step index ⟨cut.implementations,cut.references,graph⟩ state
            next rest tail checked)
    visit (List.finRange table.arms.length).length (List.finRange table.arms.length) data.2.2 initial

/-- Consume the graph or original block plan retained at each written index. -/
def foldMixedArms {artifact : Artifact} (mode : Mode artifact) {owner}
    {event : SourceRuntimeContext.SelectionEvent artifact.sources owner} (position : Position)
    (table : QuantumArms.RuntimeTable event event.parsed.keyword.span.startByte event.selector.basis event.target.basis)
    {State : Type}
    (named : (index : Fin table.arms.length) →
      (arm : QuantumArms.BoundArm artifact.sources owner event.selector.basis event.target.basis) →
      table.arms[index] = .operation arm →
      mode.GraphData arm.operation.graph OperationAccess.controllable (.arm arm.operation) → State → WorkM State)
    (inline : {index : Nat} → (arm : SourceRuntimeTrace.InlineArmBody event index) →
      (replayed : RuntimeInterval.Computed (SourceRuntimeTrace.readInlineArmBody event index) arm) →
      (child : Context) → mode.BodyData (.coherentArm rfl arm replayed) child → State → WorkM State)
    (data : mode.MixedArmsData position table) (initial : State) : WorkM State :=
  match mode with
  | .fresh => nomatch data
  | .planned preparation =>
    let visit : Nat → (remaining : List (Fin table.arms.length)) → {before after : Queues} →
        RuntimeBodyPlan.MixedArms preparation event position table remaining before after → State → WorkM State :=
      Nat.rec (fun remaining {_ _} plans state => match remaining,plans with
        | [],.nil _ => pure state
        | _ :: _,.named .. | _ :: _,.inline .. => throw .limit)
        (fun _ next remaining {_ _} plans state => match remaining,plans with
          | [],.nil _ => pure state
          | index :: rest,.named arm selected cut graph tail => do
            let checked ← named index arm selected ⟨cut.implementations,cut.references,graph⟩ state
            next rest tail checked
          | _ :: rest,.inline arm replayed _ _ _ _ _ child _ _ nested tail => do
            let checked ← inline arm replayed child nested state
            next rest tail checked)
    visit (List.finRange table.arms.length).length (List.finRange table.arms.length) data.2.2 initial

def readBasis {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.BasisEvent artifact.sources owner) (position : Position)
    (data : mode.EventData source (.basis event) position) : WorkM (RuntimeBasisAction.Source event) :=
  match mode with
  | .fresh => RuntimeBasisAction.readSource event
  | .planned _ =>
    match data with
    | ⟨_,_,.basis body⟩ => pure body
    | ⟨_,_,.unsupported _⟩ => throw .request


def readComputed {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.ComputedEvent artifact.sources owner) (children : List (SourceRuntimeContext.Event artifact.sources owner))
    (position : Position) (data : mode.EventData source (.computed event children) position) :
    WorkM (Sum (RuntimeComputedUse.Prepared event) (RuntimeCertifiedComputed.Prepared event)) :=
  match mode with
  | .fresh =>
    if event.written.parts.logical.isSome then Sum.inr <$> RuntimeCertifiedComputed.prepare event
    else Sum.inl <$> RuntimeComputedUse.prepare event
  | .planned _ =>
    match data with
    | ⟨_,_,.computed _ prepared⟩ => .inl <$> prepared.finiteTable
    | ⟨_,_,.certifiedComputed prepared⟩ => pure (.inr prepared)
    | ⟨_,_,.unsupported _⟩ => throw .request

/-- Only the plan for this exact original event can supply a prepared source body. -/
def readProtectedOriginal {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.ComputedEvent artifact.sources owner)
    (children : List (SourceRuntimeContext.Event artifact.sources owner))
    (position : Position) (data : mode.EventData source (.computed event children) position) :
    WorkM (Option (RuntimeComputedUse.OriginalSource event)) :=
  match mode with
  | .fresh => pure none
  | .planned _ =>
    match data with
    | ⟨_,_,.computed _ prepared⟩ => pure (some prepared)
    | ⟨_,_,.certifiedComputed _⟩ | ⟨_,_,.unsupported _⟩ => throw .request

def readWorkspace {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.WorkspaceEvent artifact.sources owner)
    (children : List (SourceRuntimeContext.Event artifact.sources owner))
    (position : Position) (data : mode.EventData source (.workspace event children) position) :
    WorkM (RuntimeWorkspace.Original event children) :=
  match mode with
  | .fresh => RuntimeWorkspace.readOriginal event children
  | .planned _ =>
    match data with
    | ⟨_,_,.workspace prepared⟩ => pure prepared
    | ⟨_,_,.unsupported impossible⟩ => nomatch impossible

structure Named {artifact : Artifact} (mode : Mode artifact) {owner : String}
    (event : SourceRuntimeContext.NamedEvent artifact.sources owner) (controlled : Bool) where
  context : Context
  body : SourceRuntimeTrace.Body event.target.signature
  original : SourceRuntimeTrace.NamedRead event body
  nested : mode.BodyData (.whole body controlled) context
  cursor : mode.Cursor

def readNamed {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.NamedEvent artifact.sources owner) (position : Position)
    (cursor : mode.Cursor) (data : mode.EventData source (.named event) position) :
    WorkM (Named mode event source.requiresControl) :=
  match mode with
  | .fresh => do
    let (callPosition,child) :: remaining := cursor.calls | throw .request
    guard (callPosition == position && position.offset == event.call.calleeOffset) .request
    let body ← NaturalAffine.witness (SourceRuntimeTrace.readNamedBody event)
    return ⟨child,body.val,.replayed (by with_reducible exact body.property),(),{cursor with calls := remaining}⟩
  | .planned _ => do
    match data with
    | ⟨_,_,.named _ child _ _ _ _ body original nested⟩ => return ⟨child,body,original,nested,()⟩
    | ⟨_,_,.unsupported _⟩ => throw .request

structure Transform {artifact : Artifact} (mode : Mode artifact) {owner : String}
    (event : SourceRuntimeContext.TransformEvent artifact.sources owner) (position : Position) (controlled : Bool) where
  child : Context
  request : RuntimeTransformRequest.Checked event position child
  original : RuntimeTransformRequest.Read event position child request
  nested : mode.BodyData (.whole request.source controlled) request.context
  cursor : mode.Cursor

def readTransform {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.TransformEvent artifact.sources owner) (position : Position)
    (cursor : mode.Cursor) (data : mode.EventData source (.transform event) position) :
    WorkM (Transform mode event position source.requiresControl) :=
  match mode with
  | .fresh => do
    let (callPosition,child) :: remaining := cursor.calls | throw .request
    guard (callPosition == position) .request
    let request ← NaturalAffine.witness (RuntimeTransformRequest.read event position child)
    return ⟨child,request.val,.replayed (by with_reducible exact request.property),(),{cursor with calls := remaining}⟩
  | .planned _ => do
    match data with
    | ⟨_,_,.transform child _ _ request original nested⟩ => return ⟨child,request,original,nested,()⟩
    | ⟨_,_,.unsupported _⟩ => throw .request

structure Branch {artifact : Artifact} (mode : Mode artifact) {owner name : String}
    (event : SourceRuntimeContext.BranchEvent artifact.sources owner) (controlled : Bool) where
  callerName : event.callerName = name
  left : Context
  right : Context
  source : RuntimeBranchAction.Source event
  original : RuntimeInterval.Computed (RuntimeBranchAction.readSource event) source
  thenPlan : mode.BodyData (.arm event callerName source.bodies source.original true controlled) left
  elsePlan : mode.BodyData (.arm event callerName source.bodies source.original false controlled) right
  cursor : mode.Cursor

def readBranch {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.BranchEvent artifact.sources owner)
    (thenEvents elseEvents : List (SourceRuntimeContext.Event artifact.sources owner)) (position : Position)
    (cursor : mode.Cursor) (data : mode.EventData source (.conditional event thenEvents elseEvents) position) :
    WorkM (Branch mode (name := name) event source.requiresControl) :=
  match mode with
  | .fresh => do
    let (branchPosition,left,right) :: remaining := cursor.branches | throw .request
    guard (branchPosition == position && position.offset == event.written.parts.keyword.span.startByte) .request
    if sameName : event.callerName = name then
      let checked ← NaturalAffine.witness (RuntimeBranchAction.readSource event)
      return ⟨sameName,left,right,checked.val,by with_reducible exact checked.property,(),(),
        {cursor with branches := remaining}⟩
    else throw .request
  | .planned _ => do
    match data with
    | ⟨_,_,.conditional _ left right _ _ _ callerName branches original thenPlan elsePlan⟩ =>
      return ⟨callerName,left,right,branches,original,thenPlan,elsePlan,()⟩
    | ⟨_,_,.unsupported _⟩ => throw .request

structure Selection {artifact : Artifact} (mode : Mode artifact) {owner name offset selector target}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (naturals : PhaseApplication.Naturals artifact.sources) (scope : List String) where
  site : RuntimeContextRequest.Site
  table : QuantumArms.Table artifact.sources owner name offset selector target
  original : RuntimeInterval.Computed (QuantumArms.readArmsWithInstantiation source.signature.original
    source.signature.instantiation source.signature.supply offset selector target (some naturals) scope) table
  arms : mode.ArmsData table
  cursor : mode.Cursor

structure MixedSelection {artifact : Artifact} (mode : Mode artifact) {owner name}
    (event : SourceRuntimeContext.SelectionEvent artifact.sources owner) (position : Position) where
  site : RuntimeContextRequest.Site
  sameName : event.callerName = name
  table : QuantumArms.RuntimeTable event event.parsed.keyword.span.startByte event.selector.basis event.target.basis
  original : RuntimeInterval.Computed
    (QuantumArms.readRuntimeArms event event.parsed.keyword.span.startByte event.selector.basis event.target.basis) table
  arms : mode.MixedArmsData position table
  cursor : mode.Cursor

def readSelection {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    {event : SourceRuntimeContext.SelectionEvent artifact.sources owner}
    (position : Position) (cursor : mode.Cursor)
    (data : mode.EventData source (.selection event) position) :
    WorkM (Sum (Selection mode (offset := event.parsed.keyword.span.startByte) (selector := event.selector.basis)
      (target := event.target.basis) source event.naturals event.scope) (MixedSelection (name := name) mode event position)) :=
  match mode with
  | .fresh => do
    let site :: rest := cursor.sites | throw .request
    guard (site.position == position && position.offset == event.parsed.keyword.span.startByte) .request
    let table ← NaturalAffine.witness (QuantumArms.readArmsWithInstantiation source.signature.original
      source.signature.instantiation source.signature.supply event.parsed.keyword.span.startByte event.selector.basis event.target.basis
      (some event.naturals) event.scope)
    return .inl ⟨site,table.val,by with_reducible exact table.property,(),{cursor with sites := rest}⟩
  | .planned _ => do
    match data with
    | ⟨_,_,.selection site _ _ _ table original _ _ arms⟩ => return .inl ⟨site,table,original,⟨_,_,arms⟩,()⟩
    | ⟨_,_,.inlineSelection site _ _ _ sameName table original _ arms⟩ =>
      return .inr ⟨site,sameName,table,original,⟨_,_,arms⟩,()⟩
    | ⟨_,_,.unsupported _⟩ => throw .request

/-- A complete operation child has one exact reference group in planned mode.
Fresh mode retains its original complete child queues for the strict reader. -/
def Mode.OperationData {artifact owner} (mode : Mode artifact)
    (event : SourceOperationApplication.Event artifact.sources owner) (controlled : Bool) (child : Context) : Type :=
  match mode with
  | .fresh => Unit
  | .planned preparation => Sigma fun references : List (List RuntimeProviderHeader.Request) =>
      PLift (child.references = [references]) ×
        RuntimeBodyPlan.Graph preparation event.operation.graph (SourceRuntimeScope.applicationDemand controlled)
          child.bodies references (.application event)

structure Operation {artifact : Artifact} (mode : Mode artifact) {owner}
    (event : SourceOperationApplication.Event artifact.sources owner) (controlled : Bool) where
  child : Context
  graph : mode.OperationData event controlled child
  cursor : mode.Cursor

def readOperation {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceOperationApplication.Event artifact.sources owner) (position : Position)
    (cursor : mode.Cursor) (data : mode.EventData source (.operation event) position) :
    WorkM (Operation mode event source.requiresControl) :=
  match mode with
  | .fresh => do
    let (callPosition,child) :: rest := cursor.calls | throw .request
    guard (callPosition == position && position.offset == event.call.calleeOffset && child.positions.isEmpty &&
      child.sites.isEmpty && child.calls.isEmpty && child.branches.isEmpty && child.inlineBodies.isEmpty) .request
    return ⟨child,(),{cursor with calls := rest}⟩
  | .planned _ => do
    match data with
    | ⟨_,_,.operation _ child _ _ _ _ references groups graph⟩ =>
      return ⟨child,⟨references,⟨⟨groups⟩,graph⟩⟩,()⟩
    | ⟨_,_,.unsupported _⟩ => throw .request

structure Static {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.StaticEvent artifact.sources owner) where
  sequence : RuntimeStaticPrimitive.Continuation event
  positions : List Position
  count : positions.length = sequence.selected.result.events.length
  events : mode.EventsData source (sequence.selected.result.events.zip positions)
  cursor : mode.Cursor

def readStatic {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.StaticEvent artifact.sources owner)
    (children : List (SourceRuntimeContext.Event artifact.sources owner)) (position : Position)
    (pureOnly : Bool) (cursor : mode.Cursor)
    (data : mode.EventData source (.staticConditional event children) position) :
    WorkM (Static mode source event) :=
  match mode with
  | .fresh => do
    let sequence ← RuntimeStaticPrimitive.readContinuation event pureOnly
    let (claimed,remaining) := cursor.takeStatic position
    let positions ← sequence.positions position (cursor.calls.map (·.1)) (cursor.sites.map (·.position)) claimed
    if count : positions.length = sequence.selected.result.events.length then
      return ⟨sequence,positions,count,(),remaining⟩
    else throw .request
  | .planned _ => do
    match data with
    | ⟨_,_,.staticConditional selected _ positions _ count events⟩ =>
      if pureOnly then
        match selected with
        | .unchanged _ => pure ()
        | .events source =>
          exactWork (Exact.charge (16*(source.selected.result.events.length+1)))
          guard selected.permitsPure .request
      return ⟨selected,positions,count,⟨_,_,events⟩,()⟩
    | ⟨_,_,.unsupported _⟩ => throw .request

structure Fold {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.FoldEvent artifact.sources owner)
    (iterations : List (List (SourceRuntimeContext.Event artifact.sources owner))) (position : Position) where
  partition : RuntimeStaticFold.Partition event iterations position
  events : mode.EventsData source (iterations.flatten.zip partition.positions)
  cursor : mode.Cursor

def readFold {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (event : SourceRuntimeContext.FoldEvent artifact.sources owner)
    (iterations : List (List (SourceRuntimeContext.Event artifact.sources owner))) (position : Position)
    (cursor : mode.Cursor) (data : mode.EventData source (.staticFold event iterations) position) :
    WorkM (Fold mode source event iterations position) :=
  match mode with
  | .fresh => do
    let (claimed,remaining) := cursor.takeStatic position
    let partition ← RuntimeStaticFold.readPartition event iterations position claimed
    return ⟨partition,(),remaining⟩
  | .planned _ => do
    match data with
    | ⟨_,_,.staticFold partition _ events⟩ =>
      return ⟨partition,⟨_,_,events⟩,()⟩
    | ⟨_,_,.unsupported _⟩ => throw .request

open RuntimeSourceEvent (At headAt tailAt)

/-- An ordered trace of the actual handler computations. Original ordinals,
handler data and intermediate work counters are retained. This administrative
trace grants no source-action or code-preservation property of a handler. -/
inductive EventRun {sources : Sources} {caller : String} {State : Type}
    (pairs : List (SourceRuntimeContext.Event sources caller × Position))
    (Data : SourceRuntimeContext.Event sources caller → Position → Type)
    (step : (event : SourceRuntimeContext.Event sources caller) → (position : Position) →
      At pairs event position → Data event position → State → WorkM State) :
    Nat → List (SourceRuntimeContext.Event sources caller × Position) →
      State → State → Nat → Nat → Prop where
  | nil (ordinal : Nat) (state : State) (work : Nat) :
      EventRun pairs Data step ordinal [] state state work work
  | cons {event position rest initial middle final work budget left}
      (entry : At pairs event position) (data : Data event position)
      (read : (step event position entry data initial).run work = (.ok middle,budget))
      (tail : EventRun pairs Data step (entry.ordinal+1) rest middle final budget left) :
      EventRun pairs Data step entry.ordinal ((event,position) :: rest) initial final work left

private def freshVisit {sources caller State}
    (pairs : List (SourceRuntimeContext.Event sources caller × Position))
    (step : (event : SourceRuntimeContext.Event sources caller) → (position : Position) →
      At pairs event position → State → WorkM State) :
    Nat → (ordinal : Nat) → (remaining : List (SourceRuntimeContext.Event sources caller × Position)) →
      pairs.drop ordinal = remaining → State → WorkM State :=
  Nat.rec
    (fun _ordinal remaining _same state => match remaining with
      | [] => pure state
      | _ :: _ => throw .limit)
    (fun _ next ordinal remaining same state => match remaining with
      | [] => pure state
      | (event,position) :: rest => do
        let entry : At pairs event position := ⟨ordinal,headAt pairs ordinal (event,position) rest same⟩
        let checked ← step event position entry state
        next (ordinal+1) rest (tailAt pairs ordinal (event,position) rest same) checked)

private def plannedVisit {artifact : Artifact} (preparation : RuntimeGraphOperation.Preparation artifact) {owner name State}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (pairs : List (SourceRuntimeContext.Event artifact.sources owner × Position))
    (step : (event : SourceRuntimeContext.Event artifact.sources owner) → (position : Position) →
      At pairs event position → (Mode.planned preparation).EventData source event position →
      State → WorkM State) :
    Nat → (ordinal : Nat) → (remaining : List (SourceRuntimeContext.Event artifact.sources owner × Position)) →
      pairs.drop ordinal = remaining → {before after : Queues} →
      RuntimeBodyPlan.Events preparation source remaining before after → State → WorkM State :=
  Nat.rec
    (fun _ordinal remaining _same {_ _} plans state => match remaining,plans with
      | [],.nil _ => pure state
      | _ :: _,.cons _ _ => throw .limit)
    (fun _ next ordinal remaining same {_ _} plans state => match remaining,plans with
      | [],.nil _ => pure state
      | (event,position) :: rest,.cons head tail => do
        let entry : At pairs event position := ⟨ordinal,headAt pairs ordinal (event,position) rest same⟩
        let checked ← step event position entry ⟨_,_,head⟩ state
        next (ordinal+1) rest (tailAt pairs ordinal (event,position) rest same) tail checked)

/-- Both modes consume their actual ordered source/event position. Ordinals
advance with the same tail. The common loop reserves its prefix/list work
before either the whole-body traversal or the selected static traversal. -/
def foldEvents {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name) {State : Type}
    (pairs : List (SourceRuntimeContext.Event artifact.sources owner × Position))
    (step : (event : SourceRuntimeContext.Event artifact.sources owner) → (position : Position) →
      At pairs event position → mode.EventData source event position → State → WorkM State)
    (data : mode.EventsData source pairs) (initial : State) : WorkM State :=
  match mode with
  | .fresh => freshVisit pairs (fun event position entry state => step event position entry () state)
    pairs.length 0 pairs rfl initial
  | .planned preparation => plannedVisit preparation source pairs step pairs.length 0 pairs rfl data.2.2 initial

private theorem freshVisit_trace {sources caller State}
    (pairs : List (SourceRuntimeContext.Event sources caller × Position))
    (step : (event : SourceRuntimeContext.Event sources caller) → (position : Position) →
      At pairs event position → State → WorkM State)
    (fuel ordinal : Nat) (remaining : List (SourceRuntimeContext.Event sources caller × Position))
    (same : pairs.drop ordinal = remaining) (initial final : State) (work left : Nat)
    (read : (freshVisit pairs step fuel ordinal remaining same initial).run work = (.ok final,left)) :
    EventRun pairs (fun _ _ => Unit) (fun event position entry _ => step event position entry)
      ordinal remaining initial final work left := by
  induction fuel generalizing ordinal remaining initial final work left with
  | zero =>
    cases remaining with
    | nil =>
      obtain ⟨rfl,rfl⟩ := pure_success _ _ _ _ read
      exact .nil _ _ _
    | cons head rest => cases read
  | succ fuel ih =>
    cases remaining with
    | nil =>
      obtain ⟨rfl,rfl⟩ := pure_success _ _ _ _ read
      exact .nil _ _ _
    | cons pair rest =>
      rcases pair with ⟨event,position⟩
      let entry : At pairs event position := ⟨ordinal,headAt pairs ordinal (event,position) rest same⟩
      change (do
        let checked ← step event position entry initial
        freshVisit pairs step fuel (ordinal+1) rest (tailAt pairs ordinal (event,position) rest same) checked).run work =
          (.ok final,left) at read
      obtain ⟨middle,budget,head,tail⟩ := bind_success _ _ _ _ _ read
      exact .cons entry () head (ih _ _ _ _ _ _ _ tail)

private theorem plannedVisit_trace {artifact : Artifact}
    (preparation : RuntimeGraphOperation.Preparation artifact) {owner name State}
    (source : SourceRuntimeScope.Subject artifact.sources owner name)
    (pairs : List (SourceRuntimeContext.Event artifact.sources owner × Position))
    (step : (event : SourceRuntimeContext.Event artifact.sources owner) → (position : Position) →
      At pairs event position → (Mode.planned preparation).EventData source event position →
      State → WorkM State)
    (fuel ordinal : Nat) (remaining : List (SourceRuntimeContext.Event artifact.sources owner × Position))
    (same : pairs.drop ordinal = remaining) {before after : Queues}
    (plans : RuntimeBodyPlan.Events preparation source remaining before after)
    (initial final : State) (work left : Nat)
    (read : (plannedVisit preparation source pairs step fuel ordinal remaining same plans initial).run work =
      (.ok final,left)) :
    EventRun pairs ((Mode.planned preparation).EventData source) step
      ordinal remaining initial final work left := by
  induction fuel generalizing ordinal remaining initial final work left before after with
  | zero =>
    cases plans with
    | nil =>
      obtain ⟨rfl,rfl⟩ := pure_success _ _ _ _ read
      exact .nil _ _ _
    | cons head tail => cases read
  | succ fuel ih =>
    cases plans with
    | nil =>
      obtain ⟨rfl,rfl⟩ := pure_success _ _ _ _ read
      exact .nil _ _ _
    | @cons _ _ _ event position rest before between after head tail =>
      let entry : At pairs event position := ⟨ordinal,headAt pairs ordinal (event,position) rest same⟩
      change (do
        let checked ← step event position entry ⟨_,_,head⟩ initial
        plannedVisit preparation source pairs step fuel (ordinal+1) rest
          (tailAt pairs ordinal (event,position) rest same) tail checked).run work = (.ok final,left) at read
      obtain ⟨middle,budget,first,last⟩ := bind_success _ _ _ _ _ read
      exact .cons entry ⟨_,_,head⟩ first (ih _ _ _ _ _ _ _ _ last)

/-- Successful fresh and planned traversal supplies one continuous ordered
trace of exactly its own handler calls. No work reset or alternate handler is
introduced. Source-state invariants must be proved separately for that handler. -/
theorem foldEvents_trace {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name) {State : Type}
    (pairs : List (SourceRuntimeContext.Event artifact.sources owner × Position))
    (step : (event : SourceRuntimeContext.Event artifact.sources owner) → (position : Position) →
      At pairs event position → mode.EventData source event position → State → WorkM State)
    (data : mode.EventsData source pairs) (initial final : State) (work left : Nat)
    (read : (foldEvents mode source pairs step data initial).run work = (.ok final,left)) :
    EventRun pairs (mode.EventData source) step 0 pairs initial final work left := by
  cases mode with
  | fresh =>
    have checked := freshVisit_trace pairs (fun event position entry => step event position entry ())
      pairs.length 0 pairs rfl initial final work left read
    have same : (fun event position entry (_ : Unit) => step event position entry ()) = step := by
      funext event position entry actual
      cases actual
      rfl
    change EventRun pairs (fun _ _ => Unit) step 0 pairs initial final work left
    rw [same] at checked
    exact checked
  | planned preparation =>
    exact plannedVisit_trace preparation source pairs step
      pairs.length 0 pairs rfl data.2.2 initial final work left read

/-- Any invariant must hold for the actual handler and all of its exact
original event/data occurrences. The trace supplies the real intermediate
states and work counters; successful final IR alone is not such a premise. -/
theorem EventRun.invariant {sources caller State pairs Data step ordinal remaining initial final work left}
    (trace : @EventRun sources caller State pairs Data step ordinal remaining initial final work left)
    (property : State → Prop) (opening : property initial)
    (preserves : ∀ event position entry data before after budget rest,
      property before → (step event position entry data before).run budget = (.ok after,rest) → property after) :
    property final := by
  induction trace with
  | nil => exact opening
  | cons entry data read tail ih =>
    exact ih (preserves _ _ entry data _ _ _ _ opening read)

#print axioms foldEvents_trace
#print axioms EventRun.invariant

def selectedOrigin {artifact : Artifact} (mode : Mode artifact) {owner name}
    (source : SourceRuntimeScope.Subject artifact.sources owner name) (positions : List Position)
    (parentEvent : SourceRuntimeContext.StaticEvent artifact.sources owner)
    (children : List (SourceRuntimeContext.Event artifact.sources owner)) (parentPosition : Position)
    (parent : At (source.events.zip positions) (.staticConditional parentEvent children) parentPosition)
    (pureOnly : Bool) (cursor : mode.Cursor)
    (data : mode.EventData source (.staticConditional parentEvent children) parentPosition)
    (selection : {v : Static mode source parentEvent // RuntimeInterval.Computed
      (readStatic mode source parentEvent children parentPosition pureOnly cursor data) v})
    {event position} (entry : At (selection.val.sequence.selected.result.events.zip selection.val.positions) event position) :
    RuntimeSourceEvent.Origin event position :=
  .selected source positions parent selection.val.sequence.selected selection.val.sequence.original
    selection.val.positions selection.val.count entry

end QleisliKernel.Qirf.RuntimeBodyQueries
