import Protocol.ExecutionView.QmatchV5
import QleisliKernel.Target.CanonicalOpenQasmPlacement
import Protocol.ExecutionView.Packet
import QleisliKernel.Qirf.RuntimeBodyOperations

/-! Check the complete original v5 body before comparing its execution view.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.ExecutionView.CheckedQmatchV5
open Gate
open QleisliKernel.Qirf QleisliKernel.SourceTypes

private def outsideRoot {sources catalogue queue} (root : Nat)
    (entry : @SourcePendingMeaning.Entry sources catalogue queue) : Bool :=
  match entry.subject with
  | .demand invocation _ => invocation.id.root != root
  | _ => false

private def meterResiduals {artifact owner name arguments context order runtime}
    {prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context}
    (checked : RuntimeBodyOperations.Checked prepared order runtime) : Finite.WorkM Unit := do
  Finite.exactWork (Exact.charge (16*(prepared.source.pending.entries.length+1)*
    (checked.coverage.residual.length+1)))
  for position in checked.coverage.residual do
    match prepared.source.pending.entries[position.val].subject with
    | .demand invocation _ => Finite.exactWork (Exact.charge (16*(invocation.depth+1)^2))
    | _ => pure ()

structure RootCoverage {artifact owner name arguments context order runtime}
    {prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context}
    (checked : RuntimeBodyOperations.Checked prepared order runtime) where
  root : RuntimeDutyInvocation.Identified prepared.source.pending.queue (.root prepared.source.body)
  rootRead : RuntimeInterval.Computed
    (RuntimeDutyInvocation.identify prepared.source.pending.queue (.root prepared.source.body)) root
  otherRoots : ∀ position ∈ checked.coverage.residual,
    outsideRoot root.record.val prepared.source.pending.entries[position.val] = true

private def readRootCoverage {artifact owner name arguments context order runtime}
    {prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context}
    (checked : RuntimeBodyOperations.Checked prepared order runtime) : Finite.WorkM (RootCoverage checked) := do
  let root ← NaturalAffine.witness
    (RuntimeDutyInvocation.identify prepared.source.pending.queue (.root prepared.source.body))
  meterResiduals checked
  if otherRoots : checked.coverage.residual.all
      (fun position => outsideRoot root.val.record.val prepared.source.pending.entries[position.val]) = true then
    return ⟨root.val,by with_reducible exact root.property,List.all_eq_true.mp otherRoots⟩
  else throw .request

private def recursionOutside {sources catalogue} (root : Nat) :
    @GenericDutyQueue.Item sources catalogue → Bool
  | .pendingRecursion invocation .. => invocation.id.root != root
  | _ => true

/-- Retain the global result when available. Otherwise identify the actual
selected invocation and account for every unresolved recursive edge by
its original root, including edges reached through helpers. -/
inductive RecursionCoverage {artifact owner name arguments context}
    (prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context) where
  | complete (all : prepared.source.pending.queue.complete = true)
  | selected (root : RuntimeDutyInvocation.Identified prepared.source.pending.queue (.root prepared.source.body))
      (rootRead : RuntimeInterval.Computed
        (RuntimeDutyInvocation.identify prepared.source.pending.queue (.root prepared.source.body)) root)
      (otherRoots : ∀ item ∈ prepared.source.pending.queue.items, recursionOutside root.record.val item = true)

private def readRecursionCoverage {artifact owner name arguments context}
    (prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context) :
    Finite.WorkM (RecursionCoverage prepared) := do
  if complete : prepared.source.pending.queue.complete = true then return .complete complete
  let root ← NaturalAffine.witness
    (RuntimeDutyInvocation.identify prepared.source.pending.queue (.root prepared.source.body))
  Finite.exactWork (Exact.charge (16*(prepared.source.pending.entries.length+
    prepared.source.catalogue.records.length+1)))
  let items := prepared.source.pending.queue.items
  for item in items do
    if let .pendingRecursion invocation .. := item then
      Finite.exactWork (Exact.charge (16*(invocation.depth+1)^2))
  if otherRoots : items.all (recursionOutside root.val.record.val) = true then
    return .selected root.val (by with_reducible exact root.property) (List.all_eq_true.mp otherRoots)
  else throw .request

/-- Standalone basis, access and Meaning checks retain the full catalogue and queue.
They cover the selected original invocation and its callees. Other roots
retain their pending positions for separate checks. -/
inductive CheckedScope {artifact owner name arguments context order runtime}
    {prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context}
    (checked : RuntimeBodyOperations.Checked prepared order runtime) where
  | selection (present : 0 < checked.selections.count)
      (acyclic : RecursionCoverage prepared) (complete : checked.coverage.residual = [])
  | basis (noSelections : checked.selections.count = 0)
      (found : ∃ before after,(RuntimeSelectionSteps.readBasisResult checked.checked.result).run before = (.ok true,after))
      (coverage : RootCoverage checked)
  | access (noSelections : checked.selections.count = 0)
      (found : RuntimeInterval.Computed (RuntimeSelectionSteps.readAccessResult checked.checked.result) true)
      (coverage : RootCoverage checked)
  | meaning (noSelections : checked.selections.count = 0)
      (found : ∃ before after,checked.coverage.hasStandaloneMeaning.run before = (.ok true,after))
      (coverage : RootCoverage checked)

def CheckedScope.includes {artifact owner name arguments context order runtime}
    {prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context}
    {checked : RuntimeBodyOperations.Checked prepared order runtime}
    (scope : CheckedScope checked) (position : RuntimeArmDutyCoverage.Position prepared) : Prop :=
  match scope with
  | .selection .. => True
  | .basis _ _ coverage | .access _ _ coverage | .meaning _ _ coverage =>
    outsideRoot coverage.root.record.val prepared.source.pending.entries[position.val] = false

theorem CheckedScope.residual_excluded {artifact owner name arguments context order runtime}
    {prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context}
    {checked : RuntimeBodyOperations.Checked prepared order runtime}
    (scope : CheckedScope checked) (position : RuntimeArmDutyCoverage.Position prepared)
    (within : scope.includes position) : position ∉ checked.coverage.residual := by
  cases scope with
  | selection _ _ complete =>
    rw [complete]
    exact List.not_mem_nil
  | basis _ _ coverage | access _ _ coverage | meaning _ _ coverage =>
    intro remaining
    exact Bool.noConfusion (within.symm.trans (coverage.otherRoots position remaining))

private def readStandaloneScope {artifact owner name arguments context order runtime}
    {prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context}
    (standaloneAccess : Bool) (checked : RuntimeBodyOperations.Checked prepared order runtime)
    (noSelections : checked.selections.count = 0) : Finite.WorkM (CheckedScope checked) := do
  if ← Protocol.QmatchV5.hasMeaningGroup 129 context then
    Finite.guard (!standaloneAccess) .request
    let meaning ← NaturalAffine.witness checked.coverage.hasStandaloneMeaning
    if found : meaning.val = true then
      return .meaning noSelections (found ▸ meaning.property) (← readRootCoverage checked)
    else throw .request
  else if standaloneAccess then
    let access ← NaturalAffine.witness (RuntimeSelectionSteps.readAccessResult checked.checked.result)
    if found : access.val = true then
      return .access noSelections (by with_reducible exact found ▸ access.property) (← readRootCoverage checked)
    else throw .request
  else
    let basis ← NaturalAffine.witness (RuntimeSelectionSteps.readBasisResult checked.checked.result)
    if found : basis.val = true then
      return .basis noSelections (found ▸ basis.property) (← readRootCoverage checked)
    else throw .request

private def readScope {artifact owner name arguments context order runtime}
    {prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context}
    (standaloneAccess : Bool) (checked : RuntimeBodyOperations.Checked prepared order runtime) :
    Finite.WorkM (Except (RuntimeArmDutyCoverage.Position prepared) (CheckedScope checked)) := do
  let selected ← Protocol.QmatchV5.usesSelection 129 context
  Finite.guard (selected == (0 < checked.selections.count)) .request
  if selection : 0 < checked.selections.count then
    Finite.guard (!standaloneAccess) .request
    let acyclic ← readRecursionCoverage prepared
    match unresolved : checked.coverage.residual with
    | [] => return .ok (.selection selection acyclic unresolved)
    | first :: _ => return .error first
  else
    return .ok (← readStandaloneScope standaloneAccess checked (Nat.eq_zero_of_not_pos selection))

private theorem readScope_remaining {artifact owner name arguments context order runtime}
    {prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context}
    (standaloneAccess : Bool) (checked : RuntimeBodyOperations.Checked prepared order runtime)
    (work left : Nat) (first : RuntimeArmDutyCoverage.Position prepared)
    (refused : (readScope standaloneAccess checked).run work = (.ok (.error first),left)) :
    checked.coverage.residual.head? = some first ∧
      prepared.source.pending.entries[first.val].unconsumed = true ∧
      RuntimeArmDutyCoverage.covered checked.coverage.candidates first = false := by
  unfold readScope at refused
  obtain ⟨_,_,_,next⟩ := Finite.bind_success _ _ _ _ _ refused
  obtain ⟨_,_,_,next⟩ := Finite.bind_success _ _ _ _ _ next
  split at next
  · obtain ⟨_,_,_,result⟩ := Finite.bind_success _ _ _ _ _ next
    obtain ⟨_,_,_,result⟩ := Finite.bind_success _ _ _ _ _ result
    split at result
    · cases result
    · rename_i remaining rest positions
      cases result
      have inResidual : first ∈ checked.coverage.residual := by simp [positions]
      change first ∈ checked.coverage.result.residual at inResidual
      rw [checked.coverage.result.exactResidual] at inResidual
      have ⟨required, uncovered⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp inResidual).2
      exact ⟨by simp [positions], required, by simpa using uncovered⟩
  · obtain ⟨_,_,_,finish⟩ := Finite.bind_success _ _ _ _ _ next
    cases finish

structure Original (bytes : ByteArray) where
  body : ByteArray
  requestBytes : ByteArray
  packet : Protocol.Validity.packet bytes = .ok (body,some requestBytes)
  artifact : Artifact
  order : Array Nat
  artifactRead : RuntimeInterval.Computed (Protocol.Qirf.readAll body) (artifact,order)
  request : Protocol.QmatchV5.Request
  requestRead : RuntimeInterval.Computed (Protocol.QmatchV5.readRequest requestBytes) request
  compatible : request.compatible = true
  prepared : RuntimeBodyOperations.Prepared artifact request.source.moduleName request.source.functionName
    request.source.arguments request.context
  preparedRead : RuntimeInterval.Computed (RuntimeBodyOperations.prepare artifact request.source.moduleName
    request.source.functionName request.source.arguments request.context) prepared
  checked : RuntimeBodyOperations.Checked prepared order request.combinedRuntime
  afterPreparation : Finite.SourceBudget
  bodyRead : RuntimeInterval.Computed
    (RuntimeBodyOperations.read prepared order request.combinedRuntime afterPreparation) checked
  sourceScope : CheckedScope checked
  scopeRead : RuntimeInterval.Computed (readScope request.standaloneAccess checked) (.ok sourceScope)
  sourceBudget : Finite.SourceBudget

/-- A classified original duty in a selection with a remaining obligation. -/
private def remainingDuty? {artifact owner name arguments context order runtime}
    {prepared : RuntimeBodyOperations.Prepared artifact owner name arguments context}
    (checked : RuntimeBodyOperations.Checked prepared order runtime)
    (body request : ByteArray) (position : RuntimeArmDutyCoverage.Position prepared)
    (_firstUncovered : checked.coverage.residual.head? = some position ∧
      prepared.source.pending.entries[position.val].unconsumed = true ∧
      RuntimeArmDutyCoverage.covered checked.coverage.candidates position = false) :
    Option SourceEvidence.MeaningLocator := do
  let entry := prepared.source.pending.entries[position.val]
  let .demand _ demand := entry.subject | none
  let origin := demand.source.original.origin
  let token ← origin.tokens.head?
  let bytes := origin.state.prepared.original.envelope.source.toUTF8
  let true := decide (LocatedFacts.TokenBytes bytes token) | none
  let [(row,index)] := artifact.sources.toList.zipIdx.filter (fun (row,_) => row.1 == origin.state.owner)
    | none
  let true := row.2 == origin.state.prepared.original.envelope.source | none
  let subject : SourceEvidence.IdentityLocator :=
    ⟨RequestDigest.sha256 request,RequestDigest.sha256 body,SourceEvidence.snapshotDigest artifact.sources⟩
  return ⟨subject,entry.index.val,index,token.span.startByte,token.span.endByte,
    checked.coverage.candidates.any (·.queueIndex == position)⟩

private def readoutLocator? (artifact : Artifact) (body request : ByteArray)
    (owner : String) (startByte endByte : Nat) : Option SourceEvidence.ReadoutLocator := do
  let [(row,index)] := artifact.sources.toList.zipIdx.filter (fun (row,_) => row.1 == owner) | none
  if startByte < endByte && endByte ≤ row.2.utf8ByteSize then
    return ⟨⟨RequestDigest.sha256 request,RequestDigest.sha256 body,SourceEvidence.snapshotDigest artifact.sources⟩,
      index,startByte,endByte⟩
  else none

private def readOriginalDetailed (bytes : ByteArray) (sourceBudget : Finite.SourceBudget) :
    Finite.WorkM (Except Gate.Error (Original bytes)) := do
  match packet : Protocol.Validity.packet bytes with
  | .error _ => throw .invalid
  | .ok (_,none) => throw .request
  | .ok (body,some requestBytes) =>
    let artifact ← NaturalAffine.witness (Protocol.Qirf.readAll body)
    let request ← NaturalAffine.witness (Protocol.QmatchV5.readRequest requestBytes)
    if compatible : request.val.compatible = true then
      try
        let (prepared,afterPreparation) ← sourceBudget.run <| NaturalAffine.witness
          (RuntimeBodyOperations.prepare artifact.val.1 request.val.source.moduleName
            request.val.source.functionName request.val.source.arguments request.val.context)
        let checked ← NaturalAffine.witness (RuntimeBodyOperations.read prepared.val
          artifact.val.2 request.val.combinedRuntime afterPreparation)
        let (scope,budget) ← checked.val.afterCoverage.run <|
          NaturalAffine.witness (readScope request.val.standaloneAccess checked.val)
        match outcome : scope.val with
        | .error first =>
          have firstUncovered : checked.val.coverage.residual.head? = some first ∧
              prepared.val.source.pending.entries[first.val].unconsumed = true ∧
              RuntimeArmDutyCoverage.covered checked.val.coverage.candidates first = false := by
            obtain ⟨before,after,scanned⟩ := scope.property
            exact readScope_remaining _ _ before after first (outcome ▸ scanned)
          match remainingDuty? checked.val body requestBytes first firstUncovered with
          | some locator => return .error (.sourceEvidenceMeaning locator)
          | none => return .error (.native .request)
        | .ok complete => return .ok ⟨body,requestBytes,packet,artifact.val.1,artifact.val.2,
          by with_reducible exact artifact.property,
          request.val,by with_reducible exact request.property,compatible,
          prepared.val,by with_reducible exact prepared.property,
          checked.val,afterPreparation,by with_reducible exact checked.property,complete,
          by with_reducible exact outcome ▸ scope.property,budget⟩
      catch
        | .readoutAssembly owner startByte endByte =>
          match readoutLocator? artifact.val.1 body requestBytes owner startByte endByte with
          | some locator => return .error (.sourceReadout locator)
          | none => throw .request
        | error => throw error
    else throw .request

def readOriginal (bytes : ByteArray) (sourceBudget : Finite.SourceBudget := .start) :
    Finite.WorkM (Original bytes) := do
  match ← readOriginalDetailed bytes sourceBudget with
  | .error _ => throw .request
  | .ok checked => return checked

private def readForCheck (bytes : ByteArray) (sourceBudget : Finite.SourceBudget) :
    CheckM (Original bytes) := fun work =>
  let (result,left) := (readOriginalDetailed bytes sourceBudget).run work
  let decision := match result with
    | .error error => .error (.native error)
    | .ok (.error error) => .error error
    | .ok (.ok checked) => .ok checked
  (decision,left)

private theorem readForCheck_success (bytes : ByteArray) {sourceBudget : Finite.SourceBudget}
    (checked : Original bytes) (work left : Nat)
    (ok : (readForCheck bytes sourceBudget).run work = (.ok checked,left)) :
    (readOriginal bytes sourceBudget).run work = (.ok checked,left) := by
  simp only [readForCheck,ExceptT.run] at ok
  unfold readOriginal
  rw [Finite.bind_run]
  cases computed : (readOriginalDetailed bytes sourceBudget).run work with
  | mk result remaining =>
    change ExceptT.run (readOriginalDetailed bytes sourceBudget) work = (result,remaining) at computed
    simp only [ExceptT.run] at computed
    rw [computed] at ok
    cases result with
    | error error => cases ok
    | ok result =>
      cases result with
      | error error => cases ok
      | ok original => cases ok; rfl

def description {bytes : ByteArray} (original : Original bytes) : Finite.WorkM Value :=
  ExecutionView.QmatchV5.description original.artifact original.checked.root original.request
    original.body original.requestBytes

def check (bytes supplied : ByteArray) (sourceBudget : Finite.SourceBudget := .start) :
    CheckM (Original bytes) := do
  guard (framed supplied) .invalidView
  let checked ← readForCheck bytes sourceBudget
  let view ← native (description checked)
  let expected ← lift ((encode view).mapError fun _ => .encoding)
  compareSourceEvidence checked.body checked.requestBytes checked.artifact.sources supplied expected
  return checked

structure Binding (bytes supplied : ByteArray) (checked : Original bytes) (work left : Nat)
    (sourceBudget : Finite.SourceBudget := .start) where
  afterCore : Nat
  view : Value
  framed : framed supplied = true
  core : (readOriginal bytes sourceBudget).run work = (.ok checked,afterCore)
  described : (description checked).run afterCore = (.ok view,left)
  compared : encode view = .ok supplied

theorem check_binding (bytes supplied : ByteArray) (checked : Original bytes) (work left : Nat)
    {sourceBudget : Finite.SourceBudget}
    (ok : (check bytes supplied sourceBudget).run work = (.ok checked,left)) :
    Nonempty (Binding bytes supplied checked work left sourceBudget) := by
  unfold check at ok
  obtain ⟨_,a,hf,h⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨result,b,hc,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨view,c,hv,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨expected,d,he,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,e,hs,h⟩ := bind_success _ _ _ _ _ h
  have final : checked = result ∧ left = e := by cases h; exact ⟨rfl,rfl⟩
  rcases final with ⟨rfl,rfl⟩
  have frame := guard_success _ _ _ _ hf
  have encoded := lift_success _ _ _ _ he
  have same := compareSourceEvidence_success _ _ _ _ _ _ _ hs
  have equalData : supplied.data = expected.data := same.1
  have equal : supplied = expected := by cases supplied; cases expected; cases equalData; rfl
  have encoding : encode view = .ok supplied := by
    cases value : encode view <;> simp_all [Except.mapError]
  have start := frame.2
  have encodedWork := encoded.2
  have comparedWork := same.2
  subst a; subst d; subst c
  exact ⟨⟨b,view,frame.1,readForCheck_success _ _ _ _ hc,native_success _ _ _ _ hv,encoding⟩⟩

/-- Every pending position in the reported scope has its own unambiguous
discharge in the original queue. -/
theorem Original.covers {bytes : ByteArray} (original : Original bytes)
    (position : RuntimeArmDutyCoverage.Position original.prepared)
    (within : original.sourceScope.includes position)
    (pending : original.prepared.source.pending.entries[position.val].unconsumed = true) :
    ∃ discharge : RuntimeArmDutyCoverage.Discharge original.checked.coverage.candidates position,
      ⟨position,discharge⟩ ∈ original.checked.coverage.consumed := by
  let coverage := original.checked.coverage
  have all : position ∈ List.finRange original.prepared.source.pending.entries.length := List.mem_finRange _
  have covered : RuntimeArmDutyCoverage.covered coverage.candidates position = true := by
    cases found : RuntimeArmDutyCoverage.covered coverage.candidates position with
    | true => rfl
    | false =>
      have residual : position ∈ coverage.residual := by
        change position ∈ coverage.result.residual
        rw [coverage.result.exactResidual]
        exact List.mem_filter.mpr ⟨all,by simp [RuntimeArmDutyCoverage.remaining,pending,found]⟩
      exact False.elim (original.sourceScope.residual_excluded position within residual)
  have mapped : position ∈ coverage.result.consumed.map (·.1) := by
    rw [coverage.result.exactConsumed]
    exact List.mem_filter.mpr ⟨all,by simp [pending,covered]⟩
  obtain ⟨⟨index,witness⟩,present,same⟩ := List.mem_map.mp mapped
  change index = position at same
  subst index
  exact ⟨witness,present⟩

theorem Original.root_safe {bytes : ByteArray} (original : Original bytes) :
    original.artifact.programs[original.artifact.root]? = some original.checked.root.program ∧
      Semantics.Ownership.OwnershipSafe original.checked.root.program ∧
      Semantics.ClassicalScope.ScopeSafe original.checked.root.program := by
  obtain ⟨_,_,read⟩ := original.checked.fresh
  have root := QleisliKernel.Qirf.Validity.checkRootFromRoots_postcondition _ _ _ _ _ _ _ read
  obtain ⟨_,_,verified⟩ := root.verification
  exact ⟨root.original,Raw.Observation.verify_ownershipSafe _ _ _ _ _ verified,
    Raw.Observation.verify_scopeSafe _ _ _ _ _ verified⟩

open Target.CanonicalOpenQasmPlacement (Match Segment FinishedTrace finishTrace)

/-- Only coordinates in the emitted word are supplied by the producer. Source
offsets, bodies, owner roles and evidence come from the checked root actions. -/
structure WorkspaceAlignment where
  prefixMatches : List Match
  gateCount : Nat
  scratch : Option Nat

/-- Each application can instantiate the independently checked local
workspace at its original position in the closed root. -/
private abbrev WorkspaceBuilder (program : Semantics.Observation.Program) :=
  WorkspaceAlignment → Finite.WorkM (Segment program)

private def workspaceSegment {deps program block} (root : Semantics.Observation.Program)
    (base : Nat) (node : RuntimePureBody.Node deps program block) :
    Option (WorkspaceBuilder root) :=
  match node with
  | .workspace (sources := sources) (caller := caller) (event := event) (children := events)
      (start := start) (count := count) (before := before) interval _ original literal map =>
    some fun plan => do
      Finite.exactWork (Exact.charge (32*(1+base+start+count+root.operations.length)))
      let actual := (root.operations.drop (base+start)).take count
      let localOps := (block.operations.drop start).take count
      if bound : ObservationBinding.lists (ObservationBinding.operation 65) actual localOps = true then
        let same := ObservationBinding.lists_sound (ObservationBinding.operation 65)
          (ObservationBinding.operation_sound 65) _ _ bound
        return ⟨sources,caller,deps,program,block,base,start,count,event,events,original,interval,same,before,
          literal,map,plan.prefixMatches,plan.gateCount,plan.scratch⟩
      else throw .request
  | _ => none

private abbrev WorkspaceTraversal (deps : List Semantics.Finite.Dependency)
    (root : Semantics.Observation.Program) :=
  {program : Semantics.Observation.Program} → {block : RuntimeInterval.Block deps program} →
    Nat → RuntimePureBody.Steps deps program block → Finite.WorkM (List (WorkspaceBuilder root))

/-- Traverse only original named call intervals. Transform proof operands are
separate programs and cannot add source occurrences to the emitted root. -/
private def workspaceSteps {deps} (root : Semantics.Observation.Program) :
    Nat → WorkspaceTraversal deps root :=
  Nat.rec (motive := fun _ => WorkspaceTraversal deps root)
    (fun {_} {_} _ steps => match steps with
      | .nil => pure []
      | .cons .. => throw .limit)
    (fun _ traverse {_} {_} base steps => match steps with
      | .nil => pure []
      | .cons first rest => do
        Finite.exactWork (Exact.charge 32)
        let here ← match first with
          | .pure node => pure ((workspaceSegment root base node).toList)
          | .named (start := start) _ _ _ _ _ _ children => traverse (base+start) children
          | .conditional .. | .routedNamed .. => throw .request
          | _ => pure []
        let tail ← traverse base rest
        Finite.exactWork (Exact.charge here.length)
        return here ++ tail)

def Original.workspaceSegments {bytes : ByteArray} (original : Original bytes) (plans : List WorkspaceAlignment) :
    Finite.WorkM (List (Segment original.checked.root.program)) := do
  let steps := original.checked.checked.result.steps
  Finite.exactWork (Exact.charge (32*(steps.length+plans.length+1)))
  Finite.guard (steps.length ≤ 65536) .limit
  let builders ← workspaceSteps original.checked.root.program 65536 0 (RuntimePureBody.Steps.ofList steps)
  Finite.guard (builders.length == plans.length) .request
  (List.zipWith (fun build plan => build plan) builders plans).mapM id

structure CheckedPlacement {bytes : ByteArray} (original : Original bytes) {targetBytes capacity}
    (target : Target.CanonicalOpenQasmResources.Checked targetBytes capacity) (connected : Nat → Nat → Bool)
    (reserved synthesis : List Nat) (plans : List WorkspaceAlignment) (suffix : List Match) where
  segments : List (Segment original.checked.root.program)
  fromSource : RuntimeInterval.Computed (original.workspaceSegments plans) segments
  trace : FinishedTrace original.checked.root.program original.checked.root.dependencies
    target connected reserved synthesis suffix
  checkedTrace : RuntimeInterval.Computed
    (finishTrace target original.checked.root.program connected reserved segments suffix synthesis
      original.checked.root.dependencies) trace

/-- Check the emitted bytes and workspace intervals from the same original
source decision. The alignment supplies target coordinates only. The
checker derives source intervals and provider dependencies from the accepted
root. The literal target word has no provider references. -/
def Original.checkPlacement {bytes : ByteArray} (original : Original bytes) {targetBytes capacity}
    (target : Target.CanonicalOpenQasmResources.Checked targetBytes capacity) (connected : Nat → Nat → Bool)
    (reserved synthesis : List Nat) (plans : List WorkspaceAlignment) (suffix : List Match) :
    Finite.WorkM (CheckedPlacement original target connected reserved synthesis plans suffix) := do
  Finite.guard original.request.runtime.parameters.isEmpty .request
  let segments ← NaturalAffine.witness (original.workspaceSegments plans)
  let trace ← NaturalAffine.witness
    (finishTrace target original.checked.root.program connected reserved segments.val suffix synthesis
      original.checked.root.dependencies)
  return ⟨segments.val,by exact segments.property,trace.val,by exact trace.property⟩

private def workspaceStep {deps root} (traverse : WorkspaceTraversal deps root)
    {program block} (base : Nat) (first : RuntimePureBody.Step deps program block) :
    Finite.WorkM (List (WorkspaceBuilder root)) :=
  match first with
  | .pure node => pure ((workspaceSegment root base node).toList)
  | .named (start := start) _ _ _ _ _ _ children => traverse (base+start) children
  | .conditional .. | .routedNamed .. => throw .request
  | _ => pure []

private theorem workspaceSteps_visit {deps root program block} (fuel base : Nat)
    (first : RuntimePureBody.Step deps program block) (rest : RuntimePureBody.Steps deps program block) :
    workspaceSteps root (fuel+1) base (.cons first rest) = (do
      Finite.exactWork (Exact.charge 32)
      let here ← workspaceStep (workspaceSteps root fuel) base first
      let tail ← workspaceSteps root fuel base rest
      Finite.exactWork (Exact.charge here.length)
      pure (here ++ tail)) := by
  cases first <;> rfl

private def WorkspaceBuilder.keepsDependencies {root : Semantics.Observation.Program}
    (builder : WorkspaceBuilder root) (dependencies : List Semantics.Finite.Dependency) : Prop :=
  ∀ plan segment work left,
    (builder plan).run work = (.ok segment,left) → segment.dependencies = dependencies

private theorem workspaceSegment_dependencies {deps program block} {root : Semantics.Observation.Program}
    {base : Nat} {node : RuntimePureBody.Node deps program block} {builder : WorkspaceBuilder root}
    (built : workspaceSegment root base node = some builder) : builder.keepsDependencies deps := by
  unfold workspaceSegment at built
  split at built
  · obtain rfl := Option.some.inj built
    intro plan segment work left checked
    obtain ⟨_,_,_,completed⟩ := Finite.bind_success _ _ _ _ _ checked
    dsimp only at completed
    split at completed
    · obtain ⟨rfl,_⟩ := Finite.pure_success _ _ _ _ completed
      rfl
    · cases completed
  · cases built

private theorem workspaceSteps_dependencies {deps : List Semantics.Finite.Dependency}
    (root : Semantics.Observation.Program) (fuel : Nat)
    {program : Semantics.Observation.Program} {block : RuntimeInterval.Block deps program}
    {base work left : Nat} {steps : RuntimePureBody.Steps deps program block}
    {builders : List (WorkspaceBuilder root)}
    (checked : (workspaceSteps root fuel base steps).run work = (.ok builders,left)) :
    ∀ builder ∈ builders, builder.keepsDependencies deps := by
  induction fuel generalizing program block base work left builders with
  | zero =>
    cases steps with
    | nil =>
      obtain ⟨rfl,_⟩ := Finite.pure_success _ _ _ _ checked
      simp
    | cons _ _ => cases checked
  | succ fuel ih =>
    cases steps with
    | nil =>
      obtain ⟨rfl,_⟩ := Finite.pure_success _ _ _ _ checked
      simp
    | cons first rest =>
      rw [workspaceSteps_visit] at checked
      obtain ⟨_,_,_,afterCharge⟩ := Finite.bind_success _ _ _ _ _ checked
      obtain ⟨here,_,head,afterHead⟩ := Finite.bind_success _ _ _ _ _ afterCharge
      obtain ⟨tail,_,tailRead,afterTail⟩ := Finite.bind_success _ _ _ _ _ afterHead
      obtain ⟨_,_,_,finished⟩ := Finite.bind_success _ _ _ _ _ afterTail
      obtain ⟨rfl,_⟩ := Finite.pure_success _ _ _ _ finished
      intro builder member
      rcases List.mem_append.mp member with chosen | later
      · cases first with
        | pure node =>
          simp only [workspaceStep] at head
          obtain ⟨rfl,_⟩ := Finite.pure_success _ _ _ _ head
          cases selected : workspaceSegment root base node with
          | none => simp [selected] at chosen
          | some found =>
            have same : builder = found := by simpa [selected] using chosen
            subst builder
            exact workspaceSegment_dependencies selected
        | named _ _ _ _ _ _ children => exact ih head builder chosen
        | conditional _ _ _ _ _ _ _ _ | routedNamed _ _ => cases head
        | gap _ | observation _ =>
          simp only [workspaceStep] at head
          obtain ⟨rfl,_⟩ := Finite.pure_success _ _ _ _ head
          cases chosen
      · exact ih tailRead builder later

private theorem buildWorkspaceDependencies {root : Semantics.Observation.Program}
    {deps : List Semantics.Finite.Dependency} (builders : List (WorkspaceBuilder root))
    (all : ∀ builder ∈ builders, builder.keepsDependencies deps)
    (plans : List WorkspaceAlignment) {segments : List (Segment root)} {work left : Nat}
    (checked : ((List.zipWith (fun (build : WorkspaceBuilder root) plan => build plan) builders plans).mapM id).run work = (.ok segments,left)) :
    ∀ segment ∈ segments, segment.dependencies = deps := by
  induction builders generalizing plans segments work left with
  | nil =>
    obtain ⟨rfl,_⟩ := Finite.pure_success _ _ _ _ checked
    simp
  | cons builder rest ih =>
    cases plans with
    | nil =>
      obtain ⟨rfl,_⟩ := Finite.pure_success _ _ _ _ checked
      simp
    | cons plan later =>
      simp only [List.zipWith_cons_cons,List.mapM_cons,id] at checked
      obtain ⟨first,_,head,continuation⟩ := Finite.bind_success _ _ _ _ _ checked
      obtain ⟨tail,_,tailRead,finish⟩ := Finite.bind_success _ _ _ _ _ continuation
      obtain ⟨rfl,_⟩ := Finite.pure_success _ _ _ _ finish
      intro segment member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact all builder List.mem_cons_self _ _ _ _ head
      · exact ih (fun _ member => all _ (List.mem_cons_of_mem _ member)) later tailRead segment inTail

/-- Every source workspace builder uses the original root's checked
provider dependencies. The alignment supplies coordinates only. -/
theorem Original.workspaceDependencies {bytes : ByteArray} (original : Original bytes)
    {plans : List WorkspaceAlignment} {segments : List (Segment original.checked.root.program)} {work left : Nat}
    (checked : (original.workspaceSegments plans).run work = (.ok segments,left)) :
    ∀ segment ∈ segments, segment.dependencies = original.checked.root.dependencies := by
  unfold Original.workspaceSegments at checked
  obtain ⟨_,_,_,charged⟩ := Finite.bind_success _ _ _ _ _ checked
  obtain ⟨_,_,_,bounded⟩ := Finite.bind_success _ _ _ _ _ charged
  obtain ⟨builders,_,read,afterRead⟩ := Finite.bind_success _ _ _ _ _ bounded
  obtain ⟨_,_,_,filled⟩ := Finite.bind_success _ _ _ _ _ afterRead
  exact buildWorkspaceDependencies builders (workspaceSteps_dependencies _ _ read) plans filled

/-- In the actual complete placement trace each workspace interprets
contract references using the same dependency table as the root replay. -/
theorem CheckedPlacement.workspaceDependencies {bytes : ByteArray} {original : Original bytes}
    {targetBytes capacity} {target : Target.CanonicalOpenQasmResources.Checked targetBytes capacity}
    {connected reserved synthesis plans suffix}
    (checked : CheckedPlacement original target connected reserved synthesis plans suffix) :
    ∃ segments, checked.trace.recorded.trace.RecordsSegments segments ∧
      ∀ segment ∈ segments, segment.dependencies = original.checked.root.dependencies := by
  obtain ⟨_,_,checkedTrace⟩ := checked.checkedTrace
  obtain ⟨_,_,fromSource⟩ := checked.fromSource
  exact ⟨_,Target.CanonicalOpenQasmPlacement.finishTrace_segments checkedTrace,
    original.workspaceDependencies fromSource⟩

#print axioms CheckedPlacement.workspaceDependencies

def input (value : Packet.Input) (sourceBudget : Finite.SourceBudget := .start) :
    CheckM (Original value.original) :=
  match value.scope with
  | .execution => check value.original value.graph sourceBudget
  | .inspection | .caller => throw .packet

/-- The nested placement profile shares its one original packet allowance.
A finite source request has its own bounded source balance. The protocol
selects the profile, and the supplied bytes cannot choose a balance. -/
def runWith (sourceBudget : Finite.SourceBudget) (bytes : ByteArray) :
    CheckM (Σ value : Packet.Input, Original value.original) := do
  let value ← lift (Packet.read bytes)
  return ⟨value,← input value sourceBudget⟩

theorem runWith_binding {sourceBudget : Finite.SourceBudget} (bytes : ByteArray)
    (checked : Σ value : Packet.Input, Original value.original)
    (work left : Nat) (ok : (runWith sourceBudget bytes).run work = (.ok checked,left)) :
    Packet.read bytes = .ok checked.1 ∧ checked.1.scope = .execution ∧
      Nonempty (Binding checked.1.original checked.1.graph checked.2 work left sourceBudget) := by
  unfold runWith at ok
  obtain ⟨value,middle,packet,rest⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨original,budget,consumed,returned⟩ := bind_success _ _ _ _ _ rest
  have parsed := lift_success _ _ _ _ packet
  have start := parsed.2
  subst middle
  have final : checked = ⟨value,original⟩ ∧ left = budget := by cases returned; exact ⟨rfl,rfl⟩
  rcases final with ⟨rfl,rfl⟩
  cases scope : value.scope with
  | inspection => simp only [input,scope] at consumed; cases consumed
  | caller => simp only [input,scope] at consumed; cases consumed
  | execution =>
    simp only [input,scope] at consumed
    exact ⟨parsed.1,rfl,check_binding _ _ _ _ _ consumed⟩


def run (bytes : ByteArray) : CheckM (Σ value : Packet.Input, Original value.original) :=
  runWith .start bytes

theorem run_binding (bytes : ByteArray) (checked : Σ value : Packet.Input, Original value.original)
    (work left : Nat) (ok : (run bytes).run work = (.ok checked,left)) :
    Packet.read bytes = .ok checked.1 ∧ checked.1.scope = .execution ∧
      Nonempty (Binding checked.1.original checked.1.graph checked.2 work left) :=
  runWith_binding (sourceBudget := .start) bytes checked work left ok

/-- A successful native execution request ties each required occurrence in its
scope to the original queue row and a unique discharge. -/
theorem run_original_occurrence (bytes : ByteArray)
    (checked : Σ value : Packet.Input, Original value.original)
    (work left : Nat) (ok : (run bytes).run work = (.ok checked,left))
    (position : RuntimeArmDutyCoverage.Position checked.2.prepared)
    (within : checked.2.sourceScope.includes position)
    (required : checked.2.prepared.source.pending.entries[position.val].unconsumed = true) :
    Packet.read bytes = .ok checked.1 ∧ checked.1.scope = .execution ∧
      Protocol.Validity.packet checked.1.original =
        .ok (checked.2.body,some checked.2.requestBytes) ∧
      ∃ (index : Fin checked.2.prepared.source.pending.queue.items.length)
        (discharge : RuntimeArmDutyCoverage.Discharge checked.2.checked.coverage.candidates position),
        index.val = position.val ∧
        checked.2.prepared.source.pending.entries[position.val].subject =
          checked.2.prepared.source.pending.queue.items[index.val]'index.isLt ∧
        ⟨position,discharge⟩ ∈ checked.2.checked.coverage.consumed ∧
        ∀ other : RuntimeArmDutyCoverage.Discharge checked.2.checked.coverage.candidates position,
          other = discharge := by
  obtain ⟨packet,scope,_⟩ := run_binding bytes checked work left ok
  obtain ⟨discharge,retained⟩ := checked.2.covers position within required
  let entry := checked.2.prepared.source.pending.entries[position.val]
  exact ⟨packet,scope,checked.2.packet,entry.index,discharge,
    RuntimeArmDutyCoverage.original_index position,entry.atIndex,retained,
    fun other => other.unique_at_position discharge⟩


namespace PlacementPacket
open QleisliKernel.Target

structure PacketParts where
  source : ByteArray
  target : ByteArray
  alignment : ByteArray

/-- QTP1 carries the original QLV3 packet, literal target bytes and an alignment
proposal. All three lengths are checked before slicing the transport. -/
def split (bytes : ByteArray) : Except Gate.Error PacketParts := do
  if bytes.size < 16 || bytes.size > Packet.maxPacketBytes ||
      bytes.extract 0 4 != "QTP1".toUTF8 then throw .packet
  let sourceBytes := Packet.u32 bytes 4
  let targetBytes := Packet.u32 bytes 8
  let alignmentBytes := Packet.u32 bytes 12
  let targetStart := 16 + sourceBytes
  let alignmentStart := targetStart + targetBytes
  if sourceBytes < 28 || targetBytes == 0 || targetBytes > 1048576 ||
      alignmentBytes > 1048576 || bytes.size != alignmentStart + alignmentBytes then
    throw .packet
  return ⟨bytes.extract 16 targetStart, bytes.extract targetStart alignmentStart,
    bytes.extract alignmentStart bytes.size⟩

structure Alignment where
  capacity : Nat
  edges : List (Nat × Nat)
  reserved : List Nat
  synthesis : List Nat
  plans : List WorkspaceAlignment
  suffix : List Match

def Alignment.connected (alignment : Alignment) (a b : Nat) : Bool :=
  alignment.edges.contains (min a b, max a b)

private abbrev Reader := StateT Nat (Except Gate.Error)

private def natural (bytes : ByteArray) : Reader Nat := do
  let offset ← get
  if offset + 4 > bytes.size then throw .packet
  set (offset + 4)
  return Packet.u32 bytes offset

private def items {α : Type} (bytes : ByteArray) (cap : Nat) (read : Reader α) : Reader (List α) := do
  let count ← natural bytes
  let offset ← get
  -- Each element begins with at least one u32. Reject bad counts before allocation.
  if count > cap || count > (bytes.size - offset)/4 then throw .packet
  (List.range count).mapM fun _ => read

private def wires (bytes : ByteArray) : Reader (List Nat) :=
  items bytes 12 (natural bytes)

private def action (bytes : ByteArray) : Reader Match := do
  match ← natural bytes with
  | 0 => return .original
  | 1 => return .route
  | 2 => return .decomposed (← natural bytes)
  | 3 => return .synthesized (← natural bytes) (← wires bytes)
  | 4 => return .optimized (← natural bytes) (← natural bytes) (← wires bytes)
  | _ => throw .packet

private def workspace (bytes : ByteArray) : Reader WorkspaceAlignment := do
  let prefixSteps ← items bytes 65536 (action bytes)
  let gates ← natural bytes
  let scratch ← natural bytes
  if scratch > 12 then throw .packet
  return ⟨prefixSteps,gates,if scratch == 12 then none else some scratch⟩

private def readAlignment (bytes : ByteArray) : Reader Alignment := do
  let capacity ← natural bytes
  if capacity > 12 then throw .packet
  let edges ← items bytes 66 (do
    let a ← natural bytes
    let b ← natural bytes
    if a ≥ b || b ≥ capacity then throw .packet
    return (a,b))
  if edges.eraseDups != edges then throw .packet
  let reserved ← wires bytes
  let synthesis ← wires bytes
  let plans ← items bytes 65536 (workspace bytes)
  let suffix ← items bytes 65536 (action bytes)
  return ⟨capacity,edges,reserved,synthesis,plans,suffix⟩

/-- The plan is only a producer proposal. Precharge its byte traversal before
allocating lists, and use the same work state for source and target checking. -/
def alignment (bytes : ByteArray) : CheckM Alignment := do
  guard (bytes.size ≤ 1048576) .packet
  native (Finite.exactWork (Exact.charge (8*(bytes.size+1))))
  let (proposal,offset) ← lift ((readAlignment bytes).run 0)
  guard (offset == bytes.size) .packet
  return proposal

structure Checked (bytes : ByteArray) where
  parts : PacketParts
  framed : split bytes = .ok parts
  proposal : Alignment
  source : Σ value : Packet.Input, Original value.original
  target : CanonicalOpenQasmResources.Checked parts.target proposal.capacity
  placement : CheckedPlacement source.2 target proposal.connected proposal.reserved proposal.synthesis
    proposal.plans proposal.suffix

private def verify (bytes : ByteArray) : CheckM (Checked bytes) := do
  match framed : split bytes with
  | .error error => throw error
  | .ok parts =>
    let proposal ← alignment parts.alignment
    let source ← CheckedQmatchV5.runWith .shared parts.source
    let target ← native (CanonicalOpenQasmResources.check parts.target proposal.capacity)
    let placement ← native (source.2.checkPlacement target proposal.connected proposal.reserved
      proposal.synthesis proposal.plans proposal.suffix)
    return ⟨parts,framed,proposal,source,target,placement⟩

/-- Recheck the original source envelope, then independently decode and check
the emitted OpenQASM under the supplied placement proposal. -/
def check (bytes : ByteArray) : CheckM (Checked bytes) := do
  guard (bytes.size ≤ Packet.maxPacketBytes) .packet
  native (Finite.exactWork (Exact.charge (bytes.size+1)))
  verify bytes

theorem check_binding (bytes : ByteArray) (checked : Checked bytes) (work left : Nat)
    (ok : (check bytes).run work = (.ok checked,left)) :
    ∃ afterFrame afterPlan afterSource afterTarget,
      (Finite.exactWork (Exact.charge (bytes.size+1))).run work = (.ok (),afterFrame) ∧
      (alignment checked.parts.alignment).run afterFrame = (.ok checked.proposal,afterPlan) ∧
      (CheckedQmatchV5.runWith .shared checked.parts.source).run afterPlan = (.ok checked.source,afterSource) ∧
      (CanonicalOpenQasmResources.check checked.parts.target checked.proposal.capacity).run afterSource =
        (.ok checked.target,afterTarget) ∧
      (checked.source.2.checkPlacement checked.target checked.proposal.connected checked.proposal.reserved
        checked.proposal.synthesis checked.proposal.plans checked.proposal.suffix).run afterTarget =
        (.ok checked.placement,left) := by
  unfold check at ok
  obtain ⟨_,start,gated,afterGuard⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,afterFrame,charged,stages⟩ := bind_success _ _ _ _ _ afterGuard
  have entered := (guard_success _ _ _ _ gated).2
  subst start
  clear ok afterGuard gated
  unfold verify at stages
  split at stages
  · change (Except.error _,afterFrame) = (.ok checked,left) at stages
    cases stages
  · obtain ⟨proposal,afterPlan,plan,rest⟩ := bind_success _ _ _ _ _ stages
    obtain ⟨source,afterSource,sourceRun,rest⟩ := bind_success _ _ _ _ _ rest
    obtain ⟨target,afterTarget,targetRun,rest⟩ := bind_success _ _ _ _ _ rest
    obtain ⟨placement,remaining,placementRun,returned⟩ := bind_success _ _ _ _ _ rest
    cases returned
    exact ⟨afterFrame,afterPlan,afterSource,afterTarget,native_success _ _ _ _ charged,
      plan,sourceRun,native_success _ _ _ _ targetRun,native_success _ _ _ _ placementRun⟩

theorem Checked.source_bound {bytes : ByteArray} (checked : Checked bytes) (work left : Nat)
    (ok : (check bytes).run work = (.ok checked,left)) :
    ∃ afterPlan afterSource,
      Packet.read checked.parts.source = .ok checked.source.1 ∧ checked.source.1.scope = .execution ∧
        Nonempty (Binding checked.source.1.original checked.source.1.graph checked.source.2
          afterPlan afterSource .shared) := by
  obtain ⟨_,afterPlan,afterSource,_,_,_,sourceRun,_,_⟩ := check_binding _ _ _ _ ok
  exact ⟨afterPlan,afterSource,runWith_binding _ _ _ _ sourceRun⟩

theorem Checked.target_counts {bytes : ByteArray} (checked : Checked bytes) :
    (CanonicalOpenQasmResources.decode checked.parts.target).map
      CanonicalOpenQasmResources.Circuit.counts = some checked.target.circuit.counts := by
  rw [checked.target.original]
  rfl

theorem Checked.covers_workspace_peak {bytes : ByteArray} (checked : Checked bytes) :
    checked.placement.trace.recorded.peakWires ≤ checked.target.circuit.counts.reserved := by
  exact checked.placement.trace.recorded.trace.peakWires_le

end PlacementPacket

#print axioms check_binding
#print axioms Original.covers
#print axioms Original.root_safe
#print axioms run_binding
#print axioms run_original_occurrence
#print axioms PlacementPacket.check_binding
#print axioms PlacementPacket.Checked.source_bound
#print axioms PlacementPacket.Checked.target_counts
#print axioms PlacementPacket.Checked.covers_workspace_peak
end QleisliKernel.Protocol.ExecutionView.CheckedQmatchV5
