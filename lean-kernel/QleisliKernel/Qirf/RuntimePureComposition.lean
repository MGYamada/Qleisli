import QleisliKernel.Qirf.RuntimePureBody

/-! Structural composition of the actual retained pure source intervals.
No joined code matrix is built. Literal partitions retain the original Raw
trace, caller frame and final owner order; sector lifting reuses the existing
universal restriction theorem. The code-lifting algebra below preserves errors
and arbitrary reference-indexed amplitude families without a separability
premise. Instantiating that algebra with every Raw localization and complete
typed-forest code is still required before full root semantic admission.
This preparation issues no handle and proves no general AST/runtime theorem.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Qirf.RuntimePureComposition
open QleisliKernel QleisliKernel.Finite QleisliKernel.SourceTypes
open RuntimePureBody RuntimeOwnerMap

structure Local {dependencies program} (block : RuntimeInterval.Block dependencies program) where
  start : Nat
  count : Nat
  inputs : List Nat
  outputs : List Nat
  inputRoles : List Owner
  outputRoles : List Owner
  interval : RuntimeInterval.Checked block start count
  selected : List Semantics.Raw.Port
  returned : List Semantics.Raw.Port
  operations : List Semantics.Raw.Op
  literal : (block.operations.drop start).take count = operations.map Semantics.Observation.Op.pure
  spectators : PureInterval.spectators interval.before inputs = PureInterval.spectators interval.after outputs

private def pureLocal {dependencies program block arity start count inputs outputs roles}
    (frame : @RuntimePureInterval.Checked dependencies program block arity start count inputs outputs roles) :
    Local block :=
  ⟨start,count,inputs,outputs,roles,roles,frame.interval,frame.selected,frame.returned,
    frame.operations,frame.literal,frame.spectators⟩

def region {dependencies program block} : Node dependencies program block → Local block
  | .primitive action _ => pureLocal action.interval
  | .structural (start := start) (count := count) action =>
    ⟨start,count,action.inputs.map (·.token),action.outputs.map (·.token),action.inputRoles,action.outputRoles,
      action.interval,action.inputs,action.outputs,[action.operation],action.literal,action.spectators⟩
  | .register (start := start) (count := count) (event := event) _ action =>
    ⟨start,count,action.inputs.map (·.token),action.outputs.map (·.token),event.consumed,event.allocated,
      action.interval,action.inputs,action.outputs,action.operations,action.literal,action.spectators⟩
  | .basis (start := start) (count := count) (event := event) interval _ _ action =>
    let op := Semantics.Raw.Op.liftBasis action.input.port.token action.output.token action.output.wires action.table
    ⟨start,count,[action.input.port.token],[action.output.token],[event.input],[event.output],
      interval,[action.input.port],[action.output],[op],action.literal,action.spectators⟩
  | .computed (start := start) (count := count) (event := event) interval _ _ action =>
    let literal := action.literal
    ⟨start,count,[literal.input.port.token],[literal.output.token],[event.input],[event.input],
      interval,[literal.input.port],[literal.output],[literal.operation],literal.literal,literal.spectators⟩
  | .certifiedComputed (start := start) (count := count) (event := event) interval _ _ action =>
    let literal := action.literal
    ⟨start,count,[literal.input.port.token],[literal.output.token],[event.input],[event.input],
      interval,[literal.input.port],[literal.output],[literal.operation],literal.original,literal.spectators⟩
  | .structuralComputed (start := start) (count := count) (event := event) interval _ action =>
    let checked := action.checked
    ⟨start,count,[checked.raw.input.token],[action.packet.output],[event.input],[event.input],
      interval,[checked.raw.input],[checked.output],[action.packet.operation],action.literal,
      by
        have same := checked.spectators
        rw [action.afterQuantum] at same
        exact same⟩
  | .workspace (start := start) (count := count) (event := event) interval _ _ action _ =>
    let scratch := action.scratch.map (·.port)
    ⟨start,count,RuntimeWorkspace.outputTokens action.input.port.token (scratch.map (·.token)),
      RuntimeWorkspace.outputTokens action.emitted.dataOut action.emitted.scratchOut,
      event.input :: (action.scratch.map (fun _ => event.scratch)).toList,
      event.dataOut :: (action.scratchOut.map (fun _ => event.scratchOut)).toList,
      interval,action.input.port :: scratch.toList,action.dataOut :: action.scratchOut.toList,
      action.operations,action.originalOperations,action.spectators⟩
  | .named (start := start) (count := count) (inputs := inputs) event frame _ _ boundary _ =>
    ⟨start,count,inputs,boundary.returned.map (·.token),event.inputOwners,
      SourceRuntimeValues.valueOwners event.value,frame.interval,frame.selected,boundary.returned,
      frame.operations,frame.literal,boundary.spectators⟩
  | .operation frame .. => pureLocal frame
  | .rectangularOperation (start := start) (count := count) checked =>
    ⟨start,count,[checked.entry.port.token],[checked.returned.token],
      [checked.source.input],[checked.source.output],checked.frame.interval,checked.frame.selected,
      checked.frame.returned,checked.frame.operations,checked.frame.literal,checked.frame.spectators⟩
  | .transform (event := event) _ _ _ _ _ owners _ _ =>
    { (pureLocal owners.literal) with outputRoles := RuntimeTransformOwners.outputs event }
  | .exclusive (start := start) (count := count) (access := access) _ action _ _ =>
    let size := RuntimeExclusiveAction.routeCount access
    let literal := action.literal
    ⟨start-size,size+count+size,action.inputs.map (·.token),action.outputs.map (·.token),
      RuntimeExclusiveAction.inputRoles access,RuntimeExclusiveAction.outputRoles access,
      literal.interval,literal.selected,literal.returned,literal.operations,literal.literal,literal.spectators⟩
  | .selection frame .. => pureLocal frame

def operations {dependencies program block} (node : Node dependencies program block) : List Semantics.Raw.Op :=
  (region node).operations

/-- Every caller spectator, including distinct zero-width owners, is retained
by this same interval. No tensor-product state assumption occurs here. -/
theorem spectators {dependencies program block} (node : Node dependencies program block) :
    PureInterval.spectators (region node).interval.before (region node).inputs =
      PureInterval.spectators (region node).interval.after (region node).outputs :=
  (region node).spectators

inductive Covers {dependencies program} {block : RuntimeInterval.Block dependencies program} :
    Nat → List (Node dependencies program block) → Nat → Prop where
  | nil (cursor : Nat) : Covers cursor [] cursor
  | cons {cursor finish node nodes} (atCursor : (region node).start = cursor)
      (rest : Covers (cursor+(region node).count) nodes finish) : Covers cursor (node::nodes) finish

theorem Covers.literalRemaining {dependencies program block cursor nodes finish}
    (cover : @Covers dependencies program block cursor nodes finish) :
    (nodes.flatMap operations).map Semantics.Observation.Op.pure ++ block.operations.drop finish =
      block.operations.drop cursor := by
  induction cover with
  | nil cursor => rfl
  | @cons cursor finish node nodes atCursor rest ih =>
    simp only [List.flatMap_cons,List.map_append,List.append_assoc,ih]
    change (region node).operations.map Semantics.Observation.Op.pure ++
      block.operations.drop (cursor+(region node).count) = block.operations.drop cursor
    rw [← (region node).literal,atCursor]
    simpa only [List.drop_drop] using List.take_append_drop (region node).count (block.operations.drop cursor)

theorem Covers.literal {dependencies program block nodes}
    (cover : @Covers dependencies program block 0 nodes block.operations.length) :
    (nodes.flatMap operations).map Semantics.Observation.Op.pure = block.operations := by
  simpa only [List.drop_length,List.append_nil,List.drop_zero] using cover.literalRemaining

private def readCover {dependencies program block}
    (nodes : List (Node dependencies program block)) (cursor : Nat) :
    WorkM (PLift (Covers cursor nodes block.operations.length)) :=
  let visit : Nat → (nodes : List (Node dependencies program block)) → (cursor : Nat) →
      WorkM (PLift (Covers cursor nodes block.operations.length)) :=
    Nat.rec (fun _ _ => throw .limit) (fun _ next nodes cursor =>
      match nodes with
      | [] =>
        if finished : cursor = block.operations.length then
          pure ⟨by rw [← finished]; exact Covers.nil cursor⟩
        else throw .request
      | node :: nodes => do
        if atCursor : (region node).start = cursor then
          let rest ← next nodes (cursor+(region node).count)
          return ⟨.cons atCursor rest.down⟩
        else throw .request)
  visit (nodes.length+1) nodes cursor

structure Partition {dependencies program} (block : RuntimeInterval.Block dependencies program)
    (nodes : List (Node dependencies program block)) : Type where
  cover : Covers 0 nodes block.operations.length
  literal : (nodes.flatMap operations).map Semantics.Observation.Op.pure = block.operations

/-- Only actual literal operations are compared. This check does not enumerate
the caller's quantum states or construct its combined owner code. -/
def readPartition {dependencies program block} (nodes : List (Node dependencies program block)) :
    WorkM (Partition block nodes) := do
  exactWork (Exact.charge (32*(nodes.length+block.operations.length+1)+
    (nodes.map fun node => Raw.rawFields
      (RuntimePureInterval.fragment (region node).selected (operations node) (region node).outputs)).sum))
  let cover ← readCover nodes 0
  return ⟨cover.down,cover.down.literal⟩

/-- Grouping the same operations into source intervals preserves the complete
independent trace, its ordered frame and the first missing-operand failure. -/
theorem executeChunks (chunks : List (List Semantics.Raw.Op)) (initial : Semantics.RawTrace.Prepared) :
    chunks.flatten.foldlM Semantics.RawTrace.advance initial =
      chunks.foldlM (fun state chunk => chunk.foldlM Semantics.RawTrace.advance state) initial := by
  induction chunks generalizing initial with
  | nil => rfl
  | cons chunk chunks ih =>
    rw [List.flatten_cons,List.foldlM_append,List.foldlM_cons]
    cases executed : chunk.foldlM Semantics.RawTrace.advance initial with
    | none => rfl
    | some next => simpa only [bind,Option.bind] using ih next

/-- One literal partition of the actual original pure root. This shared
component contains no source substitution, owner transfer or operator claim;
each source reader retains those separate obligations in its own receipts. -/
structure Original (root : Validity.Root)
    (block : RuntimeInterval.Block root.dependencies root.program)
    (nodes : List (Node root.dependencies root.program block)) where
  partition : Partition block nodes
  raw : Semantics.Raw.Program
  original : Sector.project root.program = some raw
  operations : raw.operations = nodes.flatMap RuntimePureComposition.operations

def readOriginal (root : Validity.Root) {block : RuntimeInterval.Block root.dependencies root.program}
    (nodes : List (Node root.dependencies root.program block)) : WorkM (Original root block nodes) := do
  let partition ← readPartition nodes
  exactWork (Exact.charge (32*(root.program.operations.length+root.program.inputs.length+
    root.program.outputs.length+nodes.length+1)))
  match original : Sector.project root.program with
  | none => throw .request
  | some raw =>
    if operations : raw.operations = nodes.flatMap RuntimePureComposition.operations then
      return ⟨partition,raw,original,operations⟩
    else throw .request

theorem Original.originalRoot {root block nodes} (original : Original root block nodes) :
    root.program = Semantics.Ownership.pureProgram original.raw :=
  (Sector.project_bound _ _ original.original).1

theorem Original.orderedExecution {root block nodes} (original : Original root block nodes)
    (state : Semantics.RawTrace.Prepared) :
    original.raw.operations.foldlM Semantics.RawTrace.advance state =
      (nodes.map RuntimePureComposition.operations).foldlM
        (fun state chunk => chunk.foldlM Semantics.RawTrace.advance state) state := by
  rw [original.operations]
  exact executeChunks (nodes.map RuntimePureComposition.operations) state

theorem Original.orderedRootTrace {root block nodes} (original : Original root block nodes) :
    Semantics.RawTrace.run original.raw = (do
      let state := Semantics.RawTrace.initial original.raw.inputs
      let final ← (nodes.map RuntimePureComposition.operations).foldlM
        (fun state chunk => chunk.foldlM Semantics.RawTrace.advance state)
        ⟨state,[],state.frame.length⟩
      pure (Semantics.RawTrace.finish original.raw final)) := by
  simp only [Semantics.RawTrace.run]
  rw [original.orderedExecution]

structure Prepared (artifact : Artifact) (root : Validity.Root) {owner name signature}
    (body : @SourceRuntimeTrace.Body artifact.sources owner name signature)
    (request : RuntimeContextRequest.Context) (initial : Map)
    (checked : RuntimePureBody.Checked artifact root body root.program request initial) where
  partition : Partition checked.result.prepared.block checked.result.actions
  raw : Semantics.Raw.Program
  original : Sector.project root.program = some raw
  operations : raw.operations = checked.result.actions.flatMap RuntimePureComposition.operations
  sourceBalance : (SourceRuntimeValues.owners body.checked.summary.initial ++ body.checked.summary.allocated).Perm
    (SourceRuntimeValues.valueOwners body.checked.summary.value ++ body.checked.summary.consumed)
  issued : checked.result.history.issued =
    body.checked.summary.parameterValues.flatMap SourceRuntimeValues.valueOwners ++ body.checked.summary.allocated
  retired : checked.result.retired = body.checked.summary.consumed
  nextOrdinal : checked.result.history.nextOrdinal = body.checked.summary.nextOrdinal
  finalOwners : RuntimeOwnerMap.Checked (SourceRuntimeValues.valueOwners body.checked.summary.value) root.checked.state
  returned : List Semantics.Raw.Port
  returnRead : RuntimeInterval.Computed
    (RuntimePureBody.rolePorts (SourceRuntimeValues.valueOwners body.checked.summary.value)
      checked.result.bindings) returned
  outputOrder : returned.map (·.token) = root.program.outputs

/-- The final order comes from the original body and its computed role map,
including zero-width identities. The same final root supplies every live port.
Observing/general contexts retain their separate instrument continuation. -/
def prepare (artifact : Artifact) (root : Validity.Root) {owner name signature}
    (body : @SourceRuntimeTrace.Body artifact.sources owner name signature)
    (request : RuntimeContextRequest.Context) (initial : Map)
    (checked : RuntimePureBody.Checked artifact root body root.program request initial) :
    WorkM (Prepared artifact root body request initial checked) := do
  let literal ← readOriginal root checked.result.actions
  let inputRoles := body.checked.summary.parameterValues.flatMap SourceRuntimeValues.valueOwners
  let outputRoles := SourceRuntimeValues.valueOwners body.checked.summary.value
  exactWork (Exact.charge (32*(checked.result.bindings.length+1)+
    16*(Raw.OwnerFlow.fields inputRoles+Raw.OwnerFlow.fields outputRoles+1)*
      (inputRoles.length+outputRoles.length+1)))
  if issued : checked.result.history.issued = inputRoles ++ body.checked.summary.allocated then
    if retired : checked.result.retired = body.checked.summary.consumed then
      if nextOrdinal : checked.result.history.nextOrdinal = body.checked.summary.nextOrdinal then
        let finalOwners ← RuntimeOwnerMap.check (SourceRuntimeValues.valueOwners body.checked.summary.value)
          root.checked.state checked.result.bindings
        let returned ← NaturalAffine.witness (RuntimePureBody.rolePorts
          (SourceRuntimeValues.valueOwners body.checked.summary.value) checked.result.bindings)
        if outputOrder : returned.val.map (·.token) = root.program.outputs then
          return ⟨literal.partition,literal.raw,literal.original,literal.operations,
            body.checked.summary.balanced,issued,retired,nextOrdinal,
            finalOwners,returned.val,by with_reducible exact returned.property,outputOrder⟩
        else throw .request
      else throw .request
    else throw .request
  else throw .request

theorem Prepared.originalRoot {artifact root owner name signature body request initial checked}
    (prepared : @Prepared artifact root owner name signature body request initial checked) :
    root.program = Semantics.Ownership.pureProgram prepared.raw :=
  (Sector.project_bound _ _ prepared.original).1

theorem Prepared.orderedExecution {artifact root owner name signature body request initial checked}
    (prepared : @Prepared artifact root owner name signature body request initial checked)
    (state : Semantics.RawTrace.Prepared) :
    prepared.raw.operations.foldlM Semantics.RawTrace.advance state =
      (checked.result.actions.map RuntimePureComposition.operations).foldlM
        (fun state chunk => chunk.foldlM Semantics.RawTrace.advance state) state := by
  rw [prepared.operations]
  exact executeChunks (checked.result.actions.map RuntimePureComposition.operations) state

theorem Prepared.orderedRootTrace {artifact root owner name signature body request initial checked}
    (prepared : @Prepared artifact root owner name signature body request initial checked) :
    Semantics.RawTrace.run prepared.raw = (do
      let state := Semantics.RawTrace.initial prepared.raw.inputs
      let final ← (checked.result.actions.map RuntimePureComposition.operations).foldlM
        (fun state chunk => chunk.foldlM Semantics.RawTrace.advance state)
        ⟨state,[],state.frame.length⟩
      pure (Semantics.RawTrace.finish prepared.raw final)) := by
  simp only [Semantics.RawTrace.run]
  rw [prepared.orderedExecution]

/-- Existing sector evidence supplies all-vector lifting of the actual full
step list, independently of the target code and source arm checks. -/
theorem sectorLifting {dependencies selector target program retained}
    (read : RuntimeInterval.Computed (Raw.Sector.read dependencies selector target program) retained) :
    QleisliKernel.Exact.ListRel
      (FiniteRestriction.SectorEvaluationBinding dependencies (Semantics.Finite.width selector) target retained.steps)
      (List.range (2^Semantics.Finite.width selector)) retained.sectors := by
  obtain ⟨before,after,ran⟩ := read
  exact (Raw.Sector.read_bound _ _ _ _ _ _ _ ran).2.2.2.2.2.2.2

/-- This equation permits unrelated vectors at every reference coordinate.
It assumes no factorization of a joint source/reference state. -/
theorem sectorReferences {Reference : Type} (dependencies : List Semantics.Finite.Dependency)
    (steps restricted : List Semantics.Finite.Step) (selector label : Nat)
    (bound : label < 2^selector)
    (restrictedRead : FiniteRestriction.restrictSteps selector label steps = some restricted)
    (values : Reference → List Semantics.Exact.Scalar) :
    (fun reference => steps.foldlM (fun state step => applyStep dependencies step state)
      (FiniteRestriction.liftVector selector label (values reference))) =
    (fun reference => (restricted.foldlM (fun state step => applyStep dependencies step state)
      (values reference)).map (FiniteRestriction.liftVector selector label)) := by
  funext reference
  exact FiniteRestriction.foldSteps_lift dependencies steps selector label (values reference) restricted bound restrictedRead

/-- Error-preserving code/action commutation. These are independently supplied
mathematical functions, not a producer success receipt or a native acceptance
condition. Concrete Raw localization and forest-code proofs must establish it. -/
def Commutes {Logical Physical : Type} (input output : Logical → Physical)
    (actual : Physical → Except Finite.Error Physical) (required : Logical → Except Finite.Error Logical) : Prop :=
  ∀ value, actual (input value) = (required value).map output

theorem commutes_compose {Logical Physical : Type} {input middle output : Logical → Physical}
    {first second : Physical → Except Finite.Error Physical}
    {requiredFirst requiredSecond : Logical → Except Finite.Error Logical}
    (left : Commutes input middle first requiredFirst)
    (right : Commutes middle output second requiredSecond) :
    Commutes input output (fun value => (first value).bind second)
      (fun value => (requiredFirst value).bind requiredSecond) := by
  intro value
  change (first (input value)).bind second = ((requiredFirst value).bind requiredSecond).map output
  rw [left value]
  cases ran : requiredFirst value with
  | error error => rfl
  | ok result => simpa only [Except.map,bind,Except.bind] using right result

theorem commutes_references {Reference Logical Physical : Type} {input output : Logical → Physical}
    {actual : Physical → Except Finite.Error Physical} {required : Logical → Except Finite.Error Logical}
    (law : Commutes input output actual required) (values : Reference → Logical) :
    (fun reference => actual (input (values reference))) =
      (fun reference => (required (values reference)).map output) := by
  funext reference
  exact law (values reference)

/-- Different boundary encodings remain explicit at every source interval.
The final encoding may include the original source's owner permutation. -/
inductive Chain (Logical Physical : Type) :
    (Logical → Physical) → List (Physical → Except Finite.Error Physical) →
      List (Logical → Except Finite.Error Logical) → (Logical → Physical) → Prop where
  | nil (code : Logical → Physical) : Chain Logical Physical code [] [] code
  | cons {input middle output first required actuals requirements}
      (action : Commutes input middle first required)
      (rest : Chain Logical Physical middle actuals requirements output) :
      Chain Logical Physical input (first::actuals) (required::requirements) output

def runActions {State : Type} (actions : List (State → Except Finite.Error State)) (initial : State) :
    Except Finite.Error State := actions.foldlM (fun value action => action value) initial

theorem Chain.commutes {Logical Physical input output actuals requirements}
    (chain : Chain Logical Physical input actuals requirements output) :
    Commutes input output (runActions actuals) (runActions requirements) := by
  induction chain with
  | nil code => intro value; rfl
  | @cons input middle output first required actuals requirements action rest ih =>
    intro value
    change (first (input value)).bind (runActions actuals) =
      ((required value).bind (runActions requirements)).map output
    exact commutes_compose action ih value

theorem Chain.references {Reference Logical Physical input output actuals requirements}
    (chain : Chain Logical Physical input actuals requirements output) (values : Reference → Logical) :
    (fun reference => runActions actuals (input (values reference))) =
      (fun reference => (runActions requirements (values reference)).map output) := by
  funext reference
  exact chain.commutes (values reference)

end QleisliKernel.Qirf.RuntimePureComposition
