import Qleisli.HierarchicalCircuitTraceEvaluation
import QleisliKernel.Hierarchical.CircuitTraceStream
import Mathlib.Data.List.Perm.Subperm

/-! Exact normalization of the streamed traversal in the original circuit.
Transport and tensor lifting reuse the cached evaluator's trace meaning.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace Qleisli.HierarchicalCircuitTraceStream
open QleisliKernel QleisliKernel.Hierarchical
open CircuitTraceStream Artifact

private theorem mapped_index (before positions : List Nat) (i : Nat) (within : i < positions.length) :
    Layout.indexAt (positions.map (Layout.indexAt before)) i = Layout.indexAt before (Layout.indexAt positions i) := by
  simp [Layout.indexAt,List.getElem?_eq_getElem within]

private theorem route_map_assoc (axes first second : List Nat) (within : ∀ i ∈ second, i < first.length) :
    second.map (Layout.indexAt (first.map (Layout.indexAt axes))) =
      (second.map (Layout.indexAt first)).map (Layout.indexAt axes) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i member
  exact mapped_index axes first i (within i member)

private theorem transport_assoc (axes first : List Nat) (event : CircuitTrace.Event)
    (within : ∀ i ∈ event.positions, i < first.length) :
    CircuitTrace.transport (first.map (Layout.indexAt axes)) event =
      CircuitTrace.transport axes (CircuitTrace.transport first event) := by
  simp only [CircuitTrace.transport, CircuitTrace.Event.mk.injEq, true_and]
  exact route_map_assoc axes first event.positions within

structure Placed (expected : Array CircuitTrace.Event) (start endFrame : Frame) (trace : CircuitTrace.Trace) : Prop where
  width : trace.width = start.axes.length
  routing : HierarchicalCircuitTrace.Routing trace
  route : endFrame.axes = trace.route.map (Layout.indexAt start.axes)
  count : endFrame.next = start.next + trace.events.size
  events : ∀ j event, trace.events[j]? = some event →
    expected[start.next+j]? = some (CircuitTrace.transport start.axes event)

private theorem Placed.routeLength {expected : Array CircuitTrace.Event} {before after : Frame}
    {trace : CircuitTrace.Trace} (placed : Placed expected before after trace) :
    after.axes.length = trace.width := by
  rw [placed.route,List.length_map]
  simpa using placed.routing.1.length_eq

private theorem Placed.compose {expected : Array CircuitTrace.Event} {before middle after : Frame}
    {first second : CircuitTrace.Trace} (a : Placed expected before middle first)
    (b : Placed expected middle after second) :
    ∃ result, CircuitTrace.compose first second = some result ∧ Placed expected before after result := by
  have common : first.width = second.width := a.routeLength.symm.trans b.width.symm
  let joined : CircuitTrace.Trace :=
    ⟨first.width,second.route.map (Layout.indexAt first.route),
      first.events ++ second.events.map (CircuitTrace.transport first.route)⟩
  have done : CircuitTrace.compose first second = some joined := by simp [CircuitTrace.compose,common,joined]
  refine ⟨joined,done,a.width,HierarchicalCircuitTrace.compose_routing first second joined a.routing b.routing done,?_,?_,?_⟩
  · have firstLength : first.route.length = first.width := by simpa using a.routing.1.length_eq
    have nextIndices : ∀ i ∈ second.route, i < first.route.length := by
      intro i selected
      rw [firstLength,common]
      exact List.mem_range.mp (b.routing.1.mem_iff.mp selected)
    rw [b.route,a.route]
    exact route_map_assoc before.axes first.route second.route nextIndices
  · simp only [joined,Array.size_append,Array.size_map,b.count,a.count]
    omega
  · intro j event found
    change (first.events ++ second.events.map (CircuitTrace.transport first.route))[j]? = some event at found
    by_cases front : j < first.events.size
    · rw [Array.getElem?_append_left front] at found
      exact a.events j event found
    · rw [Array.getElem?_append_right (by omega),Array.getElem?_map] at found
      cases oldLookup : second.events[j-first.events.size]? with
      | none => simp [oldLookup] at found
      | some old =>
        have matchEvent : CircuitTrace.transport first.route old = event := by simpa [oldLookup] using found
        have reported := b.events (j-first.events.size) old oldLookup
        have shift : middle.next + (j-first.events.size) = before.next+j := by rw [a.count]; omega
        have selected : old ∈ second.events.toList := List.mem_of_getElem?
          (by simpa using oldLookup : second.events.toList[j-first.events.size]? = some old)
        have valid := b.routing.2 old selected
        have routeSize : first.route.length = first.width := by simpa using a.routing.1.length_eq
        rw [shift,a.route, transport_assoc _ _ _ (by simpa [routeSize,common] using valid),matchEvent] at reported
        exact reported

private theorem take_index (axes : List Nat) {count i : Nat} (within : i < count) :
    Layout.indexAt (axes.take count) i = Layout.indexAt axes i := by
  simp [Layout.indexAt,List.getElem?_take_of_lt within]

private theorem drop_index (axes : List Nat) (split i : Nat) :
    Layout.indexAt (axes.drop split) i = Layout.indexAt axes (split+i) := by
  simp [Layout.indexAt,List.getElem?_drop]

private theorem transport_take (axes : List Nat) (split : Nat) (event : CircuitTrace.Event)
    (within : ∀ i ∈ event.positions, i < split) :
    CircuitTrace.transport (axes.take split) event = CircuitTrace.transport axes event := by
  simp only [CircuitTrace.transport,CircuitTrace.Event.mk.injEq,true_and]
  apply List.map_congr_left
  intro i member
  exact take_index axes (within i member)

private theorem transport_drop (axes : List Nat) (split : Nat) (event : CircuitTrace.Event) :
    CircuitTrace.transport (axes.drop split) event = CircuitTrace.transport axes (CircuitTrace.shift split event) := by
  simp [CircuitTrace.transport,CircuitTrace.shift,List.map_map,Function.comp_def,drop_index]

private theorem routing_tensor (first second : CircuitTrace.Trace)
    (a : HierarchicalCircuitTrace.Routing first) (b : HierarchicalCircuitTrace.Routing second) :
    HierarchicalCircuitTrace.Routing (CircuitTrace.tensor first second) := by
  constructor
  · rw [CircuitTrace.tensor,List.range_add]
    exact a.1.append (b.1.map (first.width + ·))
  · intro event present i coordinate
    simp only [CircuitTrace.tensor,Array.toList_append,Array.toList_map,List.mem_append,List.mem_map] at present
    rcases present with left | ⟨old,right,rfl⟩
    · exact Nat.lt_of_lt_of_le (a.2 event left i coordinate) (Nat.le_add_right _ _)
    · obtain ⟨localAxis,belongs,rfl⟩ := List.mem_map.mp coordinate
      exact Nat.add_lt_add_left (b.2 old right localAxis belongs) first.width

private theorem Placed.tensor {expected : Array CircuitTrace.Event} {before leftOut rightOut : Frame}
    {first second : CircuitTrace.Trace}
    (a : Placed expected ⟨before.axes.take first.width,before.next⟩ leftOut first)
    (b : Placed expected ⟨before.axes.drop first.width,leftOut.next⟩ rightOut second) :
    Placed expected before ⟨leftOut.axes ++ rightOut.axes,rightOut.next⟩ (CircuitTrace.tensor first second) := by
  have split : first.width ≤ before.axes.length := by
    have count := a.width
    simp only [List.length_take] at count
    omega
  have leftIn : ∀ i ∈ first.route, i < first.width :=
    fun i member => List.mem_range.mp (a.routing.1.mem_iff.mp member)
  refine ⟨?_,routing_tensor first second a.routing b.routing,?_,?_,?_⟩
  · have suffix := b.width
    simp only [List.length_drop] at suffix
    change first.width+second.width = before.axes.length
    omega
  · simp only [CircuitTrace.tensor,List.map_append,List.map_map]
    rw [a.route,b.route]
    apply congrArg₂ List.append
    · exact List.map_congr_left (fun i member => take_index before.axes (leftIn i member))
    · exact List.map_congr_left (fun i _ => drop_index before.axes first.width i)
  · simp only [CircuitTrace.tensor,Array.size_append,Array.size_map,b.count,a.count]
    omega
  · intro j event found
    change (first.events ++ second.events.map (CircuitTrace.shift first.width))[j]? = some event at found
    by_cases left : j < first.events.size
    · rw [Array.getElem?_append_left left] at found
      have placed := a.events j event found
      have present : event ∈ first.events.toList := List.mem_of_getElem?
        (by simpa using found : first.events.toList[j]? = some event)
      change expected[before.next+j]? = some (CircuitTrace.transport (before.axes.take first.width) event) at placed
      rw [transport_take _ _ _ (a.routing.2 event present)] at placed
      exact placed
    · rw [Array.getElem?_append_right (by omega),Array.getElem?_map] at found
      cases oldLookup : second.events[j-first.events.size]? with
      | none => simp [oldLookup] at found
      | some old =>
        have matchEvent : CircuitTrace.shift first.width old = event := by simpa [oldLookup] using found
        have placed := b.events (j-first.events.size) old oldLookup
        change expected[leftOut.next+(j-first.events.size)]? =
          some (CircuitTrace.transport (before.axes.drop first.width) old) at placed
        have leftCount : leftOut.next = before.next + first.events.size := a.count
        have offset : leftOut.next+(j-first.events.size) = before.next+j := by
          rw [leftCount]
          omega
        rwa [offset,transport_drop,matchEvent] at placed

private theorem map_fixed (indices : List Nat) (f : Nat → Nat) (fixed : ∀ i ∈ indices, f i = i) :
    indices.map f = indices := by
  calc indices.map f = indices.map id := List.map_congr_left fixed
       _ = indices := by simp

private theorem select_all (axes : List Nat) : (List.range axes.length).map (Layout.indexAt axes) = axes := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp [Layout.indexAt,List.getElem?_eq_getElem right]

private theorem range_index (width : Nat) (i : Nat) (within : i < width) :
    Layout.indexAt (List.range width) i = i := by simp [Layout.indexAt,List.getElem?_range within]

private theorem identity_transport (width : Nat) (event : CircuitTrace.Event)
    (positions : ∀ i ∈ event.positions, i < width) :
    CircuitTrace.transport (List.range width) event = event := by
  rcases event with ⟨atom,indices⟩
  simp only [CircuitTrace.transport,CircuitTrace.Event.mk.injEq,true_and]
  exact map_fixed indices _ (fun i present => range_index width i (positions i present))

private theorem Placed.identity (events : Array CircuitTrace.Event) (frame : Frame) :
    Placed events frame frame (CircuitTrace.identity frame.axes.length) := by
  exact ⟨rfl,HierarchicalCircuitTrace.identity_routing _, (select_all frame.axes).symm,
    by simp [CircuitTrace.identity],by simp [CircuitTrace.identity]⟩

private theorem Placed.atom (events : Array CircuitTrace.Event) (frame : Frame) (atom : Nat)
    (found : events[frame.next]? = some ⟨atom,frame.axes⟩) :
    Placed events frame {frame with next := frame.next+1} (CircuitTrace.atomic atom frame.axes.length) := by
  refine ⟨rfl,?_,(select_all frame.axes).symm,by simp [CircuitTrace.atomic],?_⟩
  · simp [HierarchicalCircuitTrace.Routing,CircuitTrace.atomic]
  · intro j e entry
    cases j with
    | zero =>
      have eq : ⟨atom,List.range frame.axes.length⟩ = e := by simpa [CircuitTrace.atomic] using entry
      subst e
      simpa only [Nat.add_zero,CircuitTrace.transport,select_all] using found
    | succ j => simp [CircuitTrace.atomic] at entry

private theorem Placed.finish {expected trace : CircuitTrace.Trace}
    (placed : Placed expected.events ⟨List.range expected.width,0⟩
      ⟨expected.route,expected.events.size⟩ trace) : trace = expected := by
  have width : trace.width = expected.width := by simpa using placed.width
  have route : trace.route = expected.route := by
    have routed := placed.route
    change expected.route = trace.route.map (Layout.indexAt (List.range expected.width)) at routed
    have identity : trace.route.map (Layout.indexAt (List.range expected.width)) = trace.route :=
      map_fixed trace.route _ (fun i member => range_index expected.width i (by
        rw [← width]
        exact List.mem_range.mp (placed.routing.1.mem_iff.mp member)))
    exact (routed.trans identity).symm
  have count : trace.events.size = expected.events.size := by simpa using placed.count.symm
  have events : trace.events = expected.events := by
    apply Array.ext count
    intro i inside inExpected
    have reported := placed.events i trace.events[i] (Array.getElem?_eq_getElem inside)
    have member : trace.events[i] ∈ trace.events.toList := by
      apply List.mem_of_getElem? (i := i)
      simp [Array.getElem?_eq_getElem inside]
    have within : ∀ j ∈ trace.events[i].positions, j < expected.width := by
      rw [← width]
      exact placed.routing.2 _ member
    change expected.events[0+i]? = some (CircuitTrace.transport (List.range expected.width) trace.events[i]) at reported
    simpa only [Nat.zero_add,Array.getElem?_eq_getElem inExpected,identity_transport _ _ within,
      Option.some.injEq] using reported.symm
  cases trace
  cases expected
  simp_all

private theorem selected (before positions after : List Nat)
    (found : positions.mapM (fun i => before[i]?) = some after) :
    after = positions.map (Layout.indexAt before) ∧ ∀ i ∈ positions, i < before.length := by
  induction positions generalizing after with
  | nil =>
    cases Option.some.inj found
    simp
  | cons first rest ih =>
    rw [List.mapM_cons] at found
    cases entry : before[first]? with
    | none => simp [entry,bind,Option.bind] at found
    | some axis =>
      cases tail : rest.mapM (fun i => before[i]?) with
      | none => simp [entry,tail,bind,Option.bind,pure] at found
      | some axes =>
        have equal : axis::axes = after := by simpa [entry,tail,bind,Option.bind,pure] using found
        subst after
        obtain ⟨ranged,bounded⟩ := ih axes tail
        have within := (List.getElem?_eq_some_iff.mp entry).1
        refine ⟨?_,?_⟩
        · have head : Layout.indexAt before first = axis := by simp [Layout.indexAt,entry]
          simp only [List.map_cons,head,ranged]
        · intro i member
          rcases List.mem_cons.mp member with rfl | restMember
          · exact within
          · exact bounded i restMember

private theorem placed_route (events : Array CircuitTrace.Event) (input : Frame)
    (positions after : List Nat) (count : positions.length = input.axes.length)
    (distinct : positions.Nodup) (gathered : positions.mapM (fun i => input.axes[i]?) = some after) :
    Placed events input {input with axes := after} ⟨input.axes.length,positions,#[]⟩ := by
  obtain ⟨mapped,bounded⟩ := selected input.axes positions after gathered
  have included : positions ⊆ List.range input.axes.length := fun i h => List.mem_range.mpr (bounded i h)
  have perm : positions.Perm (List.range input.axes.length) :=
    (List.subperm_of_subset distinct included).perm_of_length_le (by simp [count])
  refine ⟨rfl,⟨perm,by simp⟩,mapped,by simp,by simp⟩

/-- The same local normalization used by the cached inspector, with ordered
child derivations. Sharing is interpreted at each occurrence. -/
inductive Origin (artifact : Artifact.Artifact) (atoms : Array CircuitTrace.Atom) : Nat → CircuitTrace.Trace → Prop where
  | node (root : Nat) (trace : CircuitTrace.Trace) (operation : CircuitTrace.Operation)
      (children : List Nat) (traces : List CircuitTrace.Trace)
      (read : Reads artifact atoms root trace.width operation children)
      (arity : traces.length = children.length)
      (subtrees : ∀ child localTrace, (child,localTrace) ∈ children.zip traces → Origin artifact atoms child localTrace)
      (normalized : CircuitTrace.eval trace.width operation traces = some trace)
      (routing : HierarchicalCircuitTrace.Routing trace) : Origin artifact atoms root trace

private theorem origin_width {artifact : Artifact.Artifact} {atoms : Array CircuitTrace.Atom}
    {root : Nat} {trace : CircuitTrace.Trace} (origin : Origin artifact atoms root trace) :
    ∃ d, artifact.definitions[root]? = some d ∧ Ports.wireCount d.interface.inputs = trace.width := by
  cases origin with
  | node root trace operation children traces read =>
    obtain ⟨d,looked,_,_,_,width,_⟩ := reads_header read
    exact ⟨d,looked,width⟩

private theorem normalizeSegments (artifact : Artifact.Artifact) (atoms : Array CircuitTrace.Atom)
    (events : Array CircuitTrace.Event) (steps : List Segment) (beginning current output : Frame)
    (links : linked current output steps) (start : CircuitTrace.Trace) (placed : Placed events beginning current start)
    (ready : ∀ segment ∈ steps, ∃ trace, Origin artifact atoms segment.root trace ∧
      Placed events segment.input segment.output trace) :
    ∃ traces result, traces.length = steps.length ∧
      (∀ child localTrace, (child,localTrace) ∈ (steps.map Segment.root).zip traces → Origin artifact atoms child localTrace) ∧
      traces.foldlM CircuitTrace.compose start = some result ∧ Placed events beginning output result := by
  induction steps generalizing current start with
  | nil =>
    change current = output at links
    subst current
    exact ⟨[],start,rfl,by simp,rfl,placed⟩
  | cons segment segments ih =>
    change current = segment.input ∧ linked segment.output output segments at links
    obtain ⟨equal,following⟩ := links
    subst current
    obtain ⟨one,original,routed⟩ := ready segment List.mem_cons_self
    obtain ⟨joined,first,placed'⟩ := placed.compose routed
    obtain ⟨traces,result,count,origins,combined,placed''⟩ := ih segment.output following joined placed'
      (fun next h => ready next (List.mem_cons_of_mem _ h))
    refine ⟨one::traces,result,by simp [count],?_,by simp [List.foldlM,first,combined],placed''⟩
    intro child localTrace appears
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at appears
    rcases appears with equal | later
    · rcases Prod.mk.inj equal with ⟨rfl,rfl⟩
      exact original
    · exact origins child localTrace later

/-- Every streamed occurrence has the same local trace normalization as the
original trace evaluator. The placement remembers all event offsets. -/
theorem walks_normalizes {artifact : Artifact.Artifact} {atoms : Array CircuitTrace.Atom}
    {events : Array CircuitTrace.Event} {root : Nat} {input output : Frame}
    (walked : Walks artifact atoms events root input output) :
    ∃ trace, Origin artifact atoms root trace ∧ Placed events input output trace := by
  induction walked with
  | atom root atom input read event =>
    have placed := Placed.atom events input atom event
    exact ⟨_,.node root _ (.atom atom) [] [] read rfl (by simp) rfl placed.routing,placed⟩
  | route root input positions output read routed =>
    obtain ⟨count,nodup,gathered⟩ := route_fields positions input.axes output routed
    have placed := placed_route events input positions output count nodup gathered
    exact ⟨_,.node root _ (.route positions) [] [] read rfl (by simp) rfl placed.routing,placed⟩
  | sequence root input output children steps read ordered links stepsWalk ih =>
    obtain ⟨traces,trace,arity,originals,evaluated,placed⟩ := normalizeSegments artifact atoms events steps
      input input output links (CircuitTrace.identity input.axes.length) (Placed.identity events input) ih
    have typed : Reads artifact atoms root trace.width .sequence children := by
      simpa only [placed.width] using read
    have eval : CircuitTrace.eval trace.width .sequence traces = some trace := by
      simpa only [CircuitTrace.eval,placed.width] using evaluated
    exact ⟨trace,.node root trace .sequence children traces typed
      (arity.trans (by rw [← ordered,List.length_map])) (by simpa only [ordered] using originals)
      eval placed.routing,placed⟩
  | tensor root left right input first second leftDef read leftFound firstWalk secondWalk ihLeft ihRight =>
    obtain ⟨subLeft,leftOrigin,placedLeft⟩ := ihLeft
    obtain ⟨subRight,rightOrigin,placedRight⟩ := ihRight
    obtain ⟨looked,present,count⟩ := origin_width leftOrigin
    rw [leftFound] at present
    cases Option.some.inj present
    rw [count] at placedLeft placedRight
    have placed := placedLeft.tensor placedRight
    have typed : Reads artifact atoms root (CircuitTrace.tensor subLeft subRight).width .tensor [left,right] := by
      simpa only [placed.width] using read
    refine ⟨_,.node root _ .tensor [left,right] [subLeft,subRight] typed rfl ?_ rfl placed.routing,placed⟩
    intro child localTrace occurs
    change (child,localTrace) ∈ [(left,subLeft),(right,subRight)] at occurs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at occurs
    rcases occurs with first | second
    · rcases Prod.mk.inj first with ⟨rfl,rfl⟩
      exact leftOrigin
    · rcases Prod.mk.inj second with ⟨rfl,rfl⟩
      exact rightOrigin

/-- An exact streamed check implies the same normalized trace from those
original definitions, while respecting the same remaining allowance. -/
theorem inspect_normalizes (artifact : Artifact.Artifact) (atoms : Array CircuitTrace.Atom)
    (root : Nat) (expected : CircuitTrace.Trace) (remaining used : Nat)
    (ok : inspect artifact atoms root expected remaining = .ok used) :
    used ≤ remaining ∧ Origin artifact atoms root expected := by
  obtain ⟨within,walked⟩ := inspect_walks artifact atoms root expected remaining used ok
  obtain ⟨trace,origin,placed⟩ := walks_normalizes walked
  exact ⟨within,placed.finish ▸ origin⟩

open HierarchicalCircuitTrace HierarchicalOperators HierarchicalSemantics HierarchicalFiniteEvaluation
open scoped Matrix

private theorem child_ops (leaves : Leaves Operator) (artifact : Artifact) (operations : Nat → Operator)
    (indices : List Nat) (traces : List CircuitTrace.Trace) (count : traces.length = indices.length)
    (ready : ∀ i trace, (i,trace) ∈ indices.zip traces →
      ∃ fuel op, physical algebra leaves artifact fuel i = some op ∧ At operations trace op ∧ Routing trace) :
    ∃ fuel ops, indices.mapM (physical algebra leaves artifact fuel) = some ops ∧
      List.Forall₂ (At operations) traces ops ∧ ∀ trace ∈ traces, Routing trace := by
  induction indices generalizing traces with
  | nil =>
    cases traces with
    | nil => exact ⟨0,[],rfl,.nil,by simp⟩
    | cons t rest => simp at count
  | cons index rest ih =>
    cases traces with
    | nil => simp at count
    | cons trace tail =>
      obtain ⟨firstFuel,op,first,firstAt,firstRouting⟩ := ready index trace (by simp)
      obtain ⟨tailFuel,ops,following,followingAt,followingRouting⟩ := ih tail (by simpa using count)
        (fun i t member => ready i t (by simp [member]))
      let fuel := firstFuel+tailFuel
      have more := evaluate_more algebra (definition leaves artifact) firstFuel index op first fuel (by dsimp [fuel]; omega)
      change physical algebra leaves artifact fuel index = some op at more
      have moreTail := HierarchicalEvaluation.mapM_congr_success rest
        (physical algebra leaves artifact tailFuel) (physical algebra leaves artifact fuel) ops following
        (fun child _ value evaluated =>
          evaluate_more algebra (definition leaves artifact) tailFuel child value evaluated fuel (by dsimp [fuel]; omega))
      refine ⟨fuel,op::ops,by simp only [List.mapM_cons,more,moreTail,bind,Option.bind,pure],
        .cons firstAt followingAt,?_⟩
      intro t appears
      rcases List.mem_cons.mp appears with rfl | appears
      · exact firstRouting
      · exact followingRouting t appears

/-- The local normalization denotes the original operator, assuming only the
independently checked equations for the actual opaque atoms. -/
theorem origin_evaluates (leaves : Leaves Operator) (artifact : Artifact) (atoms : Array CircuitTrace.Atom)
    (operations : Nat → Operator) (atomEquations : AtomEquations leaves artifact atoms operations)
    (index : Nat) (trace : CircuitTrace.Trace) (original : Origin artifact atoms index trace) :
    ∃ fuel op, physical algebra leaves artifact fuel index = some op ∧ At operations trace op := by
  induction original with
  | node index trace operation children traces read count subtrees computed routes ih =>
    obtain ⟨d,found,projected,_,_,inputWidth,outputWidth⟩ := reads_header read
    rw [Ports.wireCount_eq_wires] at inputWidth outputWidth
    change width d.interface.inputs = trace.width at inputWidth
    change width d.interface.outputs = trace.width at outputWidth
    rcases HierarchicalCircuitTrace.project_cases atoms index d ⟨operation,children⟩ projected with
      ⟨atom,member,atomIndex,header,nodeEq⟩ | ⟨wiring,wireFound,nodeEq⟩
    · have opEq := congrArg CircuitTrace.Node.operation nodeEq
      have childEq := congrArg CircuitTrace.Node.children nodeEq
      dsimp only at opEq childEq
      subst operation
      subst children
      have empty : traces = [] := by simpa using count
      subst traces
      have same : trace = CircuitTrace.atomic index trace.width := (Option.some.inj computed).symm
      obtain ⟨fuel,actual,inputs,outputs⟩ := atomEquations atom member
      rw [atomIndex] at actual inputs outputs
      rw [header,inputWidth] at inputs
      rw [header,outputWidth] at outputs
      refine ⟨fuel,operations index,actual,inputs,outputs,?_⟩
      rcases trace with ⟨width,route,events⟩
      simp only [CircuitTrace.atomic,CircuitTrace.Trace.mk.injEq,true_and] at same
      rcases same with ⟨rfl,rfl⟩
      exact (meaning_atomic operations width index).symm
    · have opEq := congrArg CircuitTrace.Node.operation nodeEq
      have childEq := congrArg CircuitTrace.Node.children nodeEq
      dsimp only at opEq childEq
      subst operation
      subst children
      obtain ⟨fuel,ops,actual,ready,routed⟩ := child_ops leaves artifact operations wiring.children traces count
        (fun child t member => by
          obtain ⟨fuel,op,read,check⟩ := ih child t member
          have shape : Routing t := by
            cases subtrees child t member with
            | node _ _ _ _ _ _ _ _ _ rt => exact rt
          exact ⟨fuel,op,read,check,shape⟩)
      have result := eval_routed_at operations d.interface trace.width wiring.operation traces ops trace
        ready routed inputWidth outputWidth computed rfl
      refine ⟨fuel+1,apply d.interface (HierarchicalWiring.tag wiring.operation) ops,?_,result⟩
      rw [physical_step algebra leaves artifact fuel index d
        (HierarchicalWiring.tag wiring.operation) wiring.children found
        (HierarchicalWiring.project_code d wiring wireFound),actual]
      rfl

/-- A full streamed traversal evaluates to the supplied trace under the
independently established equations of its selected opaque operations. -/
theorem walks_evaluates (leaves : Leaves Operator) (artifact : Artifact) (atoms : Array CircuitTrace.Atom)
    (operations : Nat → Operator) (atomEquations : AtomEquations leaves artifact atoms operations)
    (root : Nat) (expected : CircuitTrace.Trace)
    (walked : Walks artifact atoms expected.events root ⟨List.range expected.width,0⟩
      ⟨expected.route,expected.events.size⟩) :
    ∃ fuel op, physical algebra leaves artifact fuel root = some op ∧ At operations expected op := by
  obtain ⟨trace,origin,placed⟩ := walks_normalizes walked
  exact origin_evaluates leaves artifact atoms operations atomEquations root expected (placed.finish ▸ origin)

theorem inspect_evaluates (leaves : Leaves Operator) (artifact : Artifact) (atoms : Array CircuitTrace.Atom)
    (operations : Nat → Operator) (atomEquations : AtomEquations leaves artifact atoms operations)
    (root : Nat) (expected : CircuitTrace.Trace) (remaining used : Nat)
    (checked : inspect artifact atoms root expected remaining = .ok used) :
    ∃ fuel op, physical algebra leaves artifact fuel root = some op ∧ At operations expected op :=
  walks_evaluates leaves artifact atoms operations atomEquations root expected
    (inspect_walks artifact atoms root expected remaining used checked).2

/-- Local normalization tracks an explicit coordinate frame even when the
ordered event list is built by the original circuit, rather than supplied. -/
structure Framed (trace : CircuitTrace.Trace) (input output : List Nat) : Prop where
  width : trace.width = input.length
  routing : HierarchicalCircuitTrace.Routing trace
  route : output = trace.route.map (Layout.indexAt input)

def framedEvents (trace : CircuitTrace.Trace) (input : List Nat) : List CircuitTrace.Event :=
  trace.events.toList.map (CircuitTrace.transport input)

theorem Framed.widthOut {trace : CircuitTrace.Trace} {input output : List Nat}
    (frame : Framed trace input output) : output.length = trace.width := by
  rw [frame.route,List.length_map]
  simpa using frame.routing.1.length_eq

theorem Framed.perm {trace : CircuitTrace.Trace} {input output : List Nat}
    (framed : Framed trace input output) : output.Perm input := by
  rw [framed.route]
  have routed := framed.routing.1.map (Layout.indexAt input)
  rw [framed.width,select_all] at routed
  exact routed

theorem Framed.compose {first second : CircuitTrace.Trace} {input middle output : List Nat}
    (a : Framed first input middle) (b : Framed second middle output) :
    ∃ joined, CircuitTrace.compose first second = some joined ∧ Framed joined input output ∧
      framedEvents joined input = framedEvents first input ++ framedEvents second middle := by
  have common : first.width = second.width := a.widthOut.symm.trans b.width.symm
  let joined : CircuitTrace.Trace :=
    ⟨first.width,second.route.map (Layout.indexAt first.route),
      first.events ++ second.events.map (CircuitTrace.transport first.route)⟩
  have combined : CircuitTrace.compose first second = some joined := by
    simp [CircuitTrace.compose,common,joined]
  have routeSize : first.route.length = first.width := by simpa using a.routing.1.length_eq
  refine ⟨joined,combined,⟨a.width,HierarchicalCircuitTrace.compose_routing first second joined
    a.routing b.routing combined,?_⟩,?_⟩
  · have nextIndices : ∀ i ∈ second.route, i < first.route.length := by
      intro i selected
      rw [routeSize,common]
      exact List.mem_range.mp (b.routing.1.mem_iff.mp selected)
    rw [b.route,a.route]
    exact route_map_assoc input first.route second.route nextIndices
  · simp only [framedEvents,joined,Array.toList_append,Array.toList_map,List.map_append,List.map_map]
    apply congrArg (framedEvents first input ++ ·)
    apply List.map_congr_left
    intro event present
    exact (transport_assoc input first.route event (by
      simpa only [routeSize,common] using b.routing.2 event present)).symm.trans (by rw [a.route])

theorem Framed.tensor {first second : CircuitTrace.Trace} {input outLeft outRight : List Nat}
    (a : Framed first (input.take first.width) outLeft)
    (b : Framed second (input.drop first.width) outRight) :
    Framed (CircuitTrace.tensor first second) input (outLeft ++ outRight) ∧
      framedEvents (CircuitTrace.tensor first second) input =
        framedEvents first (input.take first.width) ++ framedEvents second (input.drop first.width) := by
  have split : first.width ≤ input.length := by
    have w := a.width
    simp only [List.length_take] at w
    omega
  refine ⟨⟨?_,routing_tensor first second a.routing b.routing,?_⟩,?_⟩
  · have suffix := b.width
    simp only [List.length_drop] at suffix
    change first.width+second.width = input.length
    omega
  · simp only [CircuitTrace.tensor,List.map_append,List.map_map]
    rw [a.route,b.route]
    apply congrArg₂ List.append
    · apply List.map_congr_left
      intro i member
      exact take_index input (List.mem_range.mp (a.routing.1.mem_iff.mp member))
    · exact List.map_congr_left (fun i _ => drop_index input first.width i)
  · simp only [framedEvents,CircuitTrace.tensor,Array.toList_append,Array.toList_map,List.map_append,List.map_map]
    apply congrArg₂ List.append
    · apply List.map_congr_left
      intro event member
      exact (transport_take input first.width event (a.routing.2 event member)).symm
    · exact List.map_congr_left (fun event _ => (transport_drop input first.width event).symm)

theorem Framed.identity (input : List Nat) : Framed (CircuitTrace.identity input.length) input input :=
  ⟨rfl,HierarchicalCircuitTrace.identity_routing _, (select_all input).symm⟩

theorem Framed.atomic (input : List Nat) (index : Nat) :
    Framed (CircuitTrace.atomic index input.length) input input ∧
      framedEvents (CircuitTrace.atomic index input.length) input = [⟨index,input⟩] := by
  refine ⟨⟨rfl,?_,(select_all input).symm⟩,?_⟩
  · simp [HierarchicalCircuitTrace.Routing,CircuitTrace.atomic]
  · simp [framedEvents,CircuitTrace.atomic,CircuitTrace.transport,select_all]

theorem Framed.gather (input positions output : List Nat) (count : positions.length = input.length)
    (distinct : positions.Nodup) (gathered : positions.mapM (fun i => input[i]?) = some output) :
    Framed ⟨input.length,positions,#[]⟩ input output := by
  have placed := placed_route #[] ⟨input,0⟩ positions output count distinct gathered
  exact ⟨placed.width,placed.routing,placed.route⟩

theorem Framed.initial {trace : CircuitTrace.Trace} {n : Nat} {output : List Nat}
    (framed : Framed trace (List.range n) output) :
    trace.width = n ∧ trace.route = output ∧ framedEvents trace (List.range n) = trace.events.toList := by
  have width : trace.width = n := by simpa using framed.width
  refine ⟨width,?_,?_⟩
  · have fixed : trace.route.map (Layout.indexAt (List.range n)) = trace.route :=
      map_fixed trace.route _ (fun i h => range_index n i (by
        rw [← width]
        exact List.mem_range.mp (framed.routing.1.mem_iff.mp h)))
    exact (framed.route.trans fixed).symm
  · unfold framedEvents
    conv => rhs; rw [← List.map_id trace.events.toList]
    apply List.map_congr_left
    intro event found
    exact identity_transport n event (by rw [← width]; exact framed.routing.2 event found)

end Qleisli.HierarchicalCircuitTraceStream
