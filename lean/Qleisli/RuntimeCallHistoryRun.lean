import Qleisli.RuntimeCallHistoryScope
import Qleisli.RuntimeSparseNamedBoundary

/-! Run the original named child on the source-derived entry histories.
Earlier classical values stay available, and all new IDs come from the
actual child native check.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace Qleisli.RuntimeCallHistory
open QleisliKernel QleisliKernel.Qirf
open Semantics.Observation (Event readOps)
open Semantics.Raw (Port)
open RuntimeCallTraceFrames (Partition)
open Qleisli.RuntimeObservingPrefix (Issued FreshWrites)
open Qleisli.RuntimeObservingWrites (WritesWithin)
open Qleisli.RuntimeObservingValueRetention (Supports run_values)
open Qleisli.RuntimeSparseNamedBoundary (visible_entry_agreement)
open Qleisli.Semantics.ObservingAction (History run)

structure CallRunOn {dependencies program block start count childProgram}
    (interval : @RuntimeInterval.Checked dependencies program block start count)
    (prepared : RuntimeInterval.Prepared dependencies childProgram) (localAfter : RuntimeInterval.State)
    (spectators : List Port) (actual : History) (localHistory : Nat → History)
    (parentEvents childEvents : List Event) (parents : List History) (children : List (Nat → History)) : Prop where
  partition : Partition interval.after.quantum.reference localAfter.quantum.reference spectators
  childRead : readOps prepared.block.fuel prepared.block.entry.quantum.reference prepared.block.operations =
    some (localAfter.quantum.reference,childEvents)
  paired : Results dependencies block.fuel prepared.block.fuel interval.after.quantum.reference
    localAfter.quantum.reference spectators parentEvents childEvents actual localHistory parents children
  parentWrites : FreshWrites interval.before interval.after parentEvents
  sameWrites : ∀ allowed, WritesWithin parentEvents allowed ↔ WritesWithin childEvents allowed
  parentValues : ∀ result ∈ parents,
    Semantics.OrdinaryValue.Extends actual.values result.values ∧
      Supports (fun id => id ∈ actual.values.map Prod.fst ∨ Issued interval.after id) result
  childValues : ∀ high result, result ∈ children.map (fun history => history high) →
    Semantics.OrdinaryValue.Extends actual.values result.values ∧
      Supports (fun id => id ∈ actual.values.map Prod.fst ∨ Issued localAfter id) result

abbrev CheckedCallRun {dependencies program block start count inputs ordinary effect}
    (scope : @RuntimeCallScope.Checked dependencies program block start count inputs ordinary effect)
    (spectators : List Port) (actual : History) (localHistory : Nat → History)
    (parentEvents childEvents : List Event) (parents : List History) (children : List (Nat → History)) : Prop :=
  CallRunOn scope.interval scope.prepared scope.localAfter spectators actual localHistory parentEvents childEvents parents children

private theorem call_run_from_segments {dependencies program block start count childProgram}
    (interval : @RuntimeInterval.Checked dependencies program block start count)
    (prepared : RuntimeInterval.Prepared dependencies childProgram) (localAfter : RuntimeInterval.State)
    (spectators : List Port)
    (segments : ∀ depth, block.fuel = depth+1 → CallSegment interval prepared localAfter depth spectators)
    (actual : History) (localHistory : Nat → History)
    (agrees : Agrees interval.before.quantum.reference prepared.block.entry.quantum.reference spectators actual localHistory)
    {parentEvents : List Event} {parents : List History}
    (read : readOps block.fuel interval.before.quantum.reference ((block.operations.drop start).take count) =
      some (interval.after.quantum.reference,parentEvents))
    (executed : run dependencies block.fuel parentEvents actual = some parents) :
    ∃ childEvents children, CallRunOn interval prepared localAfter spectators actual localHistory
      parentEvents childEvents parents children := by
  cases depth : block.fuel with
  | zero =>
    rw [depth] at executed
    cases executed
  | succ fuel =>
    obtain ⟨pEvents,cEvents,pRead,cRead,parentWrites,writes,sameWrites,segment⟩ :=
      segments fuel depth
    rw [depth] at executed
    have sameEvents : pEvents = parentEvents := congrArg Prod.snd (Option.some.inj (pRead.symm.trans read))
    subst pEvents
    obtain ⟨children,results⟩ := segment.transport actual localHistory agrees parents executed
    refine ⟨cEvents,children,⟨segment.partition,cRead,?_,parentWrites,sameWrites,?_,?_⟩⟩
    · simp only [depth,RuntimeInterval.Prepared.block]
      exact results
    · exact run_values dependencies (fuel+1) parentEvents actual _
        (parentWrites.mono (fun _ written => Or.inr written.1)) (fun _ present => Or.inl present) executed
    · intro high result member
      let allowed := fun id => id ∈ actual.values.map Prod.fst ∨ Issued localAfter id
      have support : Supports allowed (localHistory high) := by
        intro id present
        apply Or.inl
        rw [agrees.values high]
        exact present
      have retained := run_values dependencies 65 cEvents (localHistory high) allowed
        (writes.mono (fun _ issued => Or.inr issued)) support (results.childRun high) result member
      rw [← agrees.values high] at retained
      exact retained

/-- Relate the actual caller results to the original prepared child run on
every spectator slice, retaining the inherited ordinary and hidden history. -/
theorem original_call_run
    {dependencies program block start count inputs ordinary effect sources caller before child retired value}
    {event : SourceTypes.SourceRuntimeContext.NamedEvent sources caller}
    (scope : @RuntimeCallScope.Checked dependencies program block start count inputs ordinary effect)
    (boundary : RuntimeNamedBoundary.Checked scope.interval inputs event before child retired value)
    {roles} (checked : RuntimeOwnerMap.Checked roles scope.interval.before) (bindings : checked.bindings = before.bindings)
    (actual : History) (localHistory : Nat → History)
    (agrees : Agrees scope.interval.before.quantum.reference scope.prepared.block.entry.quantum.reference
      ((RuntimeSelectionPartition.complement checked.bindings boundary.input.ordered).map (·.port)) actual localHistory)
    {parentEvents : List Event} {parents : List History}
    (read : readOps block.fuel scope.interval.before.quantum.reference ((block.operations.drop start).take count) =
      some (scope.interval.after.quantum.reference,parentEvents))
    (executed : run dependencies block.fuel parentEvents actual = some parents) :
    let spectators := (RuntimeSelectionPartition.complement checked.bindings boundary.input.ordered).map (·.port)
    ∃ childEvents children, CheckedCallRun scope spectators actual localHistory parentEvents childEvents parents children := by
  intro spectators
  exact call_run_from_segments scope.interval scope.prepared scope.localAfter spectators
    (fun fuel depth => actual_call_segment scope fuel depth spectators
      (RuntimeCallTraceFrames.original_entry scope boundary checked bindings)) actual localHistory agrees read executed

theorem original_pure_call_run
    {dependencies program block start count inputs sources caller before child retired value}
    {event : SourceTypes.SourceRuntimeContext.NamedEvent sources caller}
    (scope : @RuntimeCallInterval.Checked dependencies program block start count inputs)
    (boundary : RuntimeNamedBoundary.Checked scope.interval inputs event before child retired value)
    {roles} (checked : RuntimeOwnerMap.Checked roles scope.interval.before) (bindings : checked.bindings = before.bindings)
    (actual : History) (localHistory : Nat → History)
    (agrees : Agrees scope.interval.before.quantum.reference scope.prepared.block.entry.quantum.reference
      ((RuntimeSelectionPartition.complement checked.bindings boundary.input.ordered).map (·.port)) actual localHistory)
    {parentEvents : List Event} {parents : List History}
    (read : readOps block.fuel scope.interval.before.quantum.reference ((block.operations.drop start).take count) =
      some (scope.interval.after.quantum.reference,parentEvents))
    (executed : run dependencies block.fuel parentEvents actual = some parents) :
    let spectators := (RuntimeSelectionPartition.complement checked.bindings boundary.input.ordered).map (·.port)
    ∃ childEvents children, CallRunOn scope.interval scope.prepared scope.localAfter spectators actual localHistory
      parentEvents childEvents parents children := by
  intro spectators
  exact call_run_from_segments scope.interval scope.prepared scope.localAfter spectators
    (fun fuel depth => actual_pure_call_segment scope fuel depth spectators
      (RuntimeCallTraceFrames.original_pure_entry scope boundary checked bindings)) actual localHistory agrees read executed

/-- A nested caller also carries its own ancestors' history. Its original
write bound and the checked local freshness jointly protect every input ID. -/
theorem CallRunOn.child_writes_avoid_nested_input
    {dependencies program block start count childProgram}
    {interval : @RuntimeInterval.Checked dependencies program block start count}
    {prepared : RuntimeInterval.Prepared dependencies childProgram} {localAfter}
    {spectators actual localHistory parentEvents childEvents parents children}
    (checked : CallRunOn interval prepared localAfter spectators actual localHistory parentEvents childEvents parents children)
    (inherited : Nat → Prop)
    (supported : Supports (fun id => inherited id ∨ Issued interval.before id) actual)
    (avoids : WritesWithin parentEvents (fun id => ¬ inherited id)) :
    WritesWithin childEvents (fun id => id ∉ actual.values.map Prod.fst) := by
  refine (checked.sameWrites (fun id => id ∉ actual.values.map Prod.fst)).mp ?_
  intro event member id wrote present
  exact (supported present).elim (avoids member wrote) (checked.parentWrites member wrote).2

/-- A local replay can carry the actual inherited history. The enclosing
call check proves that its original writes cannot shadow those input IDs. -/
theorem CallRunOn.child_writes_avoid_input
    {dependencies program block start count childProgram}
    {interval : @RuntimeInterval.Checked dependencies program block start count}
    {prepared : RuntimeInterval.Prepared dependencies childProgram} {localAfter}
    {spectators actual localHistory parentEvents childEvents parents children}
    (checked : CallRunOn interval prepared localAfter spectators actual localHistory parentEvents childEvents parents children)
    (supported : Supports (Issued interval.before) actual) :
    WritesWithin childEvents (fun id => id ∉ actual.values.map Prod.fst) :=
  checked.child_writes_avoid_nested_input (fun _ => False)
    (fun _ present => .inr (supported present)) (fun _ _ _ _ impossible => impossible)

/-- The actual child keeps the caller's visible ordinary values on each
physical spectator slice, including expressions evaluated from prior IDs. -/
theorem visible_child_input
    {dependencies program block start count inputs ordinary effect}
    (scope : @RuntimeCallScope.Checked dependencies program block start count inputs ordinary effect)
    (ordinals : List Nat) (actual : History) (localHistory : Nat → History)
    (same : ∀ high, actual.values = (localHistory high).values)
    (ordinaryAgrees : RuntimeOrdinarySSA.Agreement
      (RuntimeOrdinaryBody.valuation ordinals ordinary.measurements actual.values) actual.values ordinary.table) :
    ∀ high, RuntimeOrdinarySSA.Agreement
      (RuntimeOrdinaryBody.valuation ordinals scope.visible.ssa.measurements (localHistory high).values)
      (localHistory high).values scope.visible.ssa.table := by
  intro high
  rw [← same high]
  exact visible_entry_agreement scope ordinals actual ordinaryAgrees

#print axioms original_call_run
#print axioms original_pure_call_run
#print axioms CallRunOn.child_writes_avoid_input
#print axioms CallRunOn.child_writes_avoid_nested_input
#print axioms visible_child_input
end Qleisli.RuntimeCallHistory
