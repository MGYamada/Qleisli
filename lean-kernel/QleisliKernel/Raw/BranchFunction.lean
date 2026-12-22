import QleisliKernel.Raw.Instrument
import QleisliKernel.ExactSparse
import QleisliKernel.Raw.Sector
import QleisliKernel.ObservationBinding
import QleisliKernel.Semantics.ObservingFunction

/-! Fresh full-body function graphs with closed classical branches. All arms
are checked before closed selection; phase and every binding byte matter.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Raw.BranchFunction
open Semantics.Exact Semantics.Finite Semantics.Observation Semantics.ObservingFunction Finite

def same (a b : Input) : Bool :=
  a.signature == b.signature && ObservationBinding.program a.implementation b.implementation &&
    ObservationBinding.program a.specification b.specification && a.identity == b.identity

theorem same_sound (a b : Input) (ok : same a b = true) : a = b := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ⟨⟨⟨signature,implementation⟩,specification⟩,identity⟩
  have hi := ObservationBinding.program_sound _ _ implementation
  have hs := ObservationBinding.program_sound _ _ specification
  cases a; cases b; simp_all

/-- Original vectors and both arm totals have the existing finite capacities. -/
def preflightOps (fuel : Nat) (operations : List Op) (structural : Bool := false) : Option (Nat × Nat) :=
  Nat.rec (fun _ => none) (fun _ recurse ops => do
    let counts ← ops.foldlM (fun (count,steps) op => do
      let added ← match op with
      | .pure (.structuralCompute _ _ _ forward inverse uses) =>
        if structural && forward.length + inverse.length + uses.length ≤ 1024 &&
            (forward ++ inverse).all Raw.Function.stepBounded &&
            uses.all (fun use => match use with
              | .protectedGate .. => true
              | .targetGate controls .. | .phase controls _ => controls.length ≤ 12) then
          some (0,forward.length + inverse.length + uses.length)
        else none
      | .pure operation => do
        if !Raw.Function.operationBounded operation then none else
          some (0,(Raw.Function.suppliedSteps operation).length + match operation with
            | .quantumIf _ _ _ _ zero one => zero.length + one.length | _ => 0)
      | .measure _ _ | .reset _ _ _ | .discard _ => none
      | .branch _ left right quantum classical => do
        if !(quantum.length ≤ 1024 && classical.length ≤ 1024 &&
            quantum.all (fun phi => phi.wires.length ≤ Exact.maxDenseBits)) then none else do
          let a ← recurse left
          let b ← recurse right
          some (a.1+b.1,a.2+b.2)
      | _ => some (0,0)
      let next := (count+1+added.1,steps+added.2)
      if next.1 ≤ 1024 && next.2 ≤ 1024 then some next else none) (0,0)
    return counts) fuel operations

def preflight (signature : Basis) (program : Program) (structural : Bool := false) : Bool :=
  denseBasisValid signature && program.effect == .unitary && program.inputs.length == 1 &&
    program.outputs.length == 1 && program.classicalInputs.isEmpty && program.classicalOutputs.isEmpty &&
    ((program.inputs[0]?).map (fun port => port.bits == width signature && port.wires.length == width signature)).getD false &&
    (preflightOps 33 program.operations structural).isSome

def selected (fuel : Nat) : List Event → Instrument.Values → WorkM (Instrument.Values × List Semantics.Raw.Event) :=
  Nat.rec (fun _ _ => throw .limit) (fun _ recurse events initial =>
    events.foldlM (fun (values,steps) event => do
      exactWork (Exact.charge 1)
      match event with
      | .pure event => pure (values,steps ++ [event])
      | .erase _ _ _ => throw .request
      | .classical expr output => do
        let value ← Instrument.expression values expr
        pure (values ++ [(output,value)],steps)
      | .branch condition left right phis => do
        let choice ← Instrument.lookup values condition
        let (values,added) ← recurse (if choice then left else right) values
        let merged ← Instrument.mergeClassical choice phis ⟨values,[],⟨0,0,[]⟩⟩
        pure (merged.values,steps ++ added)) (initial,[])) fuel

/-- Frame permutations rename subsequent axes; charge a physical route only
for the final composite permutation, matching original function extraction. -/
def expansion (dependencies : List Nat) (bits : Nat) (events : List Semantics.Raw.Event) : WorkM Nat := do
  let (raw,expanded,route) ← events.foldlM (fun (raw,expanded,route) event => do
    match event with
    | .reorder _ axes => pure (raw,expanded,axes.map (fun axis => route[axis]?.getD 0))
    | _ => do
      let steps ← lift (readOption (Semantics.Function.extracted event))
      let raw := raw + steps.length
      guard (raw ≤ 1024) .limit
      let expanded ← steps.foldlM (Raw.Function.countStep dependencies) expanded
      pure (raw,expanded,route)) (0,0,List.range bits)
  let permutation := if route == List.range bits then 0 else 1
  guard (raw+permutation ≤ 1024 && expanded+permutation ≤ 1000000) .limit
  return max (expanded+permutation) 1

def depth (before : List Receipt) (input : Input) : Nat :=
  1 + ((references 65 input.implementation.operations ++ references 65 input.specification.operations).map
    (fun index => (before[index]?.map (·.depth)).getD 0)).foldl max 0

def reconstructChecked (dependencies : List Dependency) (checked : Observation.Checked) : WorkM Matrix := do
  guard (checked.prepared.inputBits ≤ Exact.maxDenseBits &&
    checked.state.quantum.frame.length ≤ Exact.maxDenseBits) .limit
  let initial ← lift (arithmetic (Exact.Matrix.identity (2^checked.prepared.inputBits)))
  let histories ← Instrument.runEvents dependencies 65 checked.prepared.events ⟨[],[],initial⟩
  let history ← lift (readOption histories[0]?)
  guard (histories.length == 1 && history.hidden.isEmpty &&
    history.operator.rows == 2^checked.state.quantum.frame.length &&
    history.operator.cols == 2^checked.prepared.inputBits)
  return history.operator

def reconstruct (dependencies : List Dependency) (program : Program) : WorkM Matrix := do
  let checked ← Observation.verify dependencies program
  reconstructChecked dependencies checked

/-- The retained original body must be a single square circuit. Its entries
are read under the same budget before using the identity-composition law. -/
def reconstructSingleChecked (dependencies : List Dependency) (checked : Observation.Checked) : WorkM Matrix := do
  let [.pure (.circuit bits steps),.pure (.reorder output axes)] := checked.prepared.events | throw .limit
  guard (bits == 8 && output == bits && axes == List.range bits &&
    checked.prepared.inputBits == bits && checked.state.quantum.frame.length == bits) .limit
  exactWork (Exact.charge 2)
  let matrix ← circuitMatrix dependencies (Raw.circuit bits steps)
  let matrix ← matrixRead matrix
  guard (matrix.rows == 2^bits && matrix.cols == 2^bits)
  return matrix

def reconstructSingle (dependencies : List Dependency) (program : Program) : WorkM Matrix := do
  let checked ← Observation.verify dependencies program
  reconstructSingleChecked dependencies checked

private def checkEntryBody (before : List Receipt) (input : Input) : WorkM Receipt := do
  Raw.Function.guardClassified
      (preflight input.signature input.implementation && preflight input.signature input.specification) fun _ =>
    let compatible (program : Program) :=
      Raw.Function.unaryInterface input.signature program.effect program.inputs program.outputs &&
        program.classicalInputs.isEmpty && program.classicalOutputs.isEmpty
    if compatible input.implementation && compatible input.specification then .limit
    else .invalid
  let height := depth before input
  guard (height ≤ 32) .limit
  let dependencies := before.map Receipt.dependency
  let impl ← lift (readOption (Semantics.Observation.read input.implementation))
  let spec ← lift (readOption (Semantics.Observation.read input.specification))
  let (_,implementation) ← selected 65 impl.events []
  let (_,specification) ← selected 65 spec.events []
  let expanded ← expansion (before.map (·.expandedSteps)) impl.inputBits implementation
  let _ ← expansion (before.map (·.expandedSteps)) spec.inputBits specification
  let actual ← reconstruct dependencies input.implementation
  let specified ← reconstruct dependencies input.specification
  guard (actual == specified) .equation
  wholeSpace actual
  return ⟨input,actual,height,expanded⟩

def checkEntry (before : List Receipt) (input : Input) (binding : Binding) : WorkM Receipt := do
  guard (same input binding) .request
  Raw.Function.checkIdentity input.identity
  exactWork (Exact.charge (Raw.Function.identityBytes input.identity))
  checkEntryBody before input

/-- QIRF reserves all referenced source bytes before walking its graph.
The declaration names still belong to this entry. Both original identities
are compared before checking the same implementation and specification. -/
def checkGraphEntry (before : List Receipt) (input : Input) (binding : Binding) : WorkM Receipt := do
  guard (same input binding) .request
  Raw.Function.checkIdentity input.identity
  exactWork (Exact.charge (input.identity.implementation.utf8ByteSize +
    input.identity.specification.utf8ByteSize))
  checkEntryBody before input

def checkAll (inputs : List Input) (bindings : List Binding) : WorkM (List Receipt) := do
  guard (inputs.length == bindings.length && inputs.length ≤ 65536) .limit
  (inputs.zip bindings).foldlM (fun before (input,binding) => do
    let receipt ← checkEntry before input binding
    pure (before ++ [receipt])) []

def Reconstruction (dependencies : List Dependency) (program : Program) (actual : Matrix) : Prop :=
  ∃ checked initial history a b c d,
    (Observation.verify dependencies program).run a = (.ok checked,b) ∧
    Exact.Matrix.identity (2^checked.prepared.inputBits) = .ok initial ∧
    (Instrument.runEvents dependencies 65 checked.prepared.events ⟨[],[],initial⟩).run c = (.ok [history],d) ∧
    history.operator = actual ∧ history.hidden = []

theorem reconstruct_execution (dependencies : List Dependency) (program : Program) (actual : Matrix)
    (work left : Nat) (ok : (reconstruct dependencies program).run work = (.ok actual,left)) :
    Reconstruction dependencies program actual := by
  obtain ⟨checked,w₁,hc,h⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,w₂,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨initial,w₃,hi,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨histories,w₄,he,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨history,w₅,hh,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,w₆,hg,h⟩ := bind_success _ _ _ _ _ h
  have same := (pure_success _ _ _ _ h).1
  subst actual
  have guards := (guard_success _ _ _ _ hg).1
  simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at guards
  have lookup := (lift_success _ _ _ _ hh).1
  have list : histories = [history] := by
    cases histories with
    | nil => cases lookup
    | cons x xs =>
      have hx : x = history := by simpa [readOption] using lookup
      have empty : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using guards.1.1.1)
      simp [hx,empty]
  rw [list] at he
  exact ⟨checked,initial,history,work,w₁,w₃,w₄,hc,
    arithmetic_success _ _ (lift_success _ _ _ _ hi).1,he,rfl,guards.1.1.2⟩

private theorem chargeAt (cost work : Nat) (sufficient : cost ≤ work) :
    (exactWork (Exact.charge cost)).run work = (.ok (),work-cost) := by
  change (arithmetic ((Exact.charge cost).run work).1, ((Exact.charge cost).run work).2) = _
  rw [Exact.charge_success cost work sufficient]
  rfl

/-- Every graph receipt is a receipt of the original standalone checker.
The extra allowance in this witness is consumed before either body runs. -/
theorem checkGraphEntry_original (before : List Receipt) (input : Input) (binding : Binding)
    (receipt : Receipt) (work left : Nat)
    (ok : (checkGraphEntry before input binding).run work = (.ok receipt,left)) :
    ∃ original, (checkEntry before input binding).run original = (.ok receipt,left) := by
  obtain ⟨_,_,matched,h⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,_,checked,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,after,_,body⟩ := bind_success _ _ _ _ _ h
  have equal := (guard_success _ _ _ _ matched).1
  have valid : Raw.Function.identityValid input.identity = true := (guard_success _ _ _ _ checked).1
  let total := Raw.Function.identityBytes input.identity
  have paid : (exactWork (Exact.charge total)).run (after+total) = (.ok (),after) := by
    simpa only [Nat.add_sub_cancel] using chargeAt total (after+total) (by omega)
  refine ⟨after+total,?_⟩
  simp only [checkEntry,Raw.Function.checkIdentity,Raw.Function.guardClassified,Finite.guard,equal,valid,
    ite_true,pure_bind]
  rw [bind_run,paid]
  exact body

private theorem chargeAt_one (work : Nat) :
    (exactWork (Exact.charge 1)).run (work+1) = (.ok (),work) := by
  simpa only [Nat.add_sub_cancel] using chargeAt 1 (work+1) (by omega)

private theorem exactAt {α : Type} (action : Exact.WorkM α) (work left : Nat) (value : α)
    (ok : action.run work = (.ok value,left)) :
    (exactWork action).run work = (.ok value,left) := by
  change (arithmetic (action.run work).1,(action.run work).2) = _
  rw [ok]
  rfl

private theorem unique_of_nodup {xs : List Nat} (nodup : xs.Nodup) : xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nodup
    have filter : rest.filter (fun other => !other == first) = rest := by
      apply List.filter_eq_self.mpr
      intro other member
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro equal
      subst other
      exact fresh member
    rw [List.eraseDups_cons,filter,ih tail]

private theorem reorderIdentity (dependencies : List Dependency) (bits : Nat) (identity : Matrix) (work : Nat)
    (bounded : bits ≤ Exact.maxDenseBits)
    (read : Exact.Matrix.identity (2^bits) = .ok identity) :
    (Raw.ProtectedEvaluation.eventMatrix dependencies (.reorder bits (List.range bits))).run
      (work+2^bits*2^bits) = (.ok identity,work) := by
  let dim := 2^bits
  have table : (List.range (2^bits)).map (fun label => gather label (List.range bits)) = List.range (2^bits) := by
    calc
      _ = (List.range (2^bits)).map id := List.map_congr_left fun label member =>
        Sector.gather_identity label bits (List.mem_range.mp member)
      _ = _ := List.map_id _
  have bound : decide (bits ≤ Exact.maxDenseBits) = true := decide_eq_true bounded
  have valid : Raw.tableValid bits bits (List.range (2^bits)) true = true := by
    have labels : (List.range (2^bits)).all (· < 2^bits) = true := by
      exact List.all_eq_true.mpr fun _ member => decide_eq_true (List.mem_range.mp member)
    simp only [Raw.tableValid,List.length_range,beq_self_eq_true,labels,
      Raw.unique,unique_of_nodup List.nodup_range,Bool.true_and,Bool.not_true,Bool.false_or]
  unfold Raw.ProtectedEvaluation.eventMatrix Raw.eventMatrix
  simp only [bound,Finite.guard,↓reduceIte,pure_bind,table,Raw.mapping,Bool.and_self,valid]
  have entries :
      (List.range (2^bits * 2^bits)).map (fun i =>
        if (List.range (2^bits))[i % (2^bits)]? == some (i/(2^bits)) then Scalar.one else Scalar.zero) =
      (List.range (2^bits * 2^bits)).map (fun i =>
        if i / (2^bits) = i % (2^bits) then Scalar.one else Scalar.zero) := by
    apply List.map_congr_left
    intro index _
    rw [List.getElem?_range (Nat.mod_lt _ (Nat.two_pow_pos bits))]
    have orientation : index % (2^bits) = index / (2^bits) ↔ index / (2^bits) = index % (2^bits) := eq_comm
    simp only [beq_iff_eq,Option.some.injEq,orientation]
  rw [entries,bind_run,chargeAt (dim*dim) (work+dim*dim) (by omega)]
  simp only [Nat.add_sub_cancel]
  unfold Exact.Matrix.identity at read
  have size : Exact.matrixValid (2^bits) (2^bits) = true := by
    have powers := Nat.pow_le_pow_right (n := 2) (by decide) bounded
    have positive : 1 ≤ dim := Nat.two_pow_pos bits
    unfold Exact.matrixValid Exact.maxDimension
    have lower : decide (1 ≤ 2^bits) = true := decide_eq_true positive
    have upper : decide (2^bits ≤ 2^Exact.maxDenseBits) = true := decide_eq_true powers
    rw [lower,upper]
    rfl
  simp only [size,Bool.not_true,Bool.false_eq_true,↓reduceIte] at read
  rw [read]
  rfl

private theorem runTwoCircuitEvents (dependencies : List Dependency) (bits : Nat) (steps : List Step)
    (initial : Matrix) :
    Instrument.runEvents dependencies 65 [.pure (.circuit bits steps),.pure (.reorder bits (List.range bits))]
        ⟨[],[],initial⟩ = (do
      exactWork (Exact.charge 1)
      let operator ← Raw.ProtectedEvaluation.eventMatrix dependencies (.circuit bits steps)
      let intermediate ← exactWork (Exact.Matrix.composeWork operator initial)
      exactWork (Exact.charge 1)
      let permutation ← Raw.ProtectedEvaluation.eventMatrix dependencies (.reorder bits (List.range bits))
      let actual ← exactWork (Exact.Matrix.composeWork permutation intermediate)
      return [⟨[],[],actual⟩]) := by
  let recurse := Instrument.runEvents dependencies 64
  change ([.pure (.circuit bits steps),.pure (.reorder bits (List.range bits))].foldlM
    (fun histories event => do
      let next ← histories.mapM (Instrument.stepEvent dependencies recurse event)
      pure next.flatten) [⟨[],[],initial⟩]) = _
  simp only [List.foldlM_cons,List.foldlM_nil,List.mapM_cons,List.mapM_nil,Instrument.stepEvent_pure,
    bind_assoc,pure_bind,List.flatten_cons,List.flatten_nil,List.append_nil]


private theorem identityShape (dim : Nat) (identity : Matrix)
    (ok : Exact.Matrix.identity dim = .ok identity) :
    identity.rows = dim ∧ identity.cols = dim := by
  unfold Exact.Matrix.identity at ok
  split at ok
  · cases ok
  · rw [(Exact.matrix_make_value _ _ _ _ ok).1]
    exact ⟨rfl,rfl⟩

private theorem readIdentity (dim : Nat) (valid : Exact.matrixValid dim dim = true) :
    ∃ matrix, Exact.Matrix.identity dim = .ok matrix := by
  refine ⟨⟨dim,dim,(List.range (dim*dim)).map fun i =>
    if i / dim = i % dim then Scalar.one else Scalar.zero⟩,?_⟩
  simp [Exact.Matrix.identity,Exact.Matrix.make,valid]

private theorem singleCircuit_event (dependencies : List Dependency) (bits : Nat) (steps : List Step)
    (actual initial : Matrix) (work left : Nat) (bounded : bits ≤ Exact.maxDenseBits)
    (circuit : (circuitMatrix dependencies (Raw.circuit bits steps)).run work = (.ok actual,left))
    (admitted : Exact.Matrix.Admitted actual) (rows : actual.rows = 2^bits) (cols : actual.cols = 2^bits)
    (id : Exact.Matrix.identity (2^bits) = .ok initial) :
    ∃ budget tail, (Instrument.runEvents dependencies 65 [.pure (.circuit bits steps),.pure (.reorder bits (List.range bits))]
      ⟨[],[],initial⟩).run budget = (.ok [⟨[],[],actual⟩],tail) := by
  let dim := 2^bits
  let cost := 2*dim*dim*dim
  let route := dim*dim
  let total := cost + cost + route + 1
  have dimensions := identityShape dim initial id
  have matrix : (Raw.ProtectedEvaluation.eventMatrix dependencies (.circuit bits steps)).run (work+total) =
      (.ok actual,left+total) := by
    simpa only [Raw.ProtectedEvaluation.eventMatrix,Raw.eventMatrix,
      show (Finite.guard (bits ≤ Exact.maxDenseBits) .limit : WorkM Unit) = pure () by
        simp only [Finite.guard,decide_eq_true bounded,↓reduceIte],
      pure_bind] using circuitMatrix_extend _ _ _ _ _ total circuit
  have first : (Exact.Matrix.composeWork actual initial).run cost = (.ok actual,0) := by
    have ran := Exact.Matrix.compose_identity_right actual initial admitted (by simpa only [cols] using id)
    simpa only [dimensions.2,rows,cols] using ran
  have last : (Exact.Matrix.composeWork initial actual).run cost = (.ok actual,0) := by
    have ran := Exact.Matrix.compose_identity_left initial actual admitted (by simpa only [rows] using id)
    simpa only [dimensions.1,dimensions.2,cols] using ran
  refine ⟨work+total+1,left,?_⟩
  rw [runTwoCircuitEvents,bind_run,chargeAt_one]
  dsimp only
  rw [bind_run,matrix]
  dsimp only
  have afterStart := Exact.Matrix.composeWork_extend _ _ _ _ _ (left+cost+route+1) first
  have afterStart' : (exactWork (Exact.Matrix.composeWork actual initial)).run (left+total) =
      (.ok actual,left+cost+route+1) := by
    have start : cost + (left+cost+route+1) = left+total := by dsimp only [total]; omega
    simpa only [start,Nat.zero_add] using exactAt _ _ _ _ afterStart
  rw [bind_run,afterStart']
  dsimp only
  rw [bind_run,chargeAt_one]
  dsimp only
  rw [bind_run,reorderIdentity dependencies bits initial (left+cost) bounded id]
  dsimp only
  have final := Exact.Matrix.composeWork_extend _ _ _ _ _ left last
  have final' : (exactWork (Exact.Matrix.composeWork initial actual)).run (left+cost) =
      (.ok actual,left) := by
    simpa only [Nat.add_comm left, Nat.zero_add] using exactAt _ _ _ _ final
  rw [bind_run,final']
  rfl

theorem reconstructSingle_execution (dependencies : List Dependency) (program : Program)
    (actual : Matrix) (work left : Nat) (ok : (reconstructSingle dependencies program).run work = (.ok actual,left)) :
    Reconstruction dependencies program actual := by
  obtain ⟨checked,verifiedWork,verified,h⟩ := bind_success _ _ _ _ _ ok
  unfold reconstructSingleChecked at h
  split at h
  · rename_i bits steps output axes events
    obtain ⟨_,a,scope,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,b,_,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨matrix,c,circuit,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨read,d,available,h⟩ := bind_success _ _ _ _ _ h
    obtain ⟨_,e,dimensions,h⟩ := bind_success _ _ _ _ _ h
    have same := (pure_success _ _ _ _ h).1
    subst actual
    have same := (matrixRead_value _ _ _ _ available).1
    subst read
    have admitted := matrixRead_admitted _ _ _ _ available
    have shape := (guard_success _ _ _ _ scope).1
    have sizes := (guard_success _ _ _ _ dimensions).1
    simp only [Bool.and_eq_true,beq_iff_eq] at shape sizes
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,input⟩,frame⟩ := shape
    obtain ⟨initial,identity⟩ := readIdentity 256 (by decide)
    obtain ⟨budget,tail,calculated⟩ := singleCircuit_event dependencies 8 steps matrix initial b c
      (by decide) circuit admitted sizes.1 sizes.2 identity
    exact ⟨checked,initial,⟨[],[],matrix⟩,work,verifiedWork,budget,tail,verified,
      by simpa only [input] using identity,by simpa only [events] using calculated,rfl,rfl⟩
  · cases h

theorem expansion_bound (dependencies : List Nat) (bits : Nat) (events : List Semantics.Raw.Event)
    (actual work left : Nat) (ok : (expansion dependencies bits events).run work = (.ok actual,left)) :
    actual ≤ 1000000 := by
  obtain ⟨counts,middle,_,h⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,after,hg,h⟩ := bind_success _ _ _ _ _ h
  have same := (pure_success _ _ _ _ h).1
  subst actual
  have limits := (guard_success _ _ _ _ hg).1
  simp only [Bool.and_eq_true,decide_eq_true_eq] at limits
  exact Nat.max_le.mpr ⟨limits.2,by decide⟩

theorem checkEntry_conditions (before : List Receipt) (input : Input) (binding : Binding)
    (receipt : Receipt) (work left : Nat)
    (ok : (checkEntry before input binding).run work = (.ok receipt,left)) :
    input = binding ∧ receipt.input = input ∧
    preflight input.signature input.implementation = true ∧ preflight input.signature input.specification = true ∧
    Raw.Function.identityValid input.identity = true ∧ receipt.depth = depth before input ∧
    receipt.depth ≤ 32 ∧ receipt.expandedSteps ≤ 1000000 ∧
    ∃ a b c d e f,
      (reconstruct (before.map Receipt.dependency) input.implementation).run a = (.ok receipt.meaning,b) ∧
      (reconstruct (before.map Receipt.dependency) input.specification).run c = (.ok receipt.meaning,d) ∧
      (wholeSpace receipt.meaning).run e = (.ok (),f) := by
  obtain ⟨_,w₁,hb,h⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,w₂,hi,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,w₃,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,w₄,hp,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,w₅,hd,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨impl,w₆,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨spec,w₇,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨implementation,w₈,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨specification,w₉,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨expanded,w₁₀,he,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,w₁₁,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨actual,w₁₂,ha,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨specified,w₁₃,hs,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,w₁₄,hg,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,w₁₅,hw,h⟩ := bind_success _ _ _ _ _ h
  have same := (pure_success _ _ _ _ h).1
  have eq := beq_iff_eq.mp (guard_success _ _ _ _ hg).1
  have pre := (guard_success _ _ _ _ hp).1
  simp only [Bool.and_eq_true] at pre
  subst receipt
  subst specified
  exact ⟨same_sound _ _ (guard_success _ _ _ _ hb).1,rfl,pre.1,pre.2,
    (guard_success _ _ _ _ hi).1,rfl,of_decide_eq_true (guard_success _ _ _ _ hd).1,
    expansion_bound _ _ _ _ _ _ he,w₁₁,w₁₂,w₁₂,w₁₃,w₁₄,w₁₅,ha,hs,hw⟩

inductive CheckedChain : List Receipt → List (Input × Binding) → List Receipt → Prop
  | nil (before) : CheckedChain before [] before
  | cons (before input binding rest receipt final work left)
      (checked : (checkEntry before input binding).run work = (.ok receipt,left))
      (remaining : CheckedChain (before ++ [receipt]) rest final) :
      CheckedChain before ((input,binding)::rest) final

theorem fold_checked (pairs : List (Input × Binding)) (before final : List Receipt) (work left : Nat)
    (ok : (pairs.foldlM (fun previous (input,binding) => do
      let checked ← checkEntry previous input binding
      return previous ++ [checked]) before).run work = (.ok final,left)) :
    CheckedChain before pairs final := by
  induction pairs generalizing before work with
  | nil =>
    simp only [List.foldlM_nil] at ok
    rw [(pure_success _ _ _ _ ok).1]
    exact .nil _
  | cons pair pairs ih =>
    simp only [List.foldlM_cons] at ok
    obtain ⟨next,w₁,hn,hr⟩ := bind_success _ _ _ _ _ ok
    obtain ⟨receipt,w₂,hc,h⟩ := bind_success _ _ _ _ _ hn
    have same := (pure_success _ _ _ _ h).1
    subst next
    exact .cons _ _ _ _ _ _ work w₂ hc (ih _ w₁ hr)

theorem checkAll_fresh (inputs : List Input) (bindings : List Binding) (receipts : List Receipt)
    (work left : Nat) (ok : (checkAll inputs bindings).run work = (.ok receipts,left)) :
    inputs.length = bindings.length ∧ CheckedChain [] (inputs.zip bindings) receipts := by
  obtain ⟨_,middle,hg,h⟩ := bind_success _ _ _ _ _ ok
  have guard := (guard_success _ _ _ _ hg).1
  simp only [Bool.and_eq_true,beq_iff_eq] at guard
  exact ⟨guard.1,fold_checked _ _ _ _ _ h⟩

theorem CheckedChain.inputs {before pairs final} (chain : CheckedChain before pairs final) :
    final.map (·.input) = before.map (·.input) ++ pairs.map Prod.fst := by
  induction chain with
  | nil => simp
  | cons before input binding rest receipt final work left checked remaining ih =>
    have same := (checkEntry_conditions _ _ _ _ _ _ checked).2.1
    simpa [same,List.map_append,List.append_assoc] using ih

theorem CheckedChain.bindings {before pairs final} (chain : CheckedChain before pairs final) :
    pairs.map Prod.fst = pairs.map Prod.snd := by
  induction chain with
  | nil => rfl
  | cons before input binding rest receipt final work left checked remaining ih =>
    simp [(checkEntry_conditions _ _ _ _ _ _ checked).1,ih]

end QleisliKernel.Raw.BranchFunction
