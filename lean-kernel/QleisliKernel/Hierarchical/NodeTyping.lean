import QleisliKernel.Hierarchical.Structural

/-! Local typing of actual hierarchical definition bodies.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
Finite leaves and compute/uncompute equations remain explicit obligations of
the semantic pass. This module issues no semantic evidence. -/

namespace QleisliKernel.Hierarchical.NodeTyping
open Artifact

/-- Effects are inferred from actual children, never weakened by a declaration. -/
def join (first second : Effect) : Effect := match first, second with
  | .observe, _ | _, .observe => .observe
  | .iso, _ | _, .iso => .iso
  | _, _ => .unitary

def quantumOnly (interface : Interface) : Bool :=
  interface.inputs.classical.isEmpty && interface.outputs.classical.isEmpty

def closed (definition : Definition) : Bool :=
  definition.effect == Effect.unitary && quantumOnly definition.interface &&
    definition.interface.inputs == definition.interface.outputs

def append (first second : Side) : Side :=
  ⟨first.quantum ++ second.quantum, first.classical ++ second.classical⟩

def ownerNames (side : Side) : Array Nat := side.quantum.map QuantumPort.owner

def valueNames (side : Side) : Array Nat := side.classical.map ClassicalPort.value

def disjoint (first second : Array Nat) : Bool := first.all (fun n => !second.contains n)

def disjointFrames (first second : Interface) : Bool :=
  disjoint (ownerNames first.inputs ++ ownerNames first.outputs)
    (ownerNames second.inputs ++ ownerNames second.outputs) &&
  disjoint (wires first.inputs ++ wires first.outputs) (wires second.inputs ++ wires second.outputs) &&
  disjoint (valueNames first.inputs ++ valueNames first.outputs)
    (valueNames second.inputs ++ valueNames second.outputs)

deriving instance ReflBEq, LawfulBEq for Layout.TypeAtom, QuantumPort, ClassicalPort,
  Side, Interface

private theorem wires_append_aux (ports : List QuantumPort) (acc suffix : Array Nat) :
    ports.foldl (fun axes port => axes ++ port.axes) (acc ++ suffix) =
      acc ++ ports.foldl (fun axes port => axes ++ port.axes) suffix := by
  induction ports generalizing acc suffix with
  | nil => rfl
  | cons port tail ih =>
    simpa only [List.foldl_cons, Array.append_assoc] using ih acc (suffix ++ port.axes)

private theorem wires_append (a b : Side) : wires (append a b) = wires a ++ wires b := by
  simp only [wires, append, ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  simpa only [Array.append_empty] using wires_append_aux b.quantum.toList
    (a.quantum.toList.foldl (fun axes port => axes ++ port.axes) #[]) #[]

private theorem disjoint_iff_noShared (left right : Array Nat) :
    disjoint left right = true ↔ ∀ n, n ∈ left → n ∉ right := by
  unfold disjoint
  rw [← Array.all_toList]
  simp only [List.all_eq_true, Array.mem_toList_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Array.contains_iff_mem]

private theorem nodup_separates {a b : Array Nat} (valid : (a ++ b).toList.Nodup) :
    ∀ n, n ∈ a → n ∉ b := by
  rw [Array.toList_append, List.nodup_append] at valid
  intro x ha hb
  exact (valid.2.2 x (by simpa using ha) x (by simpa using hb)) rfl

private theorem sideValid_fields (s : Side) (ok : sideValid s = true) :
    (ownerNames s).toList.Nodup ∧ (wires s).toList.Nodup ∧ (valueNames s).toList.Nodup := by
  unfold sideValid at ok
  split at ok
  · contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨by simpa [ownerNames] using ok.1.1.2, ok.2, by simpa [valueNames] using ok.1.2⟩

private theorem sideSeparates (a b : Side) (ok : sideValid (append a b) = true) :
    (∀ n, n ∈ ownerNames a → n ∉ ownerNames b) ∧
    (∀ n, n ∈ wires a → n ∉ wires b) ∧
    (∀ n, n ∈ valueNames a → n ∉ valueNames b) := by
  obtain ⟨o,w,c⟩ := sideValid_fields _ ok
  exact ⟨nodup_separates (by simpa [ownerNames, append, Array.map_append] using o),
    nodup_separates (by simpa only [wires_append] using w),
    nodup_separates (by simpa [valueNames, append, Array.map_append] using c)⟩

private theorem stationaryBounds (ids : Side → Array Nat) (a b : Interface)
    (before : ∀ n, n ∈ ids a.inputs → n ∉ ids b.inputs)
    (after : ∀ n, n ∈ ids a.outputs → n ∉ ids b.outputs)
    (stationary : a.inputs = a.outputs ∨ b.inputs = b.outputs) :
    disjoint (ids a.inputs ++ ids a.outputs) (ids b.inputs ++ ids b.outputs) = true := by
  apply (disjoint_iff_noShared ..).2
  intro n left right
  simp only [Array.mem_append] at left right
  rcases stationary with h | h
  · rw [← h] at after left
    rcases right with hi | ho
    · exact before n (left.elim id id) hi
    · exact after n (left.elim id id) ho
  · rw [← h] at after right
    rcases left with hi | ho
    · exact before n hi (right.elim id id)
    · exact after n ho (right.elim id id)

private theorem disjointFrames_of_stationary (a b : Interface)
    (before : sideValid (append a.inputs b.inputs) = true)
    (after : sideValid (append a.outputs b.outputs) = true)
    (stationary : a.inputs = a.outputs ∨ b.inputs = b.outputs) : disjointFrames a b = true := by
  obtain ⟨io,iw,ic⟩ := sideSeparates _ _ before
  obtain ⟨oo,ow,oc⟩ := sideSeparates _ _ after
  simp [disjointFrames, stationaryBounds ownerNames a b io oo stationary,
    stationaryBounds wires a b iw ow stationary, stationaryBounds valueNames a b ic oc stationary]

private def tensorFrame (a b : Interface) : Interface :=
  ⟨append a.inputs b.inputs, append a.outputs b.outputs⟩

def stationaryTensor (a b : Interface) : Bool :=
  a.inputs == a.outputs || b.inputs == b.outputs

/-- Prepared parent headers and a stationary operand establish cross-frame
freshness. The complete ordered parent frame is checked in both cases. -/
private def preparedTensorFrame (parent a b : Interface) : Bool :=
  parent == tensorFrame a b && (stationaryTensor a b || disjointFrames a b)

private theorem preparedTensorFrame_eq (parent a b : Interface) (valid : parent.valid = true) :
    preparedTensorFrame parent a b = (disjointFrames a b && parent == tensorFrame a b) := by
  by_cases complete : parent = tensorFrame a b
  · subst parent
    cases hs : stationaryTensor a b
    · simp [preparedTensorFrame, hs]
    · have same : a.inputs = a.outputs ∨ b.inputs = b.outputs := by
        simpa only [stationaryTensor, Bool.or_eq_true, beq_iff_eq] using hs
      simp only [tensorFrame, Interface.valid, Bool.and_eq_true] at valid
      have separated := disjointFrames_of_stationary a b valid.1 valid.2 same
      simp [preparedTensorFrame, hs, separated]
  · simp [preparedTensorFrame, beq_eq_false_iff_ne.mpr complete]

def tensorAfterHeaders (optimized : Bool) (parent a b : Interface) : Bool :=
  if optimized then preparedTensorFrame parent a b else
    disjointFrames a b && parent == tensorFrame a b

theorem tensorAfterHeaders_eq (optimized : Bool) (parent a b : Interface)
    (valid : parent.valid = true) :
    tensorAfterHeaders optimized parent a b = (disjointFrames a b &&
      parent == (⟨append a.inputs b.inputs, append a.outputs b.outputs⟩ : Interface)) := by
  cases optimized
  · rfl
  · exact preparedTensorFrame_eq parent a b valid

def tensorOperands {α : Type} (rows : Array α) (interface : α → Interface) (left right : Nat) :
    Option (Interface × Interface) := do
  let a ← rows[left]?
  let b ← rows[right]?
  return (interface a, interface b)

private def stationarityFields (a b : Interface) : Nat :=
  1 + sideFields a.inputs + sideScan a.outputs + sideFields b.inputs + sideScan b.outputs

/-- The first stationarity test selects the charge. The row predicate
checks the same operands under the selected linear or full allowance. -/
def tensorAttemptCharge (operands : Option (Interface × Interface)) (requestBudget : Bool) : Nat :=
  (operands.map fun (a, b) => 8 * (if requestBudget then stationarityFields a b else
    1 + sideFields a.inputs + sideFields a.outputs + sideFields b.inputs + sideFields b.outputs)).getD 0

/-- Concatenation reads the port records. The ordered parent comparison and
stationarity test pay for comparisons of the fields within those records. -/
def stationaryTensorHeaderCost (parent a b : Interface) : Nat :=
  parent.charge + 2 + stationarityFields a b + a.scan + b.scan

/-- Each pair is (callee identity, caller identity); domains stay separate. -/
def Consistent (pairs : Array (Nat × Nat)) : Prop :=
  ∀ i j : Fin pairs.size, pairs[i].1 = pairs[j].1 ↔ pairs[i].2 = pairs[j].2

instance (pairs : Array (Nat × Nat)) : Decidable (Consistent pairs) := by
  unfold Consistent
  infer_instance

def pairs (source destination map : Array Nat) : Option (Array (Nat × Nat)) :=
  (Array.range destination.size).mapM fun i => do
    let dst ← destination[i]?
    let position ← map[i]?
    let src ← source[position]?
    return (dst, src)

def renamed (caller callee : Interface) (input output : PortMap) : Bool :=
  (do
    let qi ← pairs (ownerNames caller.inputs) (ownerNames callee.inputs) input.owners
    let qo ← pairs (ownerNames callee.outputs) (ownerNames caller.outputs) output.owners
    let wi ← pairs (wires caller.inputs) (wires callee.inputs) input.axes
    let wo ← pairs (wires callee.outputs) (wires caller.outputs) output.axes
    let ci ← pairs (valueNames caller.inputs) (valueNames callee.inputs) input.classical
    let co ← pairs (valueNames callee.outputs) (valueNames caller.outputs) output.classical
    return decide (Consistent (qi ++ qo.map Prod.swap) ∧
      Consistent (wi ++ wo.map Prod.swap) ∧ Consistent (ci ++ co.map Prod.swap))).getD false

def sequence (artifact : Artifact) (children : Array Nat) : Option (Interface × Effect) := do
  let firstIndex ← children[0]?
  let first ← artifact.definitions[firstIndex]?
  let result ← children.toList.drop 1 |>.foldlM (fun state index => do
    let child ← artifact.definitions[index]?
    if state.1 != child.interface.inputs then none else
      some (child.interface.outputs, join state.2 child.effect))
    (first.interface.outputs, first.effect)
  return (⟨first.interface.inputs, result.1⟩, result.2)

def controlledInterface (parent child : Interface) : Bool :=
  (do
    let control : QuantumPort ← parent.inputs.quantum[0]?
    return quantumOnly child &&
      child.inputs.quantum.map QuantumPort.basis == child.outputs.quantum.map QuantumPort.basis &&
      control.basis == #[Layout.TypeAtom.bit] && control.axes.size == 1 &&
      parent.inputs == append ⟨#[control],#[]⟩ child.inputs &&
      parent.outputs == append ⟨#[control],#[]⟩ child.outputs &&
      !(ownerNames child.inputs ++ ownerNames child.outputs).contains control.owner &&
      disjoint control.axes (wires child.inputs ++ wires child.outputs)).getD false

def controlled (parent child : Definition) : Bool :=
  parent.effect == Effect.unitary && child.effect == Effect.unitary &&
    controlledInterface parent.interface child.interface

def phase (definition : Definition) (target : Nat) : Bool :=
  definition.effect == Effect.unitary && definition.interface.inputs == definition.interface.outputs &&
    definition.interface.inputs.quantum.any (fun p => p.owner == target && p.basis == #[Layout.TypeAtom.bit])

def observe (definition : Definition) (input output : Nat) : Bool :=
  let before := definition.interface.inputs
  let after := definition.interface.outputs
  definition.effect == Effect.observe &&
    before.quantum.any (fun p => p.owner == input && p.basis == #[Layout.TypeAtom.bit]) &&
    after.classical.any (fun p => p.value == output && p.basis == #[Layout.TypeAtom.bit]) &&
    !(valueNames before).contains output &&
    after.quantum == before.quantum.filter (fun p => p.owner != input) &&
    before.classical == after.classical.filter (fun p => p.value != output)

def initializeZero (definition : Definition) (output : Nat) : Bool :=
  let before := definition.interface.inputs
  let after := definition.interface.outputs
  definition.effect == Effect.iso && !(ownerNames before).contains output &&
    after.quantum.any (fun p => p.owner == output && p.basis == #[Layout.TypeAtom.bit] &&
      disjoint p.axes (wires before)) &&
    before.quantum == after.quantum.filter (fun p => p.owner != output) &&
    before.classical == after.classical

def computed (artifact : Artifact) (definition : Definition) (compute useOp logical encoding : Nat) : Bool :=
  (do
    let c ← artifact.definitions[compute]?
    let w ← artifact.definitions[useOp]?
    let u ← artifact.meanings[logical]?
    let e ← artifact.encodings[encoding]?
    let .zeroScratch _ actualCompute := e.body | none
    return definition.effect == Effect.unitary && closed c && closed w && actualCompute == compute &&
      quantumOnly definition.interface && definition.interface.inputs == definition.interface.outputs &&
      definition.interface == u.interface && definition.interface.inputs == e.logical &&
      c.interface.outputs == e.physical && w.interface.inputs == e.physical).getD false

/-- Local structural conditions only. A leaf is deferred to the independently
reconstructed finite verifier; `computed` still needs its semantic premise. -/
def conditions (artifact : Artifact) (definition : Definition) : Bool :=
  definition.interface.valid && definition.body.bounded && match definition.body with
  | .leaf _ => true
  | .sequence children =>
    sequence artifact children == some (definition.interface, definition.effect)
  | .tensor left right =>
    (do
      let a ← artifact.definitions[left]?
      let b ← artifact.definitions[right]?
      return disjointFrames a.interface b.interface && definition.effect == join a.effect b.effect &&
        definition.interface == (⟨append a.interface.inputs b.interface.inputs,
          append a.interface.outputs b.interface.outputs⟩ : Interface)).getD false
  | .call child input output =>
    (do
      let callee ← artifact.definitions[child]?
      return definition.effect == callee.effect &&
        Ports.shapeValid definition.interface.inputs callee.interface.inputs input &&
        Ports.shapeValid callee.interface.outputs definition.interface.outputs output &&
        renamed definition.interface callee.interface input output).getD false
  | .repeatOp _ child =>
    (do
      let body ← artifact.definitions[child]?
      return closed body && definition.effect == Effect.unitary && definition.interface == body.interface).getD false
  | .inverse child =>
    (do
      let body ← artifact.definitions[child]?
      return definition.effect == Effect.unitary && body.effect == Effect.unitary && quantumOnly body.interface &&
        definition.interface == (⟨body.interface.outputs, body.interface.inputs⟩ : Interface)).getD false
  | .control child _ => (artifact.definitions[child]?.map (controlled definition)).getD false
  | .rewire map => definition.effect == Effect.unitary &&
    Ports.shapeValid definition.interface.inputs definition.interface.outputs map
  | .structural operation => definition.effect == Effect.unitary &&
    Structural.valid operation definition.interface
  | .dyadicPhase target _ _ => phase definition target
  | .computed c w u e => computed artifact definition c w u e
  | .observeZ input output => observe definition input output
  | .init0 output => initializeZero definition output

/-- These private predicates omit only validity already established on the
same immutable artifact by preparation. Full maps, freshness and shape remain. -/
private def portsAfterHeaders (optimized : Bool) (source destination : Side) (map : PortMap) : Bool :=
  if optimized then Ports.shapeAfterHeaders source destination map else
    Layout.structureValid (Ports.layout source destination map) (Ports.witness source map) &&
      decide (Ports.ClassicalMatch source destination map)

private theorem portsAfterHeaders_eq (optimized : Bool) (source destination : Side) (map : PortMap)
    (before : sideValid source = true) (after : sideValid destination = true) :
    portsAfterHeaders optimized source destination map = Ports.shapeValid source destination map := by
  cases optimized
  · simp [portsAfterHeaders, Ports.shapeValid, before, after]
  · simpa only [portsAfterHeaders, ↓reduceIte] using
      Ports.shapeAfterHeaders_eq source destination map before after

private def preparedConditions (optimized : Bool) (artifact : Artifact) (definition : Definition) : Bool :=
  definition.body.bounded && match definition.body with
  | .leaf _ => true
  | .sequence children =>
    sequence artifact children == some (definition.interface, definition.effect)
  | .tensor left right =>
    (do
      let a ← artifact.definitions[left]?
      let b ← artifact.definitions[right]?
      return definition.effect == join a.effect b.effect &&
        tensorAfterHeaders optimized definition.interface a.interface b.interface).getD false
  | .call child input output =>
    (do
      let callee ← artifact.definitions[child]?
      return definition.effect == callee.effect &&
        portsAfterHeaders false definition.interface.inputs callee.interface.inputs input &&
        portsAfterHeaders false callee.interface.outputs definition.interface.outputs output &&
        renamed definition.interface callee.interface input output).getD false
  | .repeatOp _ child =>
    (do
      let body ← artifact.definitions[child]?
      return closed body && definition.effect == Effect.unitary && definition.interface == body.interface).getD false
  | .inverse child =>
    (do
      let body ← artifact.definitions[child]?
      return definition.effect == Effect.unitary && body.effect == Effect.unitary && quantumOnly body.interface &&
        definition.interface == (⟨body.interface.outputs, body.interface.inputs⟩ : Interface)).getD false
  | .control child _ => (artifact.definitions[child]?.map (controlled definition)).getD false
  | .rewire map => definition.effect == Effect.unitary &&
    portsAfterHeaders optimized definition.interface.inputs definition.interface.outputs map
  | .structural operation => definition.effect == Effect.unitary &&
    Structural.preparedValid operation definition.interface
  | .dyadicPhase target _ _ => phase definition target
  | .computed c w u e => computed artifact definition c w u e
  | .observeZ input output => observe definition input output
  | .init0 output => initializeZero definition output

private theorem preparedConditions_eq (optimized : Bool) (artifact : Artifact) (headers : Headers artifact)
    (definition : Definition) (valid : definition.interface.valid = true) :
    preparedConditions optimized artifact definition = conditions artifact definition := by
  have sides : sideValid definition.interface.inputs = true ∧
      sideValid definition.interface.outputs = true := by
    simpa only [Interface.valid, Bool.and_eq_true] using valid
  cases hb : definition.body <;>
    simp only [preparedConditions, conditions, hb, valid, Bool.true_and]
  case tensor left right =>
    cases hLeft : artifact.definitions[left]? with
    | none => simp
    | some a =>
      cases hRight : artifact.definitions[right]? with
      | none => simp [bind, Option.bind]
      | some b =>
        simp only [bind, Option.bind, tensorAfterHeaders_eq optimized _ _ _ valid,
          Bool.and_assoc, Bool.and_left_comm]
  case call child input output =>
    cases hc : artifact.definitions[child]? with
    | none => simp
    | some callee =>
      have other := headers.1 child callee hc
      have otherSides : sideValid callee.interface.inputs = true ∧
          sideValid callee.interface.outputs = true := by
        simpa only [Interface.valid, Bool.and_eq_true] using other
      simp only [bind, Option.bind, portsAfterHeaders_eq false _ _ _ sides.1 otherSides.1,
        portsAfterHeaders_eq false _ _ _ otherSides.2 sides.2]
  case rewire map => rw [portsAfterHeaders_eq optimized _ _ _ sides.1 sides.2]
  case structural operation => rw [Structural.preparedValid_eq _ _ valid]

/-- Header cost includes every actual referenced definition/meaning/encoding,
including shared endpoints. Proof references cannot occur in a body. -/
def refCost (cost : Side → Nat) (artifact : Artifact) (ref : Ref) : Nat :=
  match ref.table with
  | .definition => (artifact.definitions[ref.index]?.map
      (fun d => cost d.interface.inputs + cost d.interface.outputs)).getD 0
  | .meaning => (artifact.meanings[ref.index]?.map
      (fun m => cost m.interface.inputs + cost m.interface.outputs)).getD 0
  | .encoding => (artifact.encodings[ref.index]?.map
      (fun e => cost e.logical + cost e.physical)).getD 0
  | .proof => 0

def headerCost (cost : Side → Nat) (artifact : Artifact) (definition : Definition) : Nat :=
  cost definition.interface.inputs + cost definition.interface.outputs +
    definition.body.references.foldl (fun sum ref => sum + 1 + refCost cost artifact ref) 0

/-- Each link compares the previous output with the next input. Array length
checks bound that comparison by the previous output's fields. The enclosing
row pays for the two boundary comparisons. -/
def sequenceHeaderCost {α : Type} (rows : Array α) (interface : α → Interface)
    (children : Array Nat) (parent : Interface) : Nat :=
  parent.charge + children.foldl (fun total child =>
    total + 1 + ((rows[child]?.map interface).map fun i =>
      sideFields i.outputs + sideScan i.inputs).getD 0) 0

def mapsCost (artifact : Artifact) (definition : Definition) : Nat :=
  match definition.body with
  | .call child input output =>
    (artifact.definitions[child]?.map (fun callee =>
      Ports.workCharge definition.interface.inputs callee.interface.inputs input +
      Ports.workCharge callee.interface.outputs definition.interface.outputs output)).getD 0
  | .rewire map => Ports.workCharge definition.interface.inputs definition.interface.outputs map
  | .structural _ => Structural.workCharge definition.interface
  | _ => 0

structure Checked where
  visits : Nat
  deriving Repr

/-- The caller must also check every child body and all semantic obligations.
No cache, body count or finite payload is trusted by this local check. -/
def check (artifact : Artifact) (index remaining : Nat) : Except Error Checked :=
  if remaining > Limits.maxVisits then .error .limit else
  match artifact.definitions[index]? with
  | none => .error .invalidIr
  | some definition =>
    let initial := 1 + definition.body.referenceCount + definition.body.charge + definition.interface.scan
    if initial > remaining then .error .limit else
    let scan := initial + headerCost sideScan artifact definition
    if scan > remaining then .error .limit else
    let charge := scan + 16 * (1 + definition.body.charge + headerCost sideCharge artifact definition) +
      mapsCost artifact definition
    if charge > remaining then .error .limit else
    if !conditions artifact definition then .error .invalidIr else .ok ⟨charge⟩

/-- Acceptance is about the actual indexed node, with a shared remaining budget. -/
theorem check_conditions (artifact : Artifact) (index remaining : Nat) (checked : Checked)
    (accepted : check artifact index remaining = .ok checked) :
    checked.visits ≤ remaining ∧ remaining ≤ 2000000 ∧
    ∃ definition, artifact.definitions[index]? = some definition ∧ conditions artifact definition = true := by
  unfold check at accepted
  split at accepted
  next invalid => contradiction
  next limit =>
    cases hd : artifact.definitions[index]? with
    | none => simp [hd] at accepted
    | some definition =>
      simp only [hd] at accepted
      split at accepted
      next invalid => contradiction
      next initial =>
        split at accepted
        next invalid => contradiction
        next scanned =>
          split at accepted
          next invalid => contradiction
          next charged =>
            split at accepted
            next invalid => contradiction
            next valid =>
              cases Except.ok.inj accepted
              exact ⟨Nat.le_of_not_gt charged, Nat.le_of_not_gt limit, definition, rfl,
                by simpa using valid⟩

/-- Linear own-header equality still occurs in body checks. Referenced
headers and map/freshness costs retain their original conservative charges. -/
private def equalityFields (side : Side) : Nat :=
  1 + side.quantum.foldl (fun n p => n + 3 + 2*p.basis.size + p.axes.size) 0 +
    side.classical.foldl (fun n p => n + 2 + 2*p.basis.size) 0

private def preparedCharge (original : Nat) (interface : Interface) : Nat :=
  min original (original - 16 * interface.charge +
    16 * (equalityFields interface.inputs + equalityFields interface.outputs))

private theorem preparedCharge_le (original : Nat) (interface : Interface) :
    preparedCharge original interface ≤ original := Nat.min_le_left _ _

/-- The original non-map charge includes complete own-header validation.
Removing just its separately charged map component cannot underflow. -/
private theorem maps_le_preparedCharge (base maps : Nat) (interface : Interface)
    (headerCovered : 16 * interface.charge ≤ base) :
    maps ≤ preparedCharge (base + maps) interface := by
  unfold preparedCharge
  omega

private theorem headerCost_coversOwn (artifact : Artifact) (definition : Definition) :
    definition.interface.charge ≤ headerCost sideCharge artifact definition := by
  unfold headerCost Interface.charge
  omega

private theorem originalMapsCovered (artifact : Artifact) (definition : Definition) (scan : Nat) :
    mapsCost artifact definition ≤ preparedCharge
      (scan + 16 * (1 + definition.body.charge + headerCost sideCharge artifact definition) +
        mapsCost artifact definition) definition.interface := by
  apply maps_le_preparedCharge
  have own := headerCost_coversOwn artifact definition
  omega

/-- This first optimization is limited to actual rewire rows. Calls retain
both original map charges and their joint-frame `renamed` consistency checks;
no quadratic renaming allowance is inferred from an identity selector. -/
private def mapAttempts (cost : Side → Side → PortMap → Nat)
    (_artifact : Artifact) (definition : Definition) : Nat :=
  match definition.body with
  | .rewire map => cost definition.interface.inputs definition.interface.outputs map
  | _ => 0

private def selectedMapsCost (artifact : Artifact) (definition : Definition)
    (requestBudget : Bool) : Nat :=
  match definition.body with
  | .rewire map =>
    Ports.selectedWorkCharge definition.interface.inputs definition.interface.outputs map requestBudget
  | .structural operation =>
    if requestBudget then Structural.preparedWorkCharge operation definition.interface
    else Structural.workCharge definition.interface
  | _ => mapsCost artifact definition

/-- A local map pays for the complete typed port comparison in its own
allowance. The enclosing row still pays for bounds and the header size scans
needed to select that allowance. -/
def localMapRowCharge (scan body : Nat) (interface : Interface) : Nat :=
  scan + 16 * (1 + body + interface.scan)

private def selectedRowCost (definition : Definition) (scan legacy maps : Nat)
    (requestBudget : Bool) : Nat :=
  if !requestBudget then legacy - maps else match definition.body with
  | .rewire _ | .structural _ =>
    min (legacy - maps) (localMapRowCharge scan definition.body.charge definition.interface)
  | _ => legacy - maps

private def finishPrepared (optimized : Bool) (artifact : Artifact) (definition : Definition)
    (charge remaining : Nat) : Except Error Checked :=
  if charge > remaining then .error .limit else
  if !preparedConditions optimized artifact definition then .error .invalidIr else .ok ⟨charge⟩

private theorem finishPrepared_conditions (optimized : Bool) (artifact : Artifact)
    (headers : Headers artifact) (definition : Definition)
    (valid : definition.interface.valid = true) (charge remaining : Nat) (checked : Checked)
    (accepted : finishPrepared optimized artifact definition charge remaining = .ok checked) :
    checked.visits ≤ remaining ∧ conditions artifact definition = true := by
  unfold finishPrepared at accepted
  split at accepted
  next exceeded => contradiction
  next charged =>
    split at accepted
    next invalid => contradiction
    next good =>
      cases Except.ok.inj accepted
      have complete : preparedConditions optimized artifact definition = true := by simpa using good
      exact ⟨Nat.le_of_not_gt charged,
        by simpa only [preparedConditions_eq optimized artifact headers definition valid] using complete⟩

private def linearHeaderCost (artifact : Artifact) (definition : Definition) : Nat :=
  definition.interface.charge + definition.body.references.foldl
    (fun sum ref => sum + 1 + refCost sideFields artifact ref) 0

/-- Prepared sequence, power, inverse and control bodies use ordered header
comparisons. The control frame adds one owner and one wire; its freshness
scans each child side once. Preparation has already validated the references. -/
private def preparedHeaderCost (artifact : Artifact) (definition : Definition)
    (requestBudget : Bool) : Nat :=
  let full := headerCost sideCharge artifact definition
  match definition.body with
  | .sequence children =>
    min full (if requestBudget then
      sequenceHeaderCost artifact.definitions Definition.interface children definition.interface
      else linearHeaderCost artifact definition)
  | .repeatOp _ _ | .inverse _ | .control _ _ =>
    min full (linearHeaderCost artifact definition)
  | _ => full

private def definitionTensorOperands (artifact : Artifact) (definition : Definition) :
    Option (Interface × Interface) :=
  match definition.body with
  | .tensor left right => tensorOperands artifact.definitions Definition.interface left right
  | _ => none

private def preparedCheck (artifact : Artifact) (index remaining : Nat) (requestBudget : Bool) :
    Except Error Checked :=
  if remaining > Limits.maxVisits then .error .limit else
  match artifact.definitions[index]? with
  | none => .error .invalidIr
  | some definition =>
    let initial := 1 + definition.body.referenceCount + definition.body.charge + definition.interface.scan
    if initial > remaining then .error .limit else
    let scan := initial + headerCost sideScan artifact definition
    if scan > remaining then .error .limit else
    let maps := mapsCost artifact definition
    let original := scan +
      16 * (1 + definition.body.charge + preparedHeaderCost artifact definition requestBudget) + maps
    let legacy := preparedCharge original definition.interface
    -- This raw-size guard does not run an identity selector. If the old route
    -- fits but optional full scan/fallback could reach the boundary, retain
    -- the original algorithm and original charge before starting that work.
    let operands := definitionTensorOperands artifact definition
    let tensorAttempt := tensorAttemptCharge operands requestBudget
    let upper := mapAttempts Ports.identityAttemptUpper artifact definition + tensorAttempt
    if legacy ≤ remaining && legacy + upper > remaining then
      finishPrepared false artifact definition legacy remaining
    else
      let probe := mapAttempts Ports.identityScanCharge artifact definition
      if scan + probe > remaining then .error .limit else
      let attempt := mapAttempts
        (fun source destination map => Ports.identityAttemptCharge source destination map requestBudget)
        artifact definition
      if scan + attempt + tensorAttempt > remaining then .error .limit else
      let charge := selectedRowCost definition scan legacy maps requestBudget +
        selectedMapsCost artifact definition requestBudget
      let charge := (operands.map fun (a, b) =>
        if stationaryTensor a b then
          let header := if requestBudget then stationaryTensorHeaderCost definition.interface a b
            else linearHeaderCost artifact definition
          let linear := scan + 16 * (1 + definition.body.charge + header)
          min charge (preparedCharge linear definition.interface)
        else charge).getD charge
      finishPrepared true artifact definition (charge + tensorAttempt) remaining

private theorem preparedCheck_conditions (artifact : Artifact) (headers : Headers artifact)
    (index remaining : Nat) (checked : Checked)
    {requestBudget : Bool} (accepted : preparedCheck artifact index remaining requestBudget = .ok checked) :
    checked.visits ≤ remaining ∧ remaining ≤ 2000000 ∧
    ∃ definition, artifact.definitions[index]? = some definition ∧ conditions artifact definition = true := by
  unfold preparedCheck at accepted
  split at accepted
  next invalid => contradiction
  next limit =>
    cases hd : artifact.definitions[index]? with
    | none => simp [hd] at accepted
    | some definition =>
      simp only [hd] at accepted
      split at accepted
      next invalid => contradiction
      next initial =>
        split at accepted
        next invalid => contradiction
        next scanned =>
          have header := headers.1 index definition hd
          split at accepted
          next legacy =>
            have complete := finishPrepared_conditions false artifact headers definition header _ _ checked accepted
            exact ⟨complete.1, Nat.le_of_not_gt limit, definition, rfl, complete.2⟩
          next selected =>
            split at accepted
            next invalid => contradiction
            next probed =>
              split at accepted
              next invalid => contradiction
              next attempted =>
                have complete := finishPrepared_conditions true artifact headers definition header _ _ checked accepted
                exact ⟨complete.1, Nat.le_of_not_gt limit, definition, rfl, complete.2⟩

private def preparedStep (artifact : Artifact) (requestBudget : Bool) (used index : Nat) :
    Except Failure Nat :=
  match preparedCheck artifact index (Limits.maxVisits - used) requestBudget with
  | .error kind => .error ⟨kind, some ⟨.definition,index⟩⟩
  | .ok checked =>
    if used + checked.visits > Limits.maxVisits then .error ⟨.limit, some ⟨.definition,index⟩⟩
    else .ok (used + checked.visits)

private def preparedScan (artifact : Artifact) (indices : List Nat) (used : Nat)
    (requestBudget : Bool) : Except Failure Nat :=
  indices.foldlM (preparedStep artifact requestBudget) used

private theorem preparedScan_conditions (artifact : Artifact) (headers : Headers artifact)
    (indices : List Nat) (used total : Nat) (bounded : used ≤ 2000000)
    {requestBudget : Bool} (accepted : preparedScan artifact indices used requestBudget = .ok total) :
    used ≤ total ∧ total ≤ 2000000 ∧ ∀ index ∈ indices,
      ∃ definition, artifact.definitions[index]? = some definition ∧ conditions artifact definition = true := by
  induction indices generalizing used with
  | nil =>
    have same : used = total := by simpa [preparedScan, pure, Except.pure] using accepted
    subst total
    exact ⟨Nat.le_refl _, bounded, by simp⟩
  | cons index rest ih =>
    cases hc : preparedCheck artifact index (2000000-used) requestBudget with
    | error e => simp [preparedScan,preparedStep,hc,bind,Except.bind] at accepted
    | ok checked =>
      have facts := preparedCheck_conditions artifact headers index _ checked hc
      by_cases exceeded : used + checked.visits > 2000000
      · simp [preparedScan,preparedStep,hc,exceeded,bind,Except.bind] at accepted
      · have tail : preparedScan artifact rest (used+checked.visits) requestBudget = .ok total := by
          simp [preparedScan,preparedStep,hc,exceeded] at accepted
          exact accepted
        have all := ih _ (by omega) tail
        refine ⟨by omega,all.2.1,?_⟩
        intro entry member
        rcases List.mem_cons.mp member with equal | following
        · subst entry; exact facts.2.2
        · exact all.2.2 entry following

/-- Charge each shared definition once, including bodies used zero times. -/
def step (artifact : Artifact) (used index : Nat) : Except Failure Nat :=
  match check artifact index (Limits.maxVisits - used) with
  | .error kind => .error ⟨kind, some ⟨.definition,index⟩⟩
  | .ok checked =>
    if used + checked.visits > Limits.maxVisits then .error ⟨.limit, some ⟨.definition,index⟩⟩
    else .ok (used + checked.visits)

def scan (artifact : Artifact) (indices : List Nat) (used : Nat) : Except Failure Nat :=
  indices.foldlM (step artifact) used

theorem step_conditions (artifact : Artifact) (used index total : Nat)
    (accepted : step artifact used index = .ok total) :
    used ≤ total ∧ total ≤ 2000000 ∧
    ∃ definition, artifact.definitions[index]? = some definition ∧ conditions artifact definition = true := by
  unfold step at accepted
  cases hc : check artifact index (2000000 - used) with
  | error failure => simp [hc] at accepted
  | ok checked =>
    simp only [hc] at accepted
    split at accepted
    next invalid => contradiction
    next bound =>
      cases Except.ok.inj accepted
      exact ⟨Nat.le_add_right _ _, Nat.le_of_not_gt bound,
        (check_conditions artifact index _ checked hc).2.2⟩

theorem scan_conditions (artifact : Artifact) (indices : List Nat) (used total : Nat)
    (bounded : used ≤ 2000000) (accepted : scan artifact indices used = .ok total) :
    used ≤ total ∧ total ≤ 2000000 ∧ ∀ index ∈ indices,
      ∃ definition, artifact.definitions[index]? = some definition ∧ conditions artifact definition = true := by
  induction indices generalizing used with
  | nil =>
    have same : used = total := by simpa [scan, pure, Except.pure] using accepted
    subst total
    exact ⟨Nat.le_refl _, bounded, by simp⟩
  | cons index rest ih =>
    cases hs : step artifact used index with
    | error failure => simp [scan, hs, bind, Except.bind] at accepted
    | ok next =>
      have one := step_conditions artifact used index next hs
      have tail : scan artifact rest next = .ok total := by
        simp [scan, hs] at accepted
        exact accepted
      have all := ih next one.2.1 tail
      refine ⟨Nat.le_trans one.1 all.1, all.2.1, ?_⟩
      intro entry member
      rcases List.mem_cons.mp member with equal | following
      · subst entry; exact one.2.2
      · exact all.2.2 entry following

structure Typed where
  prepared : Prepared
  totalVisits : Nat
  deriving Repr

/-- Structural typing is another necessary phase, not semantic verification.
Finite leaves and computed regions must still discharge their semantic rules. -/
def checkAll (artifact : Artifact) (order : Array Nat) (requestBudget : Bool := false) :
    Except Failure Typed :=
  match prepare artifact order requestBudget with
  | .error failure => .error failure
  | .ok prepared =>
    let start := prepared.totalVisits + 3 * artifact.definitions.size
    if start > Limits.maxVisits then .error ⟨.limit,none⟩ else
      match preparedScan artifact (List.range artifact.definitions.size) start requestBudget with
      | .error failure => .error failure
      | .ok total => .ok ⟨prepared,total⟩

theorem checkAll_conditions (artifact : Artifact) (order : Array Nat) (typed : Typed)
    {requestBudget : Bool} (accepted : checkAll artifact order requestBudget = .ok typed) :
    prepare artifact order requestBudget = .ok typed.prepared ∧
    typed.prepared.totalVisits ≤ typed.totalVisits ∧ typed.totalVisits ≤ 2000000 ∧
    ∀ index < artifact.definitions.size,
      ∃ definition, artifact.definitions[index]? = some definition ∧ conditions artifact definition = true := by
  unfold checkAll at accepted
  cases hp : prepare artifact order requestBudget with
  | error failure => simp [hp] at accepted
  | ok prepared =>
    simp only [hp] at accepted
    split at accepted
    next invalid => contradiction
    next bounded =>
      cases hs : preparedScan artifact (List.range artifact.definitions.size)
          (prepared.totalVisits + 3 * artifact.definitions.size) requestBudget with
      | error failure => simp [hs] at accepted
      | ok total =>
        simp only [hs] at accepted
        cases Except.ok.inj accepted
        have h := preparedScan_conditions artifact (prepare_headers artifact order prepared hp) _ _ total (Nat.le_of_not_gt bounded) hs
        exact ⟨rfl, Nat.le_trans (Nat.le_add_right _ _) h.1, h.2.1,
          fun index inside => h.2.2 index (List.mem_range.mpr inside)⟩


end QleisliKernel.Hierarchical.NodeTyping
