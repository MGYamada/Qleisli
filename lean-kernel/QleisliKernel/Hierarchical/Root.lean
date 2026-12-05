import QleisliKernel.Hierarchical.Conditional

/-! Bind an actual checked entry to an independently supplied meaning graph.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
Graph pairing is an untrusted proposal. Finite description equalities remain
explicit obligations for the existing transitional exact finite reader. -/

namespace QleisliKernel.Hierarchical.Root
open Artifact

deriving instance DecidableEq for MeaningBody

structure Request where
  kind : Kind
  effect : Effect
  interface : Interface
  meanings : Array Meaning
  entry : Nat
  deriving Repr

structure Pair where
  actual : Nat
  requested : Nat
  children : Array Nat
  deriving Repr

/-- Reference-free constructor data; finite bytes have their own exact
obligation. Counts, polarity, complete maps and structural forms are retained. -/
def shape : MeaningBody → MeaningBody
  | .finite _ => .finite ByteArray.empty
  | .sequence _ => .sequence #[]
  | .tensor _ _ => .tensor 0 0
  | .inverse _ => .inverse 0
  | .control _ polarity => .control 0 polarity
  | .power _ count => .power 0 count
  | .qpeInstrument n m _ => .qpeInstrument n m 0
  | body => body

/-- Explicit coefficient admission compares dyadic turns with the exact sparse
phase-key ordering. The input bounds apply to both independently supplied literals. -/
def shapeMatches (sparsePhases : Bool) : MeaningBody → MeaningBody → Bool
  | .phase j k, .phase l h =>
    if sparsePhases then
      angleValid j k && angleValid l h && (RInfScalar.phaseOrder ⟨j,k⟩ ⟨l,h⟩ == .eq)
    else decide (shape (.phase j k) = shape (.phase l h))
  | actual, required => decide (shape actual = shape required)

def ShapeAgreement (sparsePhases : Bool) (actual required : MeaningBody) : Prop :=
  shape actual = shape required ∨
    ∃ j k l h, sparsePhases = true ∧ actual = .phase j k ∧ required = .phase l h ∧
      j * 2^h = l * 2^k

theorem shapeMatches_sound (sparsePhases : Bool) (actual required : MeaningBody)
    (matched : shapeMatches sparsePhases actual required = true) :
    ShapeAgreement sparsePhases actual required := by
  unfold shapeMatches at matched
  split at matched
  next j k l h =>
    split at matched
    next sparse =>
      simp only [Bool.and_eq_true, beq_iff_eq] at matched
      have same := matched.2
      rw [RInfScalar.phase_order_exact] at same
      exact Or.inr ⟨j,k,l,h,sparse,rfl,rfl,Nat.compare_eq_eq.mp same⟩
    next => exact Or.inl (of_decide_eq_true matched)
  next => exact Or.inl (of_decide_eq_true matched)

def children (body : MeaningBody) : List Nat :=
  body.references.toList.map Ref.index

def project (artifact : Artifact) (request : Request) (pairs : Array Pair)
    (pair : Pair) : Option (Meaning × Meaning × List Pair) := do
  let actual ← artifact.meanings[pair.actual]?
  let required ← request.meanings[pair.requested]?
  let ps ← pair.children.toList.mapM (fun i => pairs[i]?)
  return (actual,required,ps)

def aligned (artifact : Artifact) (request : Request) (pairs : Array Pair) (pair : Pair)
    (sparsePhases : Bool := false) : Bool :=
  match project artifact request pairs pair with
  | none => false
  | some (actual,required,ps) =>
    actual.interface == required.interface && shapeMatches sparsePhases actual.body required.body &&
      children actual.body == ps.map Pair.actual && children required.body == ps.map Pair.requested

def root (artifact : Artifact) (request : Request) (pairs : Array Pair) : Bool :=
  (do
    let d ← artifact.definitions[artifact.entry.implementation]?
    let p ← artifact.proofs[artifact.entry.proof]?
    let first : Pair ← pairs[0]?
    return p.implementation == artifact.entry.implementation && decide (p.kind = request.kind) &&
      decide (d.effect = request.effect) && d.interface == request.interface &&
      first.actual == p.meaning && first.requested == request.entry).getD false

def covered (request : Request) (pairs : Array Pair) : Bool :=
  (pairs.foldl (fun seen pair => seen.setIfInBounds pair.requested true)
    (Array.replicate request.meanings.size false)).all id

structure FinitePair where
  actual : Meaning
  required : Meaning
  left : ByteArray
  right : ByteArray
  deriving Repr

def finitePair (artifact : Artifact) (request : Request) (pairs : Array Pair)
    (index : Nat) : Option FinitePair := do
  let pair ← pairs[index]?
  let actual ← artifact.meanings[pair.actual]?
  let required ← request.meanings[pair.requested]?
  match actual.body, required.body with
  | .finite left, .finite right => return ⟨actual,required,left,right⟩
  | _, _ => none

def obligations (artifact : Artifact) (request : Request) (pairs : Array Pair) : List Nat :=
  (List.range pairs.size).filter fun i => (finitePair artifact request pairs i).isSome

/-- Complete equality fields, not type validation or permutation search.
Each basis atom has a constructor tag and at most one numeric parameter.
Port-array lengths are prepaid by `rowCharge` before this outer-array scan;
reading a nested array's length does not traverse its elements. -/
private def equalityFields (side : Side) : Nat := Artifact.sideFields side

/-- `aligned` compares complete headers but does not rerun their quadratic
uniqueness checks. Array equality tests lengths before comparing corresponding
elements. At every nesting level, an actual field bounds one pair of field
visits, including reads of both values. A mismatched requested array length
blocks traversal at that array header. Retain the original upper bound. -/
private def equalityCharge (actual required : Interface) : Nat :=
  min (16 * (actual.charge + required.charge))
    (16 * (equalityFields actual.inputs + equalityFields actual.outputs))

private theorem equalityCharge_le_original (actual required : Interface) :
    equalityCharge actual required ≤ 16 * (actual.charge + required.charge) :=
  Nat.min_le_left _ _

def rowCharge (artifact : Artifact) (request : Request) (limit used : Nat) (pair : Pair) : Except Error Nat := do
  let some a := artifact.meanings[pair.actual]? | throw .contract
  let some r := request.meanings[pair.requested]? | throw .contract
  let initial := used + 32 + 8 * (pair.children.size + a.body.charge + r.body.charge +
    a.interface.scan + r.interface.scan)
  if initial > limit then throw .limit
  let total := initial + equalityCharge a.interface r.interface
  if total > limit then throw .limit
  return total

structure Pending where
  visits : Nat
  requests : List Nat
  deriving Repr

/-- Structural work shares the artifact's remaining allowance. Shape matching
does not compare finite bytes or authorize their asserted matrix equality. -/
def payloadCharge (request : Request) : Except Error Nat :=
  request.meanings.foldlM (fun used m =>
    let next := used + match m.body with | .finite bytes => bytes.size | _ => 0
    if next > Limits.maxPayloadBytes then .error Error.limit else .ok next) 0

def inspect (artifact : Artifact) (request : Request) (pairs : Array Pair)
    (order : Array Nat) (remaining : Nat) (sparsePhases : Bool := false) : Except Error Pending :=
  if remaining > Limits.maxVisits || pairs.isEmpty || pairs.size > Limits.maxNodes ||
      request.meanings.isEmpty || request.meanings.size > Limits.maxNodes then .error .limit else
  let initial := 16 * (pairs.size + request.meanings.size + request.interface.scan)
  if initial > remaining then .error .limit else
  let initial := initial + 16 * request.interface.charge
  if initial > remaining then .error .limit else
  match payloadCharge request with
  | .error error => .error error
  | .ok payload =>
    match pairs.foldlM (rowCharge artifact request remaining) initial with
    | .error error => .error error
    | .ok used =>
      if used > remaining then .error .limit else
      let nodes := pairs.map (fun pair => pair.children.toList)
      match Graph.checkWithBudget nodes [0] order (remaining-used) with
      | .error e => .error (match e.kind with | .limit => Error.limit | .invalidIr => Error.invalidIr)
      | .ok schedule =>
        let total := used + schedule.stats.visits
        if total > remaining || payload > Limits.maxPayloadBytes then .error .limit else
        if !root artifact request pairs || !covered request pairs ||
            !(pairs.all fun pair => aligned artifact request pairs pair sparsePhases) then .error .contract else
        .ok ⟨total,obligations artifact request pairs⟩

theorem aligned_agreement (artifact : Artifact) (request : Request) (pairs : Array Pair)
    (pair : Pair) (sparsePhases : Bool) (accepted : aligned artifact request pairs pair sparsePhases = true) :
    ∃ actual required ps, project artifact request pairs pair = some (actual,required,ps) ∧
      actual.interface = required.interface ∧ ShapeAgreement sparsePhases actual.body required.body ∧
      children actual.body = ps.map Pair.actual ∧ children required.body = ps.map Pair.requested := by
  unfold aligned at accepted
  split at accepted
  next absent => contradiction
  next actual required ps found =>
    simp only [Bool.and_eq_true,beq_iff_eq] at accepted
    exact ⟨actual,required,ps,found,accepted.1.1.1,
      shapeMatches_sound _ _ _ accepted.1.1.2,accepted.1.2,accepted.2⟩

theorem aligned_conditions (artifact : Artifact) (request : Request) (pairs : Array Pair)
    (pair : Pair) (accepted : aligned artifact request pairs pair = true) :
    ∃ actual required ps, project artifact request pairs pair = some (actual,required,ps) ∧
      actual.interface = required.interface ∧ shape actual.body = shape required.body ∧
      children actual.body = ps.map Pair.actual ∧ children required.body = ps.map Pair.requested := by
  obtain ⟨actual,required,ps,found,header,shape,left,right⟩ :=
    aligned_agreement artifact request pairs pair false accepted
  rcases shape with same | ⟨_,_,_,_,disabled,_,_,_⟩
  · exact ⟨actual,required,ps,found,header,same,left,right⟩
  · cases disabled

theorem inspect_conditions (artifact : Artifact) (request : Request) (pairs : Array Pair)
    (order : Array Nat) (remaining : Nat) (pending : Pending)
    {sparsePhases : Bool}
    (accepted : inspect artifact request pairs order remaining sparsePhases = .ok pending) :
    pending.visits ≤ remaining ∧ pending.requests = obligations artifact request pairs ∧
      root artifact request pairs = true ∧ covered request pairs = true ∧
      ∀ pair ∈ pairs.toList, aligned artifact request pairs pair sparsePhases = true := by
  unfold inspect at accepted
  split at accepted
  next exceeded => simp at accepted
  next bounded =>
    try dsimp only at accepted
    split at accepted
    next exceeded => simp at accepted
    next scanned =>
      try dsimp only at accepted
      split at accepted
      next exceeded => simp at accepted
      next header =>
        split at accepted
        next error failed => simp at accepted
        next payload hp =>
          try simp only [bind,Except.bind] at accepted
          split at accepted
          next error failed => simp at accepted
          next used hu =>
            try simp only [bind,Except.bind] at accepted
            split at accepted
            next exceeded => simp at accepted
            next charged =>
              split at accepted
              next error failed => cases error.kind <;> simp at accepted
              next schedule hs =>
                try simp only [bind,Except.bind] at accepted
                split at accepted
                next exceeded => simp at accepted
                next total =>
                  split at accepted
                  next rejected => simp at accepted
                  next valid =>
                    cases Except.ok.inj accepted
                    have all : root artifact request pairs = true ∧ covered request pairs = true ∧
                        (pairs.all fun pair => aligned artifact request pairs pair sparsePhases) = true := by
                      simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at valid
                      exact ⟨valid.1.1,valid.1.2,valid.2⟩
                    refine ⟨?_,rfl,all.1,all.2.1,?_⟩
                    · simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at total
                      exact Nat.le_of_not_gt total.1
                    · simpa only [← Array.all_toList,List.all_eq_true] using all.2.2

structure Checked where
  artifact : Conditional.Pending
  binding : Pending
  deriving Repr

def checkAll (artifact : Artifact) (order : Array Nat) (request : Request)
    (pairs : Array Pair) (pairOrder : Array Nat) (sparsePhases : Bool := false) : Except Failure Checked := do
  let pending ← Conditional.checkAll artifact order (requestBudget := true)
  let binding ← match inspect artifact request pairs pairOrder (Limits.maxVisits-pending.state.visits) sparsePhases with
    | .error kind => .error ⟨kind,none⟩
    | .ok binding => .ok binding
  return ⟨pending,binding⟩

theorem checkAll_conditions (artifact : Artifact) (order : Array Nat) (request : Request)
    (pairs : Array Pair) (pairOrder : Array Nat) (checked : Checked)
    {sparsePhases : Bool}
    (accepted : checkAll artifact order request pairs pairOrder sparsePhases = .ok checked) :
    Conditional.checkAll artifact order (requestBudget := true) = .ok checked.artifact ∧
      inspect artifact request pairs pairOrder (2000000-checked.artifact.state.visits) sparsePhases = .ok checked.binding := by
  unfold checkAll at accepted
  cases ha : Conditional.checkAll artifact order (requestBudget := true) with
  | error e => simp [ha,bind,Except.bind] at accepted
  | ok pending =>
    simp only [ha,bind,Except.bind] at accepted
    cases hb : inspect artifact request pairs pairOrder (2000000-pending.state.visits) sparsePhases with
    | error e => simp [hb] at accepted
    | ok binding =>
      have same : (⟨pending,binding⟩ : Checked) = checked := by simpa [hb,pure,Except.pure] using accepted
      subst checked
      exact ⟨rfl,hb⟩

end QleisliKernel.Hierarchical.Root
