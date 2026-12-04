import QleisliKernel.Hierarchical.Artifact

/-! Match a complete routed gate word to the positive Fourier staircase.
The word uses coordinates of the original register before final reversal.
A Hadamard label requires an independently checked phase-fixed leaf.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.Hierarchical.FourierWord
open Artifact

inductive Event where
  | hadamard (axis : Nat)
  | controlledPhase (first second numerator exponent : Nat)
  deriving BEq, Repr

/-- The two axes of a controlled phase have symmetric roles in its diagonal
action. Dyadic literals are compared as exact turns. -/
def SameAction : Event → Event → Prop
  | .hadamard axis, .hadamard wanted => axis = wanted
  | .controlledPhase a b j k, .controlledPhase c d u v =>
    ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧ j * 2^v = u * 2^k
  | _, _ => False

private def sameGate : Event → Event → Bool
  | .hadamard axis, .hadamard wanted => axis == wanted
  | .controlledPhase a b j k, .controlledPhase c d u v =>
    ((a == c && b == d) || (a == d && b == c)) &&
      (RInfScalar.phaseOrder ⟨j,k⟩ ⟨u,v⟩ == .eq)
  | _, _ => false

private theorem sameGate_sound (actual required : Event)
    (matched : sameGate actual required = true) : SameAction actual required := by
  cases actual <;> cases required
  · exact beq_iff_eq.mp matched
  · contradiction
  · contradiction
  · simp only [sameGate,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at matched
    exact ⟨matched.1,Nat.compare_eq_eq.mp ((RInfScalar.phase_order_exact _ _).symm.trans matched.2)⟩

/-- A controlled phase can pass another diagonal gate, or a Hadamard on
a separate axis. A Hadamard on either of its axes is an ordering barrier. -/
def independent : Event → Event → Bool
  | .hadamard a, .hadamard b => a != b
  | .hadamard axis, .controlledPhase a b _ _
  | .controlledPhase a b _ _, .hadamard axis => axis != a && axis != b
  | .controlledPhase .., .controlledPhase .. => true

private def peelStep (required actual : Event) (tail : List Event × Option (List Event)) :
    List Event × Option (List Event) :=
  (actual :: tail.1,
    if sameGate actual required then some tail.1
    else if independent actual required then tail.2.map (actual :: ·)
    else none)

private def peel (required : Event) (actual : List Event) : Option (List Event) :=
  (actual.foldr (peelStep required) ([],none)).2

private theorem peel_suffix (required : Event) (actual : List Event) :
    (actual.foldr (peelStep required) ([],none)).1 = actual := by
  induction actual with
  | nil => rfl
  | cons first rest ih => simp [peelStep,ih]

private theorem peel_cons (required actual : Event) (rest : List Event) :
    peel required (actual :: rest) =
      if sameGate actual required then some rest
      else if independent actual required then (peel required rest).map (actual :: ·)
      else none := by
  simp [peel,peelStep,peel_suffix]

private def compareWords (actual required : List Event) : Bool :=
  (required.foldr (fun gate compareTail candidate =>
    match peel gate candidate with
    | none => false
    | some tail => compareTail tail) List.isEmpty) actual

/-- The independent positive word before reversal, in original
little-endian coordinates. -/
def staircase (width : Nat) : List Event :=
  (List.range width).reverse.flatMap fun high =>
    .hadamard high :: (List.range high).map (fun low =>
      .controlledPhase low high 1 (high - low + 1))

private def bounded (width : Nat) : Event → Bool
  | .hadamard axis => axis < width
  | .controlledPhase first second j k =>
    first < width && second < width && first != second && angleValid j k

def work (length : Nat) : Nat := 32 + 8 * (1 + length)^2

/-- Charge the complete search and gate comparisons before forming the
expected word or traversing the supplied array. Each match can traverse the
entire remaining word and the event count is at most 36. -/
def check (width : Nat) (actual : Array Event) (remaining : Nat) : Except Error Nat :=
  if width = 0 || width > 8 || remaining > Limits.maxVisits then .error .limit else
  if actual.size != width * (width + 1) / 2 then .error .contract else
  if work actual.size > remaining then .error .limit else
  if actual.all (bounded width) && compareWords actual.toList (staircase width) then
    .ok (work actual.size)
  else .error .contract

private theorem peel_sound {State : Type} (act : State → Event → State)
    (substitute : ∀ a b, SameAction a b → ∀ s, act s a = act s b)
    (commute : ∀ a b, independent a b = true → ∀ s,
      act (act s a) b = act (act s b) a)
    (required : Event) (actual tail : List Event)
    (found : peel required actual = some tail) (start : State) :
    actual.foldl act start = tail.foldl act (act start required) := by
  induction actual generalizing tail start with
  | nil => cases found
  | cons first rest ih =>
    by_cases same : sameGate first required = true
    · have h : rest = tail := by simpa [peel_cons,same] using found
      subst tail
      simp only [List.foldl_cons,substitute first required (sameGate_sound _ _ same) start]
    · by_cases crosses : independent first required = true
      · cases next : peel required rest with
        | none => simp [peel_cons,same,crosses,next] at found
        | some kept =>
          have h : first :: kept = tail := by simpa [peel_cons,same,crosses,next] using found
          subst tail
          simp only [List.foldl_cons]
          rw [ih kept next (act start first),commute first required crosses start]
      · simp [peel_cons,same,crosses] at found

private theorem compareWords_sound {State : Type} (act : State → Event → State)
    (substitute : ∀ a b, SameAction a b → ∀ s, act s a = act s b)
    (commute : ∀ a b, independent a b = true → ∀ s,
      act (act s a) b = act (act s b) a)
    (actual required : List Event) (matched : compareWords actual required = true)
    (start : State) : actual.foldl act start = required.foldl act start := by
  induction required generalizing actual start with
  | nil => cases actual <;> simp [compareWords] at matched ⊢
  | cons first rest ih =>
    cases found : peel first actual with
    | none => simp [compareWords,found] at matched
    | some tail =>
      exact (peel_sound act substitute commute first actual tail found start).trans
        (ih tail (by simpa [compareWords,found] using matched) (act start first))

/-- Every successful check preserves the complete action in any interpretation
of these same events with exact phase equality and the stated commutations. -/
theorem check_action {State : Type} (act : State → Event → State)
    (substitute : ∀ a b, SameAction a b → ∀ s, act s a = act s b)
    (commute : ∀ a b, independent a b = true → ∀ s,
      act (act s a) b = act (act s b) a)
    (width : Nat) (actual : Array Event) (remaining used : Nat)
    (accepted : check width actual remaining = .ok used) (start : State) :
    used = work actual.size ∧ used ≤ remaining ∧
      actual.toList.foldl act start = (staircase width).foldl act start := by
  unfold check at accepted
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  split at accepted
  next over => contradiction
  next within =>
    split at accepted
    next matched =>
      cases accepted
      simp only [Bool.and_eq_true] at matched
      exact ⟨rfl,by simpa using within,
        compareWords_sound act substitute commute _ _ matched.2 start⟩
    next refused => contradiction

end QleisliKernel.Hierarchical.FourierWord
