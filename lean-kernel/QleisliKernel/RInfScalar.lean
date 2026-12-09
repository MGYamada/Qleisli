import Init.Omega

/-! Bounded sparse exact scalar arithmetic and transport.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.RInfScalar

inductive Error where
  | invalidWire | capacity
  deriving BEq, Repr

private def wireVersion := "rinfty-sparse-v1"
def maxExponent : Nat := 1000000
def maxTerms := 4096
def maxProductPairs := 1000000
def maxNormalizeTerms := 1000000
private def maxWireBytes := 256 * 1024
private def signedLimit : Int := 2 ^ 63
private def unsignedLimit : Nat := 2 ^ 64

-- BEGIN QPTL RInfScalar mirror
structure Phase where
  numerator : Nat
  exponent : Nat
  deriving BEq, Repr

structure Coefficient where
  numerator : Int
  exponent : Nat
  deriving BEq, Repr

structure Term where
  phase : Phase
  coefficient : Coefficient
  deriving BEq, Repr

def phaseOrder (a b : Phase) : Ordering :=
  if a.numerator == 0 || b.numerator == 0 then compare a.numerator b.numerator
  else
    let left := (Int.ofNat a.numerator.log2) - a.exponent
    let right := (Int.ofNat b.numerator.log2) - b.exponent
    match compare left right with
    | .eq =>
      let exponent := max a.exponent b.exponent
      compare (a.numerator <<< (exponent - a.exponent)) (b.numerator <<< (exponent - b.exponent))
    | order => order

/-- Reversing the operands reverses the exact phase order. -/
theorem phaseOrder_swap (a b : Phase) : (phaseOrder a b).swap = phaseOrder b a := by
  unfold phaseOrder
  rw [Bool.or_comm (b.numerator == 0) (a.numerator == 0)]
  split
  · exact Nat.compare_swap _ _
  · let left := (Int.ofNat a.numerator.log2) - a.exponent
    let right := (Int.ofNat b.numerator.log2) - b.exponent
    let aligned (x y : Phase) :=
      let exponent := max x.exponent y.exponent
      compare (x.numerator <<< (exponent - x.exponent)) (y.numerator <<< (exponent - y.exponent))
    change (match compare left right with | .eq => aligned a b | order => order).swap =
      match compare right left with | .eq => aligned b a | order => order
    rw [← Int.compare_swap left right]
    cases compare left right with
    | lt => rfl
    | gt => rfl
    | eq =>
      dsimp only [aligned]
      rw [Nat.max_comm b.exponent a.exponent]
      exact Nat.compare_swap _ _

def Phase.valid (phase : Phase) : Bool :=
  if phase.numerator == 0 then phase.exponent == 0
  else phase.numerator % 2 == 1 && phase.numerator.log2 + 1 < phase.exponent

/-- The validation rule checks the exact open half-turn interval for nonzero keys. -/
theorem Phase.valid_iff (phase : Phase) :
    phase.valid = true ↔
      if phase.numerator = 0 then phase.exponent = 0
      else phase.numerator % 2 = 1 ∧ phase.numerator < 2 ^ (phase.exponent - 1) := by
  by_cases zero : phase.numerator = 0
  · simp [Phase.valid, zero]
  · have log : phase.numerator.log2 + 1 < phase.exponent ↔
        phase.numerator.log2 < phase.exponent - 1 := by omega
    simp [Phase.valid, zero, log, Nat.log2_lt zero]

private theorem Phase.valid_nonzero_exponent (phase : Phase) (valid : phase.valid = true)
    (nonzero : phase.numerator ≠ 0) : 2 ≤ phase.exponent := by
  have half := ((Phase.valid_iff phase).1 valid)
  simp only [nonzero, ite_false] at half
  have log := (Nat.log2_lt nonzero).2 half.2
  omega

/-- The numerator of a phase over the common denominator `2 ^ (level + 1)`. -/
def Phase.numeratorAtLevel (phase : Phase) (level : Nat) : Nat :=
  phase.numerator * 2 ^ (level + 1 - phase.exponent)

/-- Changing the denominator preserves the exact dyadic coordinate. -/
theorem Phase.numeratorAtLevel_value (phase : Phase) (level : Nat) (fits : phase.exponent ≤ level + 1) :
    phase.numeratorAtLevel level * 2 ^ phase.exponent = phase.numerator * 2 ^ (level + 1) := by
  rw [Phase.numeratorAtLevel, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel fits]

/-- Rescaling a canonical phase keeps its numerator strictly below the half turn. -/
theorem Phase.numeratorAtLevel_lt (phase : Phase) (level : Nat)
    (valid : phase.valid = true) (fits : phase.exponent ≤ level + 1) :
    phase.numeratorAtLevel level < 2 ^ level := by
  unfold Phase.numeratorAtLevel
  by_cases zero : phase.numerator = 0
  · simp [zero, Nat.two_pow_pos]
  have half := (Phase.valid_iff phase).1 valid
  simp only [zero, ite_false] at half
  have positive := Phase.valid_nonzero_exponent phase valid zero
  have indices : phase.exponent - 1 + (level + 1 - phase.exponent) = level := by omega
  calc
    _ < 2 ^ (phase.exponent - 1) * 2 ^ (level + 1 - phase.exponent) :=
      Nat.mul_lt_mul_of_pos_right half.2 (Nat.two_pow_pos _)
    _ = _ := by rw [← Nat.pow_add, indices]

/-- Any finite set of canonical phases fits in a common finite-level basis. -/
theorem Phase.exists_common_level (phases : List Phase)
    (valid : ∀ phase ∈ phases, phase.valid = true) :
    ∃ level : Nat, ∀ phase ∈ phases,
      phase.exponent ≤ level + 1 ∧ phase.numeratorAtLevel level < 2 ^ level := by
  have bounded : ∃ level : Nat, ∀ phase ∈ phases, phase.exponent ≤ level + 1 := by
    clear valid
    induction phases with
    | nil => exact ⟨0, by simp⟩
    | cons head rest ih =>
      obtain ⟨tailLevel, tailBound⟩ := ih
      refine ⟨max head.exponent tailLevel, fun phase found => ?_⟩
      rcases List.mem_cons.mp found with equal | member
      · subst phase
        exact Nat.le_succ_of_le (Nat.le_max_left _ _)
      · exact Nat.le_trans (tailBound phase member) (Nat.succ_le_succ (Nat.le_max_right _ _))
  obtain ⟨level, fits⟩ := bounded
  exact ⟨level, fun phase member => ⟨fits phase member,
    Phase.numeratorAtLevel_lt phase level (valid phase member) (fits phase member)⟩⟩

def Coefficient.valid (coefficient : Coefficient) : Bool :=
  coefficient.numerator != 0 && (coefficient.exponent == 0 || coefficient.numerator % 2 != 0)

/-- Canonical dyadic coefficients use exponent zero for integers and odd numerators otherwise. -/
def Coefficient.Canonical (value : Coefficient) : Prop :=
  value.exponent = 0 ∨ value.numerator % 2 ≠ 0

/-- Equality of dyadic values by cross multiplication of their positive denominators. -/
def Coefficient.SameValue (left right : Coefficient) : Prop :=
  left.numerator * (2 : Int) ^ right.exponent =
    right.numerator * (2 : Int) ^ left.exponent

theorem Coefficient.valid_parts (value : Coefficient) (valid : value.valid = true) :
    value.numerator ≠ 0 ∧ value.Canonical := by
  simpa [Coefficient.valid, Coefficient.Canonical] using valid

private theorem Coefficient.same_value_align {left right : Coefficient}
    (ordered : right.exponent ≤ left.exponent) (same : left.SameValue right) :
    left.numerator = right.numerator * (2 : Int) ^ (left.exponent - right.exponent) := by
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.pow_pos (by decide : 0 < (2 : Int))))
  calc
    left.numerator * (2 : Int) ^ right.exponent = right.numerator * (2 : Int) ^ left.exponent := same
    _ = right.numerator * (2 : Int) ^ (left.exponent - right.exponent) *
        (2 : Int) ^ right.exponent := by
      rw [Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel ordered]

private theorem Coefficient.canonical_exp_le {left right : Coefficient}
    (canonical : left.Canonical) (same : left.SameValue right) :
    left.exponent ≤ right.exponent := by
  by_cases ordered : left.exponent ≤ right.exponent
  · exact ordered
  exfalso
  have greater : right.exponent < left.exponent := Nat.lt_of_not_ge ordered
  have aligned := Coefficient.same_value_align (Nat.le_of_lt greater) same
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt greater))
  have even : left.numerator % 2 = 0 := by
    rw [aligned, hk, Int.pow_succ, ← Int.mul_assoc, Int.mul_emod_left]
  rcases canonical with integer | odd
  · omega
  · exact odd even

theorem Coefficient.canonical_eq_iff_same_value (left right : Coefficient)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical) :
    left = right ↔ left.SameValue right := by
  constructor
  · rintro rfl
    rfl
  · intro same
    have exponents := Nat.le_antisymm (Coefficient.canonical_exp_le leftCanonical same)
      (Coefficient.canonical_exp_le rightCanonical (Eq.symm same))
    have numerators := Coefficient.same_value_align (Nat.le_of_eq exponents.symm) same
    have numEq : left.numerator = right.numerator := by simpa [exponents] using numerators
    cases left
    cases right
    congr

private def Phase.zero : Phase := ⟨0, 0⟩

structure Scalar where
  private mk ::
  terms : List Term
  deriving BEq, Repr

def zero : Scalar := ⟨[]⟩

private def phaseTerm (phase : Phase) (negative : Bool) : Scalar :=
  ⟨[⟨phase, ⟨if negative then -1 else 1, 0⟩⟩]⟩

def one : Scalar := phaseTerm .zero false

theorem one_terms : one.terms = [⟨⟨0, 0⟩, ⟨1, 0⟩⟩] := rfl

/-- A stored list of valid nonzero terms in strictly increasing phase order. -/
structure Scalar.Canonical (scalar : Scalar) : Prop where
  validTerms : ∀ term ∈ scalar.terms, term.phase.valid = true ∧ term.coefficient.valid = true
  increasing : scalar.terms.Pairwise (fun left right => phaseOrder left.phase right.phase = .lt)

theorem zero_canonical : zero.Canonical :=
  ⟨by simp [zero], by simp [zero]⟩

theorem one_canonical : one.Canonical := by
  constructor
  · rw [one_terms]
    intro term member
    have same := List.mem_singleton.mp member
    subst term
    decide
  · simp [one_terms]
-- END QPTL RInfScalar mirror

/-- A canonical term list is realized by the production scalar type. -/
theorem Scalar.exists_canonical_terms (terms : List Term)
    (valid : ∀ term ∈ terms, term.phase.valid = true ∧ term.coefficient.valid = true)
    (ordered : terms.Pairwise (fun left right => phaseOrder left.phase right.phase = .lt)) :
    ∃ scalar : Scalar, scalar.terms = terms ∧ scalar.Canonical :=
  ⟨⟨terms⟩, rfl, ⟨valid, ordered⟩⟩

/-- Stored terms determine the production scalar exactly. -/
theorem Scalar.eq_of_terms_eq {left right : Scalar} (same : left.terms = right.terms) : left = right := by
  cases left
  cases right
  cases same
  rfl

private def coefficientFits (n : Int) : Bool := -signedLimit ≤ n && n < signedLimit

private theorem log2_mul_pow_two {numerator : Nat} (nonzero : numerator ≠ 0) (shift : Nat) :
    (numerator * 2 ^ shift).log2 = numerator.log2 + shift := by
  induction shift with
  | zero => simp
  | succ shift ih =>
    have shifted : numerator * 2 ^ shift ≠ 0 :=
      Nat.mul_ne_zero nonzero (Nat.ne_of_gt (Nat.two_pow_pos _))
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (numerator * 2 ^ shift),
      Nat.log2_two_mul shifted, ih, Nat.add_assoc]

private theorem log2_lt_implies_lt {left right : Nat} (leftNonzero : left ≠ 0)
    (rightNonzero : right ≠ 0) (leading : left.log2 < right.log2) : left < right :=
  Nat.lt_of_lt_of_le ((Nat.log2_lt leftNonzero).1 leading) (Nat.log2_self_le rightNonzero)

private theorem phase_order_aligned (left right : Phase) :
    let exponent := max left.exponent right.exponent
    phaseOrder left right =
      compare (left.numerator * 2 ^ (exponent - left.exponent))
        (right.numerator * 2 ^ (exponent - right.exponent)) := by
  let e := max left.exponent right.exponent
  let a := left.numerator * 2 ^ (e - left.exponent)
  let b := right.numerator * 2 ^ (e - right.exponent)
  change phaseOrder left right = compare a b
  have scaled_nonzero (phase : Phase) (n : phase.numerator ≠ 0) :
      phase.numerator * 2 ^ (e - phase.exponent) ≠ 0 :=
    Nat.mul_ne_zero n (Nat.ne_of_gt (Nat.two_pow_pos _))
  by_cases leftZero : left.numerator = 0
  · by_cases rightZero : right.numerator = 0
    · simp [phaseOrder, a, b, leftZero, rightZero]
    · have bPos : 0 < b := Nat.pos_of_ne_zero (scaled_nonzero _ rightZero)
      simp [phaseOrder, a, leftZero, Nat.compare_eq_lt.2 bPos,
        Nat.compare_eq_lt.2 (Nat.pos_of_ne_zero rightZero)]
  by_cases rightZero : right.numerator = 0
  · have aPos : 0 < a := Nat.pos_of_ne_zero (scaled_nonzero _ leftZero)
    simp [phaseOrder, b, rightZero, Nat.compare_eq_gt.2 aPos,
      Nat.compare_eq_gt.2 (Nat.pos_of_ne_zero leftZero)]
  unfold phaseOrder
  simp only [leftZero, rightZero, beq_iff_eq, Bool.or_eq_true, false_or, ite_false]
  let leftLeading : Int := Int.ofNat left.numerator.log2 - Int.ofNat left.exponent
  let rightLeading : Int := Int.ofNat right.numerator.log2 - Int.ofNat right.exponent
  change (match compare leftLeading rightLeading with
    | .eq => compare (left.numerator <<< (e - left.exponent)) (right.numerator <<< (e - right.exponent))
    | order => order) = compare a b
  have leftLog : (a.log2 : Int) = leftLeading + Int.ofNat e := by
    dsimp [a, leftLeading]
    rw [log2_mul_pow_two leftZero]
    have le : left.exponent ≤ e := Nat.le_max_left _ _
    omega
  have rightLog : (b.log2 : Int) = rightLeading + Int.ofNat e := by
    dsimp [b, rightLeading]
    rw [log2_mul_pow_two rightZero]
    have le : right.exponent ≤ e := Nat.le_max_right _ _
    omega
  cases order : compare leftLeading rightLeading with
  | eq => simp [a, b, Nat.shiftLeft_eq]
  | lt =>
    have leads := Int.compare_eq_lt.1 order
    have log : a.log2 < b.log2 := Int.ofNat_lt.mp (by
      rw [leftLog, rightLog]
      exact Int.add_lt_add_right leads _)
    exact (Nat.compare_eq_lt.2 (log2_lt_implies_lt
      (left := a) (right := b) (scaled_nonzero _ leftZero) (scaled_nonzero _ rightZero) log)).symm
  | gt =>
    have leads := Int.compare_eq_gt.1 order
    have log : b.log2 < a.log2 := Int.ofNat_lt.mp (by
      rw [rightLog, leftLog]
      exact Int.add_lt_add_right leads _)
    exact (Nat.compare_eq_gt.2 (log2_lt_implies_lt
      (left := b) (right := a) (scaled_nonzero _ rightZero) (scaled_nonzero _ leftZero) log)).symm

/-- The leading-position comparator orders exact dyadic phase values. -/
theorem phase_order_exact (left right : Phase) :
    phaseOrder left right =
      compare (left.numerator * 2 ^ right.exponent) (right.numerator * 2 ^ left.exponent) := by
  rw [phase_order_aligned]
  let e := max left.exponent right.exponent
  let factor := min left.exponent right.exponent
  have leftSplit : e - left.exponent + factor = right.exponent := by dsimp [e, factor]; omega
  have rightSplit : e - right.exponent + factor = left.exponent := by dsimp [e, factor]; omega
  change compare (left.numerator * 2 ^ (e - left.exponent))
    (right.numerator * 2 ^ (e - right.exponent)) = _
  have scaleLeft : left.numerator * 2 ^ right.exponent =
      left.numerator * 2 ^ (e - left.exponent) * 2 ^ factor := by
    rw [Nat.mul_assoc, ← Nat.pow_add, leftSplit]
  have scaleRight : right.numerator * 2 ^ left.exponent =
      right.numerator * 2 ^ (e - right.exponent) * 2 ^ factor := by
    rw [Nat.mul_assoc, ← Nat.pow_add, rightSplit]
  rw [scaleLeft, scaleRight]
  simp [Nat.compare_eq_ite_lt, Nat.mul_lt_mul_right (Nat.two_pow_pos factor)]

/-- Phase order agrees with the natural order at every common level. -/
theorem phaseOrder_numeratorAtLevel (left right : Phase) (level : Nat)
    (leftFits : left.exponent ≤ level + 1) (rightFits : right.exponent ≤ level + 1) :
    phaseOrder left right = compare (left.numeratorAtLevel level) (right.numeratorAtLevel level) := by
  let exponent := max left.exponent right.exponent
  have within : exponent ≤ level + 1 := Nat.max_le.mpr ⟨leftFits, rightFits⟩
  have scaled (phase : Phase) (fits : phase.exponent ≤ exponent) :
      phase.numeratorAtLevel level =
        (phase.numerator * 2 ^ (exponent - phase.exponent)) * 2 ^ (level + 1 - exponent) := by
    rw [Phase.numeratorAtLevel, Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    omega
  rw [phase_order_aligned, scaled left (Nat.le_max_left _ _), scaled right (Nat.le_max_right _ _)]
  simp [exponent, Nat.compare_eq_ite_lt, Nat.mul_lt_mul_right (Nat.two_pow_pos _)]

private def normalize (fuel : Nat) (numerator : Int) (exponent : Nat) : Coefficient :=
  Nat.rec (motive := fun _ => Int → Nat → Coefficient) (fun n e => ⟨n, e⟩)
    (fun _ next n e =>
      if n = 0 then ⟨0, 0⟩
      else if e = 0 then ⟨n, 0⟩
      else if n % 2 = 0 then next (n / 2) (e - 1)
      else ⟨n, e⟩) fuel numerator exponent

theorem phase_zero_coordinates : Phase.zero = ⟨0, 0⟩ := rfl

/-- Store a half-turn remainder and preserve the quotient's sign bit. -/
def phaseFromRemainder (remainder exponent : Nat) (negative : Bool) : Except Error (Phase × Bool) :=
  if remainder ≥ unsignedLimit then .error .capacity
  else .ok (if remainder = 0 then Phase.zero else ⟨remainder, exponent⟩, negative)

/-- Reduce an already normalized signed dyadic coordinate to the phase basis. -/
def phaseReductionSpec (numerator : Int) (exponent : Nat) : Except Error (Phase × Bool) :=
  if exponent = 0 then .ok (.zero, false)
  else if exponent > maxExponent then .error .capacity
  else if exponent ≤ 128 then
    let half := (2 : Int) ^ (exponent - 1)
    phaseFromRemainder (numerator % half).toNat exponent ((numerator / half) % 2 != 0)
  else if numerator < 0 then .error .capacity
  else phaseFromRemainder numerator.toNat exponent false

private def Phase.reduceSigned (numerator : Int) (exponent : Nat) : Except Error (Phase × Bool) :=
  if numerator < -((2 : Int) ^ 127) ∨ (2 : Int) ^ 127 ≤ numerator then .error .capacity
  else if numerator = 0 then .ok (.zero, false)
  else
    let reduced := normalize 128 numerator exponent
    phaseReductionSpec reduced.numerator reduced.exponent

/-- The production reduction used by signed phase construction and conjugation. -/
def phaseReductionReference := Phase.reduceSigned

theorem phaseReductionReference_zero (exponent : Nat) :
    phaseReductionReference 0 exponent = .ok (⟨0, 0⟩, false) := by
  rfl

/-- Combine two phase keys by aligning their dyadic exponents and reducing their sum. -/
def phaseProductReference (left right : Phase) : Except Error (Phase × Bool) :=
  if left.numerator = 0 then .ok (right, false)
  else if right.numerator = 0 then .ok (left, false)
  else
    let exponent := max left.exponent right.exponent
    let leftShift := exponent - left.exponent
    let rightShift := exponent - right.exponent
    if leftShift > 63 ∨ rightShift > 63 then .error .capacity
    else
      let numerator := (left.numerator <<< leftShift) + (right.numerator <<< rightShift)
      if numerator < 2 ^ 127 then
        phaseReductionReference (Int.ofNat numerator) exponent
      else if exponent ≤ 128 then
        -- The signed representative differs by an integral number of turns.
        phaseReductionReference (Int.ofNat numerator - (2 : Int) ^ 128) exponent
      else .error .capacity

private theorem normalize_zero (n : Int) (e : Nat) : normalize 0 n e = ⟨n, e⟩ := rfl

private theorem normalize_succ (fuel : Nat) (n : Int) (e : Nat) :
    normalize (fuel + 1) n e =
      (if n = 0 then ⟨0, 0⟩
       else if e = 0 then ⟨n, 0⟩
       else if n % 2 = 0 then normalize fuel (n / 2) (e - 1)
       else ⟨n, e⟩) := rfl

/-- Scaling the normalized numerator to the original dyadic denominator recovers the input. -/
private theorem normalize_value (fuel : Nat) (numerator : Int) (exponent : Nat) :
    ∃ shift : Nat, (normalize fuel numerator exponent).exponent + shift = exponent ∧
      (normalize fuel numerator exponent).numerator * (2 : Int) ^ shift = numerator := by
  induction fuel generalizing numerator exponent with
  | zero => exact ⟨0, rfl, by simp [normalize_zero]⟩
  | succ fuel ih =>
    by_cases zero : numerator = 0
    · subst numerator
      exact ⟨exponent, by simp [normalize_succ], by simp [normalize_succ]⟩
    by_cases integer : exponent = 0
    · exact ⟨0, by simp [normalize_succ, zero, integer], by simp [normalize_succ, zero, integer]⟩
    by_cases even : numerator % 2 = 0
    · obtain ⟨shift, hexponent, hvalue⟩ := ih (numerator / 2) (exponent - 1)
      refine ⟨shift + 1, ?_, ?_⟩
      · simp only [normalize_succ, zero, integer, even, ite_false, ite_true]
        omega
      · simp only [normalize_succ, zero, integer, even, ite_false, ite_true, Int.pow_succ,
          ← Int.mul_assoc, hvalue]
        omega
    · exact ⟨0, by simp [normalize_succ, zero, integer, even],
        by simp [normalize_succ, zero, integer, even]⟩

/-- The input to successful phase reduction has the same value as the normalized dyadic fraction. -/
theorem phaseReductionReference_normalized (numerator : Int) (exponent : Nat)
    (phase : Phase) (negative : Bool)
    (reduced : phaseReductionReference numerator exponent = .ok (phase, negative)) :
    ∃ value : Coefficient, (∃ shift, value.exponent + shift = exponent ∧
      value.numerator * (2 : Int) ^ shift = numerator) ∧
      phaseReductionSpec value.numerator value.exponent = .ok (phase, negative) := by
  by_cases zero : numerator = 0
  · subst numerator
    exact ⟨⟨0, 0⟩, ⟨exponent, by simp, by simp⟩, by
      rw [phaseReductionReference_zero] at reduced
      exact reduced⟩
  · unfold phaseReductionReference Phase.reduceSigned at reduced
    split at reduced
    · contradiction
    · exact ⟨normalize 128 numerator exponent, normalize_value 128 numerator exponent, reduced⟩

private theorem normalize_nonzero_canonical (fuel : Nat) (numerator : Int) (exponent : Nat)
    (nonzero : numerator ≠ 0) (bound : numerator.natAbs < 2 ^ fuel) :
    (normalize fuel numerator exponent).Canonical := by
  induction fuel generalizing numerator exponent with
  | zero => omega
  | succ fuel ih =>
    by_cases integer : exponent = 0
    · simp [normalize_succ, nonzero, integer, Coefficient.Canonical]
    by_cases even : numerator % 2 = 0
    · simp only [normalize_succ, nonzero, integer, even, ite_false, ite_true]
      apply ih
      · omega
      · rw [Int.natAbs_ediv_of_dvd (Int.dvd_iff_emod_eq_zero.mpr even)]
        change numerator.natAbs / 2 < 2 ^ fuel
        exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using bound)
    · simp [normalize_succ, nonzero, integer, even, Coefficient.Canonical]

private theorem normalize_canonical (fuel : Nat) (numerator : Int) (exponent : Nat)
    (bound : numerator.natAbs < 2 ^ (fuel + 1)) :
    (normalize (fuel + 1) numerator exponent).Canonical := by
  by_cases zero : numerator = 0
  · simp [normalize_succ, zero, Coefficient.Canonical]
  · exact normalize_nonzero_canonical _ _ _ zero bound

private theorem normalize_canonical_of_exponent (fuel : Nat) (numerator : Int) (exponent : Nat)
    (within : exponent ≤ fuel) : (normalize fuel numerator exponent).Canonical := by
  induction fuel generalizing numerator exponent with
  | zero =>
    have integer : exponent = 0 := by omega
    simp [normalize_zero, Coefficient.Canonical, integer]
  | succ fuel ih =>
    by_cases zero : numerator = 0
    · simp [normalize_succ, zero, Coefficient.Canonical]
    by_cases integer : exponent = 0
    · simp [normalize_succ, zero, integer, Coefficient.Canonical]
    by_cases even : numerator % 2 = 0
    · simp only [normalize_succ, zero, integer, even, ite_false, ite_true]
      exact ih _ _ (by omega)
    · simp [normalize_succ, zero, integer, even, Coefficient.Canonical]

private theorem normalize_of_canonical (fuel : Nat) (value : Coefficient)
    (canonical : value.Canonical) :
    normalize fuel value.numerator value.exponent = value := by
  cases value with
  | mk n e =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rcases canonical with integer | odd
      · change e = 0 at integer
        subst e
        by_cases zero : n = 0
        · simp [normalize_succ, zero]
        · simp [normalize_succ, zero]
      · change n % 2 ≠ 0 at odd
        have nonzero : n ≠ 0 := by omega
        by_cases integer : e = 0
        · simp [normalize_succ, nonzero, integer]
        · simp [normalize_succ, nonzero, integer, odd]

private theorem normalize_idempotent (fuel nextFuel : Nat) (numerator : Int) (exponent : Nat)
    (bound : numerator.natAbs < 2 ^ (fuel + 1)) :
    let value := normalize (fuel + 1) numerator exponent
    normalize nextFuel value.numerator value.exponent = value :=
  normalize_of_canonical _ _ (normalize_canonical fuel numerator exponent bound)

private theorem normalize_same_value (fuel : Nat) (numerator : Int) (exponent : Nat) :
    (normalize fuel numerator exponent).SameValue ⟨numerator, exponent⟩ := by
  let value := normalize fuel numerator exponent
  obtain ⟨shift, denominator, scaled⟩ := normalize_value fuel numerator exponent
  change value.exponent + shift = exponent at denominator
  change value.numerator * (2 : Int) ^ shift = numerator at scaled
  change value.numerator * (2 : Int) ^ exponent = numerator * (2 : Int) ^ value.exponent
  calc
    value.numerator * (2 : Int) ^ exponent =
        value.numerator * ((2 : Int) ^ shift * (2 : Int) ^ value.exponent) := by
      rw [← denominator, Int.pow_add, Int.mul_comm ((2 : Int) ^ value.exponent)]
    _ = numerator * (2 : Int) ^ value.exponent := by rw [← Int.mul_assoc, scaled]

/-- Every signed dyadic value has exactly one canonical coefficient pair. -/
private theorem Coefficient.exists_unique_canonical (source : Coefficient) :
    ∃ result : Coefficient, result.Canonical ∧ result.SameValue source ∧
      ∀ other : Coefficient, other.Canonical → other.SameValue source → other = result := by
  let fuel := source.numerator.natAbs.log2
  let result := normalize (fuel + 1) source.numerator source.exponent
  have canonical : result.Canonical := normalize_canonical _ _ _ Nat.lt_log2_self
  have preserved : result.SameValue source := by
    cases source
    exact normalize_same_value _ _ _
  refine ⟨result, canonical, preserved, ?_⟩
  intro other otherCanonical same
  apply (Coefficient.canonical_eq_iff_same_value other result otherCanonical canonical).2
  change other.numerator * (2 : Int) ^ result.exponent =
    result.numerator * (2 : Int) ^ other.exponent
  apply Int.eq_of_mul_eq_mul_right
    (Int.ne_of_gt (Int.pow_pos (m := source.exponent) (by decide : 0 < (2 : Int))))
  calc
    other.numerator * (2 : Int) ^ result.exponent * (2 : Int) ^ source.exponent =
        other.numerator * (2 : Int) ^ source.exponent * (2 : Int) ^ result.exponent := Int.mul_right_comm _ _ _
    _ = source.numerator * (2 : Int) ^ other.exponent * (2 : Int) ^ result.exponent :=
      congrArg (· * (2 : Int) ^ result.exponent) same
    _ = source.numerator * (2 : Int) ^ result.exponent * (2 : Int) ^ other.exponent := Int.mul_right_comm _ _ _
    _ = result.numerator * (2 : Int) ^ source.exponent * (2 : Int) ^ other.exponent :=
      congrArg (· * (2 : Int) ^ other.exponent) preserved.symm
    _ = result.numerator * (2 : Int) ^ other.exponent * (2 : Int) ^ source.exponent := Int.mul_right_comm _ _ _

private def BoundedOperation (op : Int → Int → Int) : Prop :=
  ∀ a b, (op a b).natAbs ≤ a.natAbs + b.natAbs

private theorem addition_bounded : BoundedOperation (· + ·) := Int.natAbs_add_le

private theorem subtraction_bounded : BoundedOperation (· - ·) := by
  intro a b
  simpa only [Int.sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le a (-b)

private theorem aligned_operation_bound (op : Int → Int → Int) (bounded : BoundedOperation op)
    (left right : Int) (leftShift rightShift : Nat)
    (leftFits : coefficientFits left = true) (rightFits : coefficientFits right = true)
    (leftShiftFits : leftShift ≤ 63) (rightShiftFits : rightShift ≤ 63) :
    (op (left * 2 ^ leftShift) (right * 2 ^ rightShift)).natAbs < 2 ^ 128 := by
  have signed (value : Int) (fits : coefficientFits value = true) : value.natAbs ≤ 2 ^ 63 := by
    change (decide (-((2 : Int) ^ 63) ≤ value) && decide (value < (2 : Int) ^ 63)) = true at fits
    have lower := of_decide_eq_true (Bool.and_eq_true_iff.mp fits).1
    have upper := of_decide_eq_true (Bool.and_eq_true_iff.mp fits).2
    omega
  have shifted (value : Int) (shift : Nat) (fits : coefficientFits value = true)
      (within : shift ≤ 63) : (value * 2 ^ shift).natAbs ≤ 2 ^ 126 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    change value.natAbs * 2 ^ shift ≤ 2 ^ 63 * 2 ^ 63
    exact Nat.mul_le_mul (signed value fits) (Nat.pow_le_pow_right Nat.zero_lt_two within)
  calc
    _ ≤ (left * 2 ^ leftShift).natAbs + (right * 2 ^ rightShift).natAbs := bounded _ _
    _ ≤ 2 ^ 126 + 2 ^ 126 := Nat.add_le_add (shifted left leftShift leftFits leftShiftFits)
      (shifted right rightShift rightFits rightShiftFits)
    _ < 2 ^ 128 := by decide

private def Coefficient.finish (value : Coefficient) : Except Error (Option Coefficient) := do
  if value.numerator == 0 then return none
  if !coefficientFits value.numerator || !value.valid then throw .capacity
  return some value

/-- Normalize and narrow the exact wide numerator used by bounded arithmetic. -/
def normalizedCoefficientReference (numerator : Int) (exponent : Nat) :
    Except Error (Option Coefficient) :=
  (normalize 128 numerator exponent).finish

private theorem coefficient_same_value_trans {left middle right : Coefficient}
    (first : left.SameValue middle) (second : middle.SameValue right) : left.SameValue right := by
  change left.numerator * (2 : Int) ^ right.exponent = right.numerator * (2 : Int) ^ left.exponent
  apply Int.eq_of_mul_eq_mul_right
    (Int.ne_of_gt (Int.pow_pos (m := middle.exponent) (by decide : 0 < (2 : Int))))
  calc
    left.numerator * (2 : Int) ^ right.exponent * (2 : Int) ^ middle.exponent =
        left.numerator * (2 : Int) ^ middle.exponent * (2 : Int) ^ right.exponent :=
      Int.mul_right_comm _ _ _
    _ = middle.numerator * (2 : Int) ^ left.exponent * (2 : Int) ^ right.exponent :=
      congrArg (· * (2 : Int) ^ right.exponent) first
    _ = middle.numerator * (2 : Int) ^ right.exponent * (2 : Int) ^ left.exponent :=
      Int.mul_right_comm _ _ _
    _ = right.numerator * (2 : Int) ^ middle.exponent * (2 : Int) ^ left.exponent :=
      congrArg (· * (2 : Int) ^ left.exponent) second
    _ = right.numerator * (2 : Int) ^ left.exponent * (2 : Int) ^ middle.exponent :=
      Int.mul_right_comm _ _ _

/-- The normalization budget covers every dyadic with at most 128 denominator bits. -/
theorem normalizedCoefficientReference_sameValue (left right : Coefficient)
    (leftWithin : left.exponent ≤ 128) (rightWithin : right.exponent ≤ 128)
    (same : left.SameValue right) :
    normalizedCoefficientReference left.numerator left.exponent =
      normalizedCoefficientReference right.numerator right.exponent := by
  unfold normalizedCoefficientReference
  congr 1
  apply (Coefficient.canonical_eq_iff_same_value _ _
    (normalize_canonical_of_exponent _ _ _ leftWithin)
    (normalize_canonical_of_exponent _ _ _ rightWithin)).mpr
  apply coefficient_same_value_trans (normalize_same_value 128 left.numerator left.exponent)
  exact coefficient_same_value_trans same (Eq.symm (normalize_same_value 128 right.numerator right.exponent))

private def Coefficient.combine (op : Int → Int → Int) (a b : Coefficient) :
    Except Error (Option Coefficient) := do
  let exponent := max a.exponent b.exponent
  let sa := exponent - a.exponent
  let sb := exponent - b.exponent
  if sa > 63 || sb > 63 then throw .capacity
  -- Signed 64-bit numerators shifted by at most 63 bits fit the 128-step budget.
  normalizedCoefficientReference (op (a.numerator * 2 ^ sa) (b.numerator * 2 ^ sb)) exponent

private def Coefficient.add := Coefficient.combine (· + ·)

/-- The executable coefficient addition used by the sparse operations. -/
def coefficientAddReference (left right : Coefficient) : Except Error (Option Coefficient) :=
  left.add right

private def Coefficient.sub := Coefficient.combine (· - ·)

private def Term.checkedNeg (term : Term) : Except Error Term := do
  let numerator := -term.coefficient.numerator
  if !coefficientFits numerator then throw .capacity
  return { term with coefficient := { term.coefficient with numerator } }

private def Term.checkedConj (term : Term) : Except Error Term := do
  let (phase, negative) ← Phase.reduceSigned (-Int.ofNat term.phase.numerator) term.phase.exponent
  let reflected := { term with phase }
  if negative then reflected.checkedNeg else .ok reflected

/-- Apply the exponent limit to a normalized product coefficient. -/
def termFromProductCoefficient (phase : Phase) : Option Coefficient → Except Error (Option Term)
  | none => .ok none
  | some coefficient =>
    if coefficient.exponent > maxExponent then .error .capacity else .ok (some ⟨phase, coefficient⟩)

/-- Multiply a pair of terms before sparse accumulation. -/
def termProductReference (left right : Term) : Except Error (Option Term) := do
  let (phase, negative) ← phaseProductReference left.phase right.phase
  let product := left.coefficient.numerator * right.coefficient.numerator
  let numerator := if negative then -product else product
  let coefficient ← normalizedCoefficientReference numerator
    (left.coefficient.exponent + right.coefficient.exponent)
  termFromProductCoefficient phase coefficient

/-- For bounded inputs, the parity check cannot reject a normalized nonzero result. -/
private theorem Coefficient.combine_of_fits (op : Int → Int → Int) (bounded : BoundedOperation op)
    (left right : Coefficient)
    (leftFits : coefficientFits left.numerator = true) (rightFits : coefficientFits right.numerator = true) :
    left.combine op right =
      let exponent := max left.exponent right.exponent
      let leftShift := exponent - left.exponent
      let rightShift := exponent - right.exponent
      if leftShift > 63 || rightShift > 63 then .error .capacity
      else
        let sum := normalize 128 (op (left.numerator * 2 ^ leftShift) (right.numerator * 2 ^ rightShift)) exponent
        if sum.numerator = 0 then .ok none
        else if coefficientFits sum.numerator then .ok (some sum)
        else .error .capacity := by
  unfold Coefficient.combine normalizedCoefficientReference Coefficient.finish
  dsimp only
  split
  · rfl
  · rename_i shifts
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at shifts
    let exp := max left.exponent right.exponent
    let value := normalize 128
      (op (left.numerator * 2 ^ (exp - left.exponent)) (right.numerator * 2 ^ (exp - right.exponent))) exp
    have canonical : value.Canonical :=
      normalize_canonical 127 _ _
        (aligned_operation_bound op bounded _ _ _ _ leftFits rightFits shifts.1 shifts.2)
    change (show Except Error (Option Coefficient) from do
      if value.numerator == 0 then return none
      if !coefficientFits value.numerator || !value.valid then throw .capacity
      return some value) = (if value.numerator = 0 then _ else _)
    by_cases zero : value.numerator = 0
    · simp [zero, pure, Except.pure]
    · have valid : value.valid = true := by
        rcases canonical with int | odd
        · simp [Coefficient.valid, zero, int]
        · simp [Coefficient.valid, zero, odd]
      cases coefficientFits value.numerator <;>
        simp [zero, valid, bind, Except.bind, pure, Except.pure] <;> rfl

/-- Successful narrowing preserves the exact dyadic value, with zero represented by absence. -/
theorem normalizedCoefficientReference_value (numerator : Int) (exponent : Nat)
    (result : Option Coefficient) (computed : normalizedCoefficientReference numerator exponent = .ok result) :
    match result with
    | none => numerator = 0
    | some coefficient => ∃ shift, coefficient.exponent + shift = exponent ∧
        coefficient.numerator * (2 : Int) ^ shift = numerator := by
  simp only [normalizedCoefficientReference, Coefficient.finish, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · rename_i zero
    have same := Except.ok.inj computed
    subst result
    obtain ⟨_, _, recovered⟩ := normalize_value 128 numerator exponent
    simp only [beq_iff_eq] at zero
    simpa [zero] using recovered.symm
  · split at computed
    · contradiction
    · have same := Except.ok.inj computed
      subst result
      exact normalize_value 128 numerator exponent

private theorem normalizedCoefficientReference_some_valid (numerator : Int) (exponent : Nat)
    (result : Coefficient) (computed : normalizedCoefficientReference numerator exponent = .ok (some result)) :
    result.valid = true := by
  simp only [normalizedCoefficientReference, Coefficient.finish, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  · split at computed
    · contradiction
    · rename_i accepted
      cases computed
      cases valid : (normalize 128 numerator exponent).valid with
      | false => simp [valid] at accepted
      | true => rfl

/-- Successful coefficient addition preserves the aligned numerator, with zero represented by absence. -/
theorem coefficientAddReference_value (left right : Coefficient) (result : Option Coefficient)
    (added : coefficientAddReference left right = .ok result) :
    let exponent := max left.exponent right.exponent
    let sum := left.numerator * (2 : Int) ^ (exponent - left.exponent) +
      right.numerator * (2 : Int) ^ (exponent - right.exponent)
    match result with
    | none => sum = 0
    | some coefficient => ∃ shift, coefficient.exponent + shift = exponent ∧
        coefficient.numerator * (2 : Int) ^ shift = sum := by
  simp only [coefficientAddReference, Coefficient.add, Coefficient.combine, bind, Except.bind] at added
  split at added
  · contradiction
  · cases result <;> exact normalizedCoefficientReference_value _ _ _ added

private theorem Term.checkedNeg_coordinates {term result : Term}
    (h : term.checkedNeg = .ok result) :
    result.phase = term.phase ∧ result.coefficient.exponent = term.coefficient.exponent ∧
      result.coefficient.numerator = -term.coefficient.numerator := by
  simp only [Term.checkedNeg] at h
  split at h
  · contradiction
  · change (Except.ok { term with coefficient := { term.coefficient with
        numerator := -term.coefficient.numerator } } : Except Error Term) = .ok result at h
    injection h with h
    subst result
    exact ⟨rfl, rfl, rfl⟩

/-- Construct the exponential of a signed dyadic turn. -/
def checkedPhase (numerator : Int) (exponent : Nat) : Except Error Scalar := do
  let (phase, negative) ← Phase.reduceSigned numerator exponent
  return phaseTerm phase negative

/-- Conjugate into the same half-turn basis. Reflection reverses nonzero keys. -/
def checkedConj (scalar : Scalar) : Except Error Scalar :=
  match scalar.terms with
  | [] => .ok scalar
  | first :: rest =>
    if first.phase.numerator == 0 then (rest.reverse.mapM Term.checkedConj).map (⟨first :: ·⟩)
    else (scalar.terms.reverse.mapM Term.checkedConj).map Scalar.mk

private abbrev ProductSearch (terms : Array Term) :=
  (lower upper : Nat) → upper ≤ terms.size → Nat

private def productPositionStep (terms : Array Term) (phase : Phase)
    (search : ProductSearch terms) : ProductSearch terms := fun lower upper within =>
  if openRange : lower < upper then
    let middle := lower + (upper - lower) / 2
    let existing := terms[middle]'(by omega)
    if phaseOrder existing.phase phase = .lt then
      search (middle + 1) upper within
    else
      search lower middle (by omega)
  else lower

private def productPositionWithFuel (terms : Array Term) (phase : Phase) (fuel : Nat) :
    ProductSearch terms :=
  Nat.repeat (productPositionStep terms phase) fuel (fun lower _ _ => lower)

/-- Search the half-open interval for the insertion position of a phase. -/
def productPosition (terms : Array Term) (phase : Phase) (lower upper : Nat)
    (within : upper ≤ terms.size) : Nat :=
  productPositionWithFuel terms phase ((upper - lower).log2 + 1) lower upper within

private theorem productPositionWithFuel_eq (terms : Array Term) (phase : Phase) (fuel other : Nat)
    (lower upper : Nat) (within : upper ≤ terms.size)
    (enough : upper - lower < 2 ^ fuel) (otherEnough : upper - lower < 2 ^ other) :
    productPositionWithFuel terms phase fuel lower upper within =
      productPositionWithFuel terms phase other lower upper within := by
  induction fuel generalizing other lower upper with
  | zero =>
    have closed : ¬ lower < upper := by simp only [Nat.pow_zero] at enough; omega
    cases other with
    | zero => rfl
    | succ other => simp [productPositionWithFuel, Nat.repeat, productPositionStep, closed]
  | succ fuel ih =>
    cases other with
    | zero =>
      have closed : ¬ lower < upper := by simp only [Nat.pow_zero] at otherEnough; omega
      simp [productPositionWithFuel, Nat.repeat, productPositionStep, closed]
    | succ other =>
      simp only [productPositionWithFuel, Nat.repeat, productPositionStep]
      split
      · rename_i openRange
        simp only [Nat.pow_succ] at enough otherEnough
        split <;> apply ih <;> omega
      · rfl

/-- One binary search step gives the same result with a fresh budget on the smaller interval. -/
theorem productPosition_step (terms : Array Term) (phase : Phase) (lower upper : Nat)
    (within : upper ≤ terms.size) : productPosition terms phase lower upper within =
    if openRange : lower < upper then
      let middle := lower + (upper - lower) / 2
      let existing := terms[middle]'(by omega)
      if phaseOrder existing.phase phase = .lt then
        productPosition terms phase (middle + 1) upper within
      else
        productPosition terms phase lower middle (by omega)
    else lower := by
  conv => lhs; unfold productPosition productPositionWithFuel; rw [Nat.repeat]
  unfold productPositionStep
  split
  · have enough := Nat.lt_log2_self (n := upper - lower)
    rw [Nat.pow_succ] at enough
    dsimp only
    split <;> apply productPositionWithFuel_eq <;> first | omega | exact Nat.lt_log2_self
  · rfl

/-- The returned insertion position stays inside the starting bounds. -/
theorem productPosition_within (terms : Array Term) (phase : Phase) (lower upper : Nat)
    (within : upper ≤ terms.size) (ordered : lower ≤ upper) :
    lower ≤ productPosition terms phase lower upper within ∧
      productPosition terms phase lower upper within ≤ upper := by
  rw [productPosition_step]
  split
  · rename_i openRange
    dsimp only
    let middle := lower + (upper - lower) / 2
    split
    · have inner := productPosition_within terms phase (middle + 1) upper within (by omega)
      have orderedMiddle : lower ≤ middle + 1 := by dsimp [middle]; omega
      exact ⟨Nat.le_trans orderedMiddle inner.1, inner.2⟩
    · have inner := productPosition_within terms phase lower middle (by omega) (by omega)
      have orderedMiddle : middle ≤ upper := by dsimp [middle]; omega
      exact ⟨inner.1, Nat.le_trans inner.2 orderedMiddle⟩
  · exact ⟨Nat.le_refl _, ordered⟩
termination_by upper - lower
decreasing_by all_goals omega

/-- A phase partition identifies the insertion position throughout the search. -/
theorem productPosition_eq_of_partition (terms : Array Term) (phase : Phase) (lower upper cut : Nat)
    (within : upper ≤ terms.size) (between : lower ≤ cut ∧ cut ≤ upper)
    (partition : ∀ index (valid : index < terms.size),
      phaseOrder (terms[index]'valid).phase phase = .lt ↔ index < cut) :
    productPosition terms phase lower upper within = cut := by
  rw [productPosition_step]
  split
  · rename_i openRange
    dsimp only
    let middle := lower + (upper - lower) / 2
    have inTerms : middle < terms.size := by dsimp [middle]; omega
    have decision := partition middle inTerms
    split
    · rename_i earlier
      have beforeCut := decision.1 earlier
      exact productPosition_eq_of_partition terms phase (middle + 1) upper cut within
        (by omega) partition
    · rename_i notEarlier
      have afterCut := fun beforeCut => notEarlier (decision.2 beforeCut)
      exact productPosition_eq_of_partition terms phase lower middle cut (by dsimp [middle]; omega)
        ⟨between.1, Nat.le_of_not_gt afterCut⟩ partition
  · omega
termination_by upper - lower
decreasing_by all_goals omega

/-- Combine a product at its insertion position or store it as a new term. -/
def accumulateProductAt (terms : Array Term) (term : Term) (position : Nat)
    (within : position ≤ terms.size) : Except Error (Array Term) :=
  let insert (_ : Unit) : Except Error (Array Term) :=
    if terms.size = maxTerms then .error .capacity
    else .ok (terms.insertIdx position term within)
  if present : position < terms.size then
    let existing := terms[position]
    if phaseOrder existing.phase term.phase = .eq then
      (coefficientAddReference existing.coefficient term.coefficient).map fun coefficient =>
        match coefficient with
        | some coefficient => terms.set position { existing with coefficient } present
        | none => terms.eraseIdx position present
    else insert ()
  else insert ()

/-- Insert a product or combine it with the stored term of the same phase. -/
def accumulateProduct (terms : Array Term) (term : Term) : Except Error (Array Term) :=
  let position := productPosition terms term.phase 0 terms.size (Nat.le_refl _)
  let within := (productPosition_within terms term.phase 0 terms.size (Nat.le_refl _) (Nat.zero_le _)).2
  accumulateProductAt terms term position within

/-- A successful accumulation stays within the live support limit. -/
theorem accumulateProduct_support_bound (terms result : Array Term) (term : Term)
    (bounded : terms.size ≤ maxTerms) (computed : accumulateProduct terms term = .ok result) :
    result.size ≤ maxTerms := by
  have inserted {index : Nat} (within : index ≤ terms.size)
      (computed : ((if terms.size = maxTerms then .error .capacity
        else .ok (terms.insertIdx index term within)) : Except Error (Array Term)) = .ok result) :
      result.size ≤ maxTerms := by
    split at computed
    · cases computed
    · cases computed
      rw [Array.size_insertIdx]
      omega
  unfold accumulateProduct accumulateProductAt at computed
  dsimp only at computed
  split at computed
  · rename_i present
    split at computed
    · generalize coefficientAddReference _ _ = combined at computed
      cases combined with
      | error error => cases computed
      | ok coefficient =>
        cases coefficient with
        | none =>
          cases computed
          rw [Array.size_eraseIdx]
          omega
        | some coefficient =>
          cases computed
          simpa only [Array.size_set] using bounded
    · exact inserted _ computed
  · exact inserted _ computed

private def multiplyRowStep (left : Term) (terms : Array Term) (right : Term) :
    Except Error (Array Term) := do
  match ← termProductReference left right with
  | none => return terms
  | some product => accumulateProduct terms product

/-- Accumulate one row of pairwise products from left to right. -/
def multiplyRowReference (terms : Array Term) (left : Term) (right : List Term) :
    Except Error (Array Term) := right.foldlM (multiplyRowStep left) terms

@[simp] theorem multiplyRowReference_nil (terms : Array Term) (left : Term) :
    multiplyRowReference terms left [] = .ok terms := rfl

theorem multiplyRowReference_cons (terms : Array Term) (left right : Term) (rest : List Term) :
    multiplyRowReference terms left (right :: rest) =
    match termProductReference left right with
    | .error error => .error error
    | .ok none => multiplyRowReference terms left rest
    | .ok (some product) =>
      match accumulateProduct terms product with
      | .error error => .error error
      | .ok next => multiplyRowReference next left rest := by
  cases evaluated : termProductReference left right with
  | error error => simp [multiplyRowReference, multiplyRowStep, evaluated, bind, Except.bind]
  | ok candidate =>
    cases candidate with
    | none => simp [multiplyRowReference, multiplyRowStep, evaluated, bind, Except.bind, pure, Except.pure]
    | some product =>
      cases accumulated : accumulateProduct terms product <;>
        simp [multiplyRowReference, multiplyRowStep, evaluated, accumulated, bind, Except.bind]

/-- Accumulate the product one left term at a time. -/
def multiplySupportsReference (terms : Array Term) (right left : List Term) :
    Except Error (Array Term) := left.foldlM (fun terms term => multiplyRowReference terms term right) terms

@[simp] theorem multiplySupportsReference_nil (terms : Array Term) (right : List Term) :
    multiplySupportsReference terms right [] = .ok terms := rfl

theorem multiplySupportsReference_cons (terms : Array Term) (right : List Term) (left : Term)
    (rest : List Term) : multiplySupportsReference terms right (left :: rest) =
    match multiplyRowReference terms left right with
    | .error error => .error error
    | .ok next => multiplySupportsReference next right rest := by
  cases row : multiplyRowReference terms left right <;>
    simp [multiplySupportsReference, List.foldlM_cons, row, bind, Except.bind]

/-- Multiply and accumulate term pairs in their canonical operand order. -/
def checkedMul (left right : Scalar) : Except Error Scalar :=
  if left.terms.isEmpty || right.terms.isEmpty then .ok zero
  else if left.terms.length * right.terms.length > maxProductPairs then .error .capacity
  else (multiplySupportsReference #[] right.terms left.terms).map (fun terms => ⟨terms.toList⟩)

/-- The checked entry point uses the guarded sparse traversal. -/
theorem checkedMul_terms (left right : Scalar) :
    (checkedMul left right).map Scalar.terms =
      if left.terms.isEmpty || right.terms.isEmpty then .ok []
      else if left.terms.length * right.terms.length > maxProductPairs then .error .capacity
      else (multiplySupportsReference #[] right.terms left.terms).map Array.toList := by
  unfold checkedMul
  split
  · rfl
  split
  · rfl
  · cases multiplySupportsReference #[] right.terms left.terms <;> rfl

/-- Reduce a raw basis key without accepting a signed phase outside the basis. -/
def normalizeBasisReference (raw : Phase) : Except Error (Option Phase) :=
  if raw.numerator = 0 then .ok (some Phase.zero)
  else if raw.numerator ≥ unsignedLimit then .error .capacity
  else
    let reduced := normalize 128 (Int.ofNat raw.numerator) raw.exponent
    let phase : Phase := ⟨reduced.numerator.toNat, reduced.exponent⟩
    if !phase.valid then .ok none
    else if phase.exponent > maxExponent then .error .capacity
    else .ok (some phase)

/-- Reduce a raw term before merging it into the sorted support. -/
def normalizeSupportStep (stored : Array Term) (raw : Term) : Except Error (Option (Array Term)) :=
  match normalizeBasisReference raw.phase with
  | .error error => .error error
  | .ok none => .ok none
  | .ok (some phase) =>
    let numerator := raw.coefficient.numerator
    if numerator < -((2 : Int) ^ 127) ∨ (2 : Int) ^ 127 ≤ numerator then .error .capacity
    else
      match normalizedCoefficientReference numerator raw.coefficient.exponent with
      | .error error => .error error
      | .ok none => .ok (some stored)
      | .ok (some value) =>
        if value.exponent > maxExponent then .error .capacity
        else (accumulateProduct stored ⟨phase, value⟩).map some

/-- Accumulate raw terms, stopping on an invalid key or a capacity error. -/
def normalizeSupportFrom (stored : Array Term) (raw : List Term) : Except Error (Option (Array Term)) :=
  (raw.foldlM (m := OptionT (Except Error)) normalizeSupportStep stored).run

@[simp] theorem normalizeSupportFrom_nil (stored : Array Term) :
    normalizeSupportFrom stored [] = .ok (some stored) := rfl

theorem normalizeSupportFrom_cons (stored : Array Term) (raw : Term) (rest : List Term) :
    normalizeSupportFrom stored (raw :: rest) =
      match normalizeSupportStep stored raw with
      | .error error => .error error
      | .ok none => .ok none
      | .ok (some next) => normalizeSupportFrom next rest := by
  cases step : normalizeSupportStep stored raw with
  | error error =>
    simp [normalizeSupportFrom, List.foldlM_cons, bind, OptionT.bind, OptionT.run, OptionT.mk,
      step, Except.bind]
  | ok optional =>
    cases optional <;>
      simp [normalizeSupportFrom, List.foldlM_cons, bind, OptionT.bind, OptionT.run, OptionT.mk,
        step, Except.bind, pure, Except.pure]

/-- Normalize raw basis terms in input order. An invalid basis key returns none. -/
def checkedNormalize (raw : List Term) : Except Error (Option Scalar) :=
  if raw.length > maxNormalizeTerms then .error .capacity
  else (normalizeSupportFrom #[] raw).map (Option.map fun terms => ⟨terms.toList⟩)

/-- The legacy dyadic coordinates in `a, b, c, d` order. -/
structure LegacyCoordinates where
  a : Coefficient
  b : Coefficient
  c : Coefficient
  d : Coefficient
  deriving BEq, Repr

/-- The four ordered phase keys of the legacy basis. -/
def legacyPhases : Vector Phase 4 := #v[Phase.zero, ⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩]
private def legacySignedLimit : Int := 2 ^ 127
private def maxLegacyExponent := 126

private def legacyNumeratorFits (numerator : Int) : Bool :=
  -legacySignedLimit ≤ numerator && numerator < legacySignedLimit

private theorem legacy_numerator_fits (numerator : Int)
    (signed : -((2 : Int) ^ 127) ≤ numerator ∧ numerator < (2 : Int) ^ 127) :
    legacyNumeratorFits numerator = true := by
  obtain ⟨lower, upper⟩ := signed
  unfold legacyNumeratorFits
  have le : decide (-legacySignedLimit ≤ numerator) = true := decide_eq_true lower
  have lt : decide (numerator < legacySignedLimit) = true := decide_eq_true upper
  rw [le, lt]
  rfl

/-- Reduce a wide coordinate under the legacy normalization budget and storage limits. -/
def legacyCoordinate (numerator : Int) (exponent : Nat) : Except Error Coefficient := do
  let value := normalize 128 numerator exponent
  if value.exponent > maxLegacyExponent || !legacyNumeratorFits value.numerator then throw .capacity
  return value

private def legacyInput (coordinate : Coefficient) : Except Error Coefficient := do
  if !legacyNumeratorFits coordinate.numerator then throw .capacity
  legacyCoordinate coordinate.numerator coordinate.exponent

private def alignLegacyCoordinate (coordinate : Coefficient) (exponent : Nat) : Int :=
  coordinate.numerator * (2 : Int) ^ (exponent - coordinate.exponent)

/-- Coordinate-wise exact equality without requiring a canonical spelling. -/
structure LegacyCoordinates.SameValue (left right : LegacyCoordinates) : Prop where
  a : left.a.SameValue right.a
  b : left.b.SameValue right.b
  c : left.c.SameValue right.c
  d : left.d.SameValue right.d

private theorem legacyCoordinate_value (numerator : Int) (exponent : Nat) (result : Coefficient)
    (computed : legacyCoordinate numerator exponent = .ok result) :
    result.SameValue ⟨numerator, exponent⟩ := by
  unfold legacyCoordinate at computed
  dsimp only at computed
  split at computed
  · contradiction
  · have same := Except.ok.inj computed
    subst result
    exact normalize_same_value 128 numerator exponent

/-- A canonical dyadic that fits the legacy signed numerator and denominator limits. -/
def LegacyCoordinateValid (value : Coefficient) : Prop :=
  -((2 : Int) ^ 127) ≤ value.numerator ∧ value.numerator < (2 : Int) ^ 127 ∧
    value.exponent ≤ 126 ∧ value.Canonical

/-- All four coordinates satisfy the legacy executable representation contract. -/
structure LegacyCoordinates.Valid (legacy : LegacyCoordinates) : Prop where
  a : LegacyCoordinateValid legacy.a
  b : LegacyCoordinateValid legacy.b
  c : LegacyCoordinateValid legacy.c
  d : LegacyCoordinateValid legacy.d

private theorem legacyInput_valid (coordinate : Coefficient) (valid : LegacyCoordinateValid coordinate) :
    legacyInput coordinate = .ok coordinate := by
  obtain ⟨lower, upper, exponent, canonical⟩ := valid
  have fits := legacy_numerator_fits coordinate.numerator ⟨lower, upper⟩
  have within : ¬coordinate.exponent > maxLegacyExponent := by
    change ¬ coordinate.exponent > 126
    omega
  simp [legacyInput, legacyCoordinate, normalize_of_canonical _ _ canonical, fits, within,
    pure, Except.pure] <;> rfl

private theorem legacyInput_value (input result : Coefficient)
    (computed : legacyInput input = .ok result) : result.SameValue input := by
  unfold legacyInput at computed
  split at computed
  · contradiction
  · exact legacyCoordinate_value _ _ _ computed

/-- Apply the same coordinate check in the fixed legacy basis order. -/
def LegacyCoordinates.mapM (f : Coefficient → Except Error Coefficient)
    (input : LegacyCoordinates) : Except Error LegacyCoordinates := do
  return ⟨← f input.a, ← f input.b, ← f input.c, ← f input.d⟩

private theorem LegacyCoordinates.mapM_value (f : Coefficient → Except Error Coefficient)
    (preserves : ∀ input result, f input = .ok result → result.SameValue input)
    (input result : LegacyCoordinates) (computed : input.mapM f = .ok result) :
    result.SameValue input := by
  unfold LegacyCoordinates.mapM at computed
  cases first : f input.a with
  | error error => simp [first, bind, Except.bind] at computed
  | ok a =>
    cases second : f input.b with
    | error error => simp [first, second, bind, Except.bind] at computed
    | ok b =>
      cases third : f input.c with
      | error error => simp [first, second, third, bind, Except.bind] at computed
      | ok c =>
        cases fourth : f input.d with
        | error error => simp [first, second, third, fourth, bind, Except.bind] at computed
        | ok d =>
          simp only [first, second, third, fourth, bind, Except.bind, pure, Except.pure] at computed
          cases computed
          exact ⟨preserves _ _ first, preserves _ _ second, preserves _ _ third, preserves _ _ fourth⟩

/-- The legacy change of basis with wide coefficients before sparse narrowing. -/
def legacyBasisTerms (legacy : LegacyCoordinates) : List Term :=
  let exponent := max legacy.b.exponent legacy.d.exponent
  let b := alignLegacyCoordinate legacy.b exponent
  let d := alignLegacyCoordinate legacy.d exponent
  let coefficients := [legacy.a, ⟨b + d, exponent⟩, legacy.c, ⟨d - b, exponent⟩]
  (legacyPhases.toList.zip coefficients).map (fun (phase, coefficient) => ⟨phase, coefficient⟩)

/-- Change legacy coordinates to the four canonical powers of the eighth root. -/
def checkedFromLegacy (legacy : LegacyCoordinates) : Except Error Scalar := do
  let normalized ← legacy.mapM legacyInput
  let terms ← (legacyBasisTerms normalized).mapM fun term =>
    (normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent).map
      (Option.map (Term.mk term.phase))
  return ⟨terms.filterMap id⟩

/-- The actual conversion preserves all four input dyadics before narrowing the basis terms. -/
theorem checkedFromLegacy_terms (legacy : LegacyCoordinates) (result : Scalar)
    (computed : checkedFromLegacy legacy = .ok result) :
    ∃ normalized : LegacyCoordinates, normalized.SameValue legacy ∧
      ∃ narrowed : List (Option Term),
        (legacyBasisTerms normalized).mapM (fun term =>
          (normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent).map
            (Option.map (Term.mk term.phase))) = .ok narrowed ∧
        result.terms = narrowed.filterMap id := by
  unfold checkedFromLegacy at computed
  cases normalized : legacy.mapM legacyInput with
  | error error => simp [normalized, bind, Except.bind] at computed
  | ok coordinates =>
    simp only [normalized, bind, Except.bind] at computed
    cases output : (legacyBasisTerms coordinates).mapM (fun term =>
        (normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent).map
          (Option.map (Term.mk term.phase))) with
    | error error => simp [output] at computed
    | ok narrowed =>
      simp only [output, pure, Except.pure] at computed
      refine ⟨coordinates, LegacyCoordinates.mapM_value _ legacyInput_value _ _ normalized, narrowed, output, ?_⟩
      cases computed
      rfl

/-- The forward path uses the exact supplied coordinates when they satisfy the legacy contract. -/
theorem checkedFromLegacy_valid_terms (legacy : LegacyCoordinates) (valid : legacy.Valid) :
    (checkedFromLegacy legacy).map Scalar.terms =
      ((legacyBasisTerms legacy).mapM (fun term =>
        (normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent).map
          (Option.map (Term.mk term.phase)))).map (List.filterMap id) := by
  have normalized : legacy.mapM legacyInput = .ok legacy := by
    cases legacy
    simp [LegacyCoordinates.mapM, legacyInput_valid _ valid.a, legacyInput_valid _ valid.b,
      legacyInput_valid _ valid.c, legacyInput_valid _ valid.d, bind, Except.bind, pure, Except.pure]
  unfold checkedFromLegacy
  simp only [normalized, bind, Except.bind]
  cases (legacyBasisTerms legacy).mapM (fun term =>
      (normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent).map
        (Option.map (Term.mk term.phase))) <;> rfl

private theorem narrowedLegacyTerms_properties (terms : List Term) (narrowed : List (Option Term))
    (ordered : terms.Pairwise (fun left right => phaseOrder left.phase right.phase = .lt))
    (computed : terms.mapM (fun term =>
      (normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent).map
        (Option.map (Term.mk term.phase))) = .ok narrowed) :
    (∀ output ∈ narrowed.filterMap id, output.coefficient.valid = true ∧
      ∃ input ∈ terms, output.phase = input.phase) ∧
    (narrowed.filterMap id).Pairwise (fun left right => phaseOrder left.phase right.phase = .lt) := by
  let narrow (term : Term) := (normalizedCoefficientReference term.coefficient.numerator
    term.coefficient.exponent).map (Option.map (Term.mk term.phase))
  change terms.mapM narrow = .ok narrowed at computed
  induction terms generalizing narrowed with
  | nil =>
    have empty : [] = narrowed := Except.ok.inj computed
    subst narrowed
    simp
  | cons term terms ih =>
    have order := List.pairwise_cons.mp ordered
    rw [List.mapM_cons] at computed
    cases coefficient : normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent with
    | error error =>
      have first : narrow term = .error error := by simp [narrow, coefficient, Except.map]
      simp [first, bind, Except.bind] at computed
    | ok value =>
      have first : narrow term = .ok (value.map (Term.mk term.phase)) := by simp [narrow, coefficient, Except.map]
      simp only [first, bind, Except.bind] at computed
      cases tail : terms.mapM narrow with
      | error error => rw [tail] at computed; contradiction
      | ok output =>
        rw [tail] at computed
        have combined : value.map (Term.mk term.phase) :: output = narrowed := Except.ok.inj computed
        subst narrowed
        have retained := ih output order.2 tail
        cases value with
        | none =>
          refine ⟨?_, retained.2⟩
          intro actual member
          obtain ⟨valid, input, found, phase⟩ := retained.1 actual member
          exact ⟨valid, input, List.mem_cons_of_mem _ found, phase⟩
        | some value =>
          let firstTerm : Term := ⟨term.phase, value⟩
          change (∀ actual ∈ firstTerm :: output.filterMap id, _) ∧
            (firstTerm :: output.filterMap id).Pairwise _
          refine ⟨?_, List.pairwise_cons.mpr ⟨?_, retained.2⟩⟩
          · intro actual member
            rcases List.mem_cons.mp member with rfl | later
            · exact ⟨normalizedCoefficientReference_some_valid _ _ _ coefficient, term,
                List.mem_cons_self, rfl⟩
            · obtain ⟨valid, input, found, phase⟩ := retained.1 actual later
              exact ⟨valid, input, List.mem_cons_of_mem _ found, phase⟩
          · intro actual later
            obtain ⟨_, input, found, phase⟩ := retained.1 actual later
            change phaseOrder term.phase actual.phase = .lt
            rw [phase]
            exact order.1 input found

/-- Every successful forward conversion stores canonical terms in the four legacy phases. -/
theorem checkedFromLegacy_canonical (legacy : LegacyCoordinates) (result : Scalar)
    (computed : checkedFromLegacy legacy = .ok result) :
    result.Canonical ∧ (∀ term ∈ result.terms, term.phase.exponent ≤ 3) := by
  obtain ⟨normalized, _, narrowed, converted, resultTerms⟩ := checkedFromLegacy_terms legacy result computed
  have phases : (legacyBasisTerms normalized).map Term.phase =
      [⟨0, 0⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩] := rfl
  have ordered : (legacyBasisTerms normalized).Pairwise (fun left right => phaseOrder left.phase right.phase = .lt) := by
    have orderedPhases : ((legacyBasisTerms normalized).map Term.phase).Pairwise
        (fun left right => phaseOrder left right = .lt) := by
      rw [phases]
      decide
    exact List.pairwise_map.mp orderedPhases
  obtain ⟨valid, increasing⟩ := narrowedLegacyTerms_properties _ narrowed ordered converted
  have all : ∀ term ∈ result.terms, term.phase.valid = true ∧ term.coefficient.valid = true ∧ term.phase.exponent ≤ 3 := by
    intro term member
    rw [resultTerms] at member
    obtain ⟨coefficient, original, found, phase⟩ := valid term member
    have basis : original.phase ∈ (legacyBasisTerms normalized).map Term.phase :=
      List.mem_map.mpr ⟨original, found, rfl⟩
    rw [phases] at basis
    simp only [List.mem_cons, List.not_mem_nil, or_false] at basis
    rw [phase]
    rcases basis with equal | equal | equal | equal <;> rw [equal] <;> exact ⟨by decide, coefficient, by decide⟩
  exact ⟨⟨fun term found => ⟨(all term found).1, (all term found).2.1⟩,
    resultTerms.symm ▸ increasing⟩, fun term found => (all term found).2.2⟩

/-- Read one coordinate in the four-phase basis, using zero for an absent term. -/
def legacyBasisCoefficient (terms : List Term) (index : Fin 4) : Coefficient :=
  ((terms.find? (fun term => term.phase == legacyPhases[index])).map Term.coefficient).getD ⟨0, 0⟩

/-- Compute the exact inverse basis change before reducing the four dyadics. -/
def legacyInverseCoordinates (a u c v : Coefficient) : LegacyCoordinates :=
  let exponent := max u.exponent v.exponent
  let uAligned := alignLegacyCoordinate u exponent
  let vAligned := alignLegacyCoordinate v exponent
  ⟨a, ⟨uAligned - vAligned, exponent + 1⟩, c, ⟨uAligned + vAligned, exponent + 1⟩⟩

/-- Check the exact inverse basis calculation and the four resulting dyadics. -/
def legacyInverseReference (a u c v : Coefficient) : Except Error LegacyCoordinates := do
  let exponent := max u.exponent v.exponent
  if u.exponent ≠ v.exponent ∧ exponent ≥ maxLegacyExponent then throw .capacity
  (legacyInverseCoordinates a u c v).mapM (fun value => legacyCoordinate value.numerator value.exponent)

/-- The inverse guard uses the exponent limit before aligning unequal scales. -/
theorem legacyInverseReference_of_guard (a u c v : Coefficient)
    (guard : u.exponent ≠ v.exponent ∧ 126 ≤ max u.exponent v.exponent) :
    legacyInverseReference a u c v = .error .capacity := by
  have rejected : u.exponent ≠ v.exponent ∧ maxLegacyExponent ≤ max u.exponent v.exponent := guard
  unfold legacyInverseReference
  dsimp only
  split
  · rfl
  · rename_i clear
    exact False.elim (clear rejected)

/-- Outside the early guard the inverse checks the four exact coordinates in order. -/
theorem legacyInverseReference_of_clear (a u c v : Coefficient)
    (clear : ¬ (u.exponent ≠ v.exponent ∧ 126 ≤ max u.exponent v.exponent)) :
    legacyInverseReference a u c v =
      (legacyInverseCoordinates a u c v).mapM (fun value => legacyCoordinate value.numerator value.exponent) := by
  have available : ¬ (u.exponent ≠ v.exponent ∧ maxLegacyExponent ≤ max u.exponent v.exponent) := clear
  unfold legacyInverseReference
  dsimp only
  split
  · rename_i blocked
    exact False.elim (available blocked)
  · rfl

private def checkedLegacyBasis (terms : List Term) : Except Error LegacyCoordinates :=
  let coordinate := legacyBasisCoefficient terms
  legacyInverseReference (coordinate 0) (coordinate 1) (coordinate 2) (coordinate 3)

/-- Recover legacy coordinates, or return absence when a phase is outside the legacy basis. -/
def checkedToLegacy (scalar : Scalar) : Except Error (Option LegacyCoordinates) :=
  if scalar.terms.all (fun term => legacyPhases.toList.contains term.phase) then
    (checkedLegacyBasis scalar.terms).map some
  else .ok none

/-- On supported phases the public inverse uses the independent four-slot calculations. -/
theorem checkedToLegacy_supported (scalar : Scalar)
    (supported : scalar.terms.all (fun term => legacyPhases.toList.contains term.phase) = true) :
    checkedToLegacy scalar =
      let coordinate := legacyBasisCoefficient scalar.terms
      (legacyInverseReference (coordinate 0) (coordinate 1) (coordinate 2) (coordinate 3)).map some := by
  simp only [checkedToLegacy, supported, ite_true, checkedLegacyBasis]

/-- The inverse reports absence precisely for support outside the four legacy phases. -/
theorem checkedToLegacy_none_iff (scalar : Scalar) :
    checkedToLegacy scalar = .ok none ↔
      scalar.terms.all (fun term => legacyPhases.toList.contains term.phase) = false := by
  unfold checkedToLegacy
  split
  · rename_i supported
    constructor
    · intro missing
      cases value : checkedLegacyBasis scalar.terms <;> simp [value, Except.map] at missing
    · intro no
      rw [supported] at no
      contradiction
  · rename_i unsupported
    rw [Bool.eq_false_iff.mpr unsupported]
    simp

/-- Successful inverse conversion preserves the exact inverse basis coordinates. -/
theorem checkedToLegacy_values (scalar : Scalar) (result : LegacyCoordinates)
    (computed : checkedToLegacy scalar = .ok (some result)) :
    scalar.terms.all (fun term => legacyPhases.toList.contains term.phase) = true ∧
      let coordinate := legacyBasisCoefficient scalar.terms
      result.SameValue (legacyInverseCoordinates (coordinate 0) (coordinate 1) (coordinate 2) (coordinate 3)) := by
  unfold checkedToLegacy at computed
  split at computed
  · rename_i supported
    refine ⟨supported, ?_⟩
    cases conversion : checkedLegacyBasis scalar.terms with
    | error error => simp [conversion, Except.map] at computed
    | ok coordinates =>
      have same : some coordinates = some result := by
        simpa [conversion, Except.map] using computed
      injection same with equality
      subst coordinates
      unfold checkedLegacyBasis legacyInverseReference at conversion
      dsimp only at conversion
      split at conversion
      · contradiction
      · exact LegacyCoordinates.mapM_value _
          (fun input value success => legacyCoordinate_value input.numerator input.exponent value success)
          _ _ conversion
  · cases computed

namespace WireDecimal

/-- An unsigned decimal field uses ASCII digits and spells zero uniquely. -/
structure CanonicalDecimal (digits : List Char) : Prop where
  nonempty : digits ≠ []
  valid : ∀ digit ∈ digits, digit.isDigit = true
  leadingZero : digits.head? = some '0' → digits = ['0']

private theorem digit_bounds (c : Char) (valid : c.isDigit = true) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
  Char.isDigit_iff_toNat.mp valid

private theorem digit_char (c : Char) (valid : c.isDigit = true) :
    (c.toNat - '0'.toNat).digitChar = c := by
  have bounds := digit_bounds c valid
  have small : c.toNat - '0'.toNat < 10 := by
    change c.toNat - 48 < 10
    omega
  apply Char.toNat_inj.mp
  rw [Nat.toNat_digitChar_of_lt_ten small]
  change 48 + (c.toNat - 48) = c.toNat
  omega

private theorem decimal_fold_digits (digits : List Char) (n : Nat)
    (valid : ∀ digit ∈ digits, digit.isDigit = true) (positive : 0 < n) :
    Nat.toDigits 10 (Nat.ofDigitChars 10 digits n) = Nat.toDigits 10 n ++ digits := by
  induction digits generalizing n with
  | nil => simp
  | cons c rest ih =>
    have current := valid c (by simp)
    have suffix : ∀ digit ∈ rest, digit.isDigit = true := fun digit member =>
      valid digit (List.mem_cons_of_mem c member)
    have bounds := digit_bounds c current
    have small : c.toNat - '0'.toNat < 10 := by
      change c.toNat - 48 < 10
      omega
    have next : 0 < 10 * n + (c.toNat - '0'.toNat) := by omega
    rw [Nat.ofDigitChars_cons, ih _ suffix next,
      ← Nat.toDigits_append_toDigits (by decide) positive small, Nat.toDigits_of_lt_base small,
      digit_char _ current, List.append_assoc]
    rfl

/-- Parsing then printing preserves every canonical unsigned decimal digit. -/
theorem decimal_digits_roundtrip (digits : List Char) (canonical : CanonicalDecimal digits) :
    Nat.toDigits 10 (Nat.ofDigitChars 10 digits 0) = digits := by
  cases digits with
  | nil => exact False.elim (canonical.nonempty rfl)
  | cons c rest =>
    by_cases zero : c = '0'
    · rw [canonical.leadingZero (congrArg some zero)]
      decide
    · have first := canonical.valid c (by simp)
      have bounds := digit_bounds c first
      have neq : c.toNat ≠ 48 := by
        intro equal
        apply zero
        exact Char.toNat_inj.mp equal
      have positive : 0 < c.toNat - '0'.toNat := by
        change 0 < c.toNat - 48
        omega
      have small : c.toNat - '0'.toNat < 10 := by
        change c.toNat - 48 < 10
        omega
      have suffix : ∀ digit ∈ rest, digit.isDigit = true := fun digit member =>
        canonical.valid digit (List.mem_cons_of_mem c member)
      simp only [Nat.ofDigitChars_cons, Nat.mul_zero, Nat.zero_add]
      rw [decimal_fold_digits _ _ suffix positive, Nat.toDigits_of_lt_base small, digit_char _ first]
      rfl

private theorem decimal_print_no_leading_zero (n : Nat) (positive : 0 < n) :
    (Nat.toDigits 10 n).head? ≠ some '0' := by
  induction n using Nat.base_induction 10 (by decide) with
  | single one small =>
    rw [Nat.toDigits_of_lt_base small]
    intro equal
    have value := congrArg Char.toNat (Option.some.inj equal)
    rw [Nat.toNat_digitChar_of_lt_ten small] at value
    change 48 + one = 48 at value
    omega
  | digit front last small frontPositive ih =>
    rw [← Nat.toDigits_append_toDigits (by decide) frontPositive small, List.head?_append]
    cases head : (Nat.toDigits 10 front).head? with
    | none => exact False.elim (Nat.toDigits_ne_nil (List.head?_eq_none_iff.mp head))
    | some first =>
      change some first ≠ some '0'
      simpa only [head] using ih frontPositive

/-- Every natural number prints in the unsigned grammar. -/
theorem decimal_print_canonical (n : Nat) : CanonicalDecimal (Nat.toDigits 10 n) := by
  refine ⟨Nat.toDigits_ne_nil, ?_, ?_⟩
  · intro digit member
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) member
  · intro zero
    by_cases nZero : n = 0
    · rw [nZero, Nat.toDigits_zero]
    · exact False.elim (decimal_print_no_leading_zero n (Nat.pos_of_ne_zero nZero) zero)

private theorem digit_not_underscore (c : Char) (digit : c.isDigit = true) : c ≠ '_' := by
  intro same
  rw [same] at digit
  contradiction

private theorem decimal_iteration (characters : List Char)
    (f : Char → (Option Bool × Bool) → Id (ForInStep (Option Bool × Bool)))
    (step : ∀ c ∈ characters, ∀ state, f c state = pure (.yield (none, true)))
    (state : Option Bool × Bool) :
    forIn characters state f = if characters = [] then state else (none, true) := by
  induction characters generalizing state with
  | nil => simp [List.forIn_nil, pure]
  | cons c rest ih =>
    rw [List.forIn_cons, step c (by simp) state]
    change forIn rest (none, true) f = _
    have next := ih (fun d member => step d (List.mem_cons_of_mem c member)) (none, true)
    rw [next]
    cases rest <;> rfl

private theorem all_digits_isNat (field : String) (canonical : CanonicalDecimal field.toList) :
    field.toSlice.isNat = true := by
  unfold String.Slice.isNat
  simp only [String.Slice.forIn_eq_forIn_toList, String.copy_toSlice]
  rw [decimal_iteration _ _ (fun digit member state => ?_)]
  · simp [canonical.nonempty, bind, pure, Id.run]
  · simp [digit_not_underscore digit (canonical.valid digit member), canonical.valid digit member]

private theorem decimal_fold_without_separators (characters : List Char) (value : Nat)
    (valid : ∀ digit ∈ characters, digit.isDigit = true) :
    characters.foldl (fun current c => if c = '_' then current
      else current * 10 + (c.toNat - '0'.toNat)) value =
    Nat.ofDigitChars 10 characters value := by
  induction characters generalizing value with
  | nil => simp
  | cons digit rest ih =>
    have noUnderscore := digit_not_underscore digit (valid digit (by simp))
    simp only [List.foldl_cons, Nat.ofDigitChars_cons, noUnderscore, ite_false, Nat.mul_comm value 10]
    exact ih _ (fun c member => valid c (List.mem_cons_of_mem _ member))

/-- The actual Lean string parser agrees with the unsigned decimal fold on canonical bytes. -/
theorem toNat_of_canonical (field : String) (canonical : CanonicalDecimal field.toList) :
    field.toNat? = some (Nat.ofDigitChars 10 field.toList 0) := by
  simp only [String.toNat?, String.Slice.toNat?, all_digits_isNat field canonical, ite_true,
    String.Slice.foldl_eq_foldl_toList, String.copy_toSlice]
  exact congrArg some (decimal_fold_without_separators field.toList 0 canonical.valid)

theorem startsWith_singleton_iff_head (field : String) (c : Char) :
    field.startsWith (String.singleton c) = true ↔ field.toList.head? = some c := by
  rw [String.startsWith_string_iff, String.toList_singleton, List.prefix_iff_eq_append, List.head?_eq_some_iff]
  constructor
  · intro equal
    exact ⟨field.toList.drop 1, equal.symm⟩
  · rintro ⟨tail, same⟩
    simp [same]

private theorem ascii_digit_utf8_size (digit : Char) (valid : digit.isDigit = true) :
    digit.utf8Size = 1 := by
  apply Char.utf8Size_eq_one_iff.mpr
  rw [UInt32.le_iff_toNat_le]
  have bounds := digit_bounds digit valid
  change digit.toNat ≤ 127
  omega

private theorem utf8_size_of_decimal_digits (digits : List Char) (valid : ∀ digit ∈ digits, digit.isDigit = true) :
    (String.ofList digits).utf8ByteSize = digits.length := by
  induction digits with
  | nil => rfl
  | cons digit rest ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
      ascii_digit_utf8_size digit (valid digit (by simp)),
      ih (fun c member => valid c (List.mem_cons_of_mem _ member))]
    simp [Nat.add_comm]

theorem print_decimal_capacity (n : Nat) (fits : n < 2 ^ 64) :
    (toString n).utf8ByteSize ≤ 20 := by
  rw [Nat.toString_eq_ofList_toDigits, utf8_size_of_decimal_digits _ (decimal_print_canonical n).valid]
  apply (Nat.length_toDigits_le_iff (by decide : 1 < 10) (by decide : 0 < 20)).mpr
  omega

theorem field_is_canonical_decimal (field : String) :
    (field.isEmpty || !field.toList.all Char.isDigit || (field.startsWith "0" && field != "0")) = false ↔
      CanonicalDecimal field.toList := by
  have first : field.startsWith "0" = true ↔ field.toList.head? = some '0' :=
    startsWith_singleton_iff_head field '0'
  have leading : (field.startsWith "0" && field != "0") = false ↔
      (field.toList.head? = some '0' → field.toList = ['0']) := by
    constructor
    · intro safe same
      rw [first.mpr same] at safe
      have eq : field = "0" := by simpa using safe
      rw [eq]
      rfl
    · intro safe
      cases starts : field.startsWith "0" with
      | false => simp
      | true =>
        have eq : field = "0" := String.toList_inj.mp (safe (first.mp starts))
        simp [eq]
  simp only [Bool.or_eq_false_iff, leading, String.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨present, digits⟩, zero⟩
    exact ⟨fun empty => present (String.toList_eq_nil_iff.mp empty),
      List.all_eq_true.mp (by simpa using digits), zero⟩
  · rintro ⟨present, digits, zero⟩
    exact ⟨⟨fun empty => present (String.toList_eq_nil_iff.mpr empty),
      by simpa using List.all_eq_true.mpr digits⟩, zero⟩

theorem canonical_decimal_reprints (field : String) (canonical : CanonicalDecimal field.toList) :
    field = toString (Nat.ofDigitChars 10 field.toList 0) := by
  apply String.toList_inj.mp
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, decimal_digits_roundtrip _ canonical]

theorem print_is_canonical_decimal (n : Nat) : CanonicalDecimal (toString n).toList := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  exact decimal_print_canonical n

end WireDecimal

private def unsigned (field : String) : Except Error Nat := do
  if field.isEmpty || !field.toList.all Char.isDigit || (field.startsWith "0" && field != "0") then
    throw .invalidWire
  if field.utf8ByteSize > 20 then throw .capacity
  let some n := field.toNat? | throw .invalidWire
  if n >= unsignedLimit then throw .capacity
  return n

private theorem unsigned_of_canonical_decimal (field : String) (canonical : WireDecimal.CanonicalDecimal field.toList) :
    unsigned field =
      if field.utf8ByteSize > 20 then .error .capacity
      else if unsignedLimit ≤ Nat.ofDigitChars 10 field.toList 0 then .error .capacity
      else .ok (Nat.ofDigitChars 10 field.toList 0) := by
  have good := (WireDecimal.field_is_canonical_decimal field).mpr canonical
  unfold unsigned
  simp only [good, Bool.false_eq_true, ite_false, WireDecimal.toNat_of_canonical field canonical]
  split
  · rfl
  · split <;> rfl

/-- The actual unsigned field reader accepts precisely the printed values in its word range. -/
theorem unsigned_eq_ok_iff (field : String) (value : Nat) :
    unsigned field = .ok value ↔ field = toString value ∧ value < 2 ^ 64 := by
  constructor
  · intro parsed
    have good : (field.isEmpty || !field.toList.all Char.isDigit ||
        (field.startsWith "0" && field != "0")) = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      have rejected : unsigned field = .error .invalidWire := by
        simp only [unsigned, bad, ite_true]
        rfl
      rw [rejected] at parsed
      cases parsed
    have canonical := (WireDecimal.field_is_canonical_decimal field).mp good
    rw [unsigned_of_canonical_decimal field canonical] at parsed
    split at parsed
    · cases parsed
    · split at parsed
      · cases parsed
      · rename_i fits
        have same := Except.ok.inj parsed
        subst value
        exact ⟨WireDecimal.canonical_decimal_reprints field canonical, Nat.lt_of_not_ge fits⟩
  · rintro ⟨rfl, fits⟩
    rw [unsigned_of_canonical_decimal _ (WireDecimal.print_is_canonical_decimal value)]
    have length : ¬20 < (toString value).utf8ByteSize :=
      Nat.not_lt_of_ge (WireDecimal.print_decimal_capacity value fits)
    have exactValue : Nat.ofDigitChars 10 (toString value).toList 0 = value := by
      rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.ofDigitChars_ten_toDigits]
    have within : ¬ unsignedLimit ≤ value := Nat.not_le_of_gt fits
    simp only [length, exactValue, within, ite_false]

private theorem coefficient_fits_iff (value : Int) :
    coefficientFits value = true ↔ -((2 : Int) ^ 63) ≤ value ∧ value < (2 : Int) ^ 63 := by
  simp only [coefficientFits, signedLimit, Bool.and_eq_true]
  exact ⟨fun ⟨lower, upper⟩ => ⟨of_decide_eq_true lower, of_decide_eq_true upper⟩,
    fun ⟨lower, upper⟩ => ⟨decide_eq_true lower, decide_eq_true upper⟩⟩

private def signedValue (field : String) : Except Error Int :=
  if field.startsWith "-" then
    (unsigned (field.drop 1).toString).bind (fun magnitude =>
      if magnitude == 0 then .error .invalidWire else .ok (-Int.ofNat magnitude))
  else (unsigned field).map Int.ofNat

private def signed (field : String) : Except Error Int :=
  (signedValue field).bind (fun value =>
    if coefficientFits value then .ok value else .error .capacity)

private theorem wire_drop_first (field : String) (c : Char)
    (hasPrefix : field.startsWith (String.singleton c) = true) :
    field = String.singleton c ++ (field.drop 1).toString := by
  obtain ⟨rest, shape⟩ := List.head?_eq_some_iff.mp
    ((WireDecimal.startsWith_singleton_iff_head field c).mp hasPrefix)
  apply String.toList_inj.mp
  have dropped := String.toList_copy_drop (s := field) (n := 1)
  change (field.drop 1).toString.toList = field.toList.drop 1 at dropped
  simp only [String.toList_append, String.toList_singleton, List.singleton_append, dropped, shape, List.drop_succ_cons,
    List.drop_zero]

private theorem wire_prepend_char (c : Char) (rest : String) :
    (String.singleton c ++ rest).startsWith (String.singleton c) = true ∧
      ((String.singleton c ++ rest).drop 1).toString = rest := by
  constructor
  · apply (WireDecimal.startsWith_singleton_iff_head _ c).mpr
    simp [String.toList_append]
  · apply String.toList_inj.mp
    have dropped := String.toList_copy_drop (s := String.singleton c ++ rest) (n := 1)
    change ((String.singleton c ++ rest).drop 1).toString.toList = (String.singleton c ++ rest).toList.drop 1 at dropped
    rw [dropped]
    simp [String.toList_append]

private theorem negative_decimal_print (magnitude : Nat) (positive : magnitude ≠ 0) :
    toString (-Int.ofNat magnitude) = "-" ++ toString magnitude := by
  cases magnitude with
  | zero => contradiction
  | succ smaller => rfl

private theorem natural_decimal_without_minus (n : Nat) : (toString n).startsWith "-" = false := by
  apply Bool.eq_false_iff.mpr
  intro negative
  obtain ⟨rest, shape⟩ := List.head?_eq_some_iff.mp
    ((WireDecimal.startsWith_singleton_iff_head (toString n) '-').mp negative)
  have digit := (WireDecimal.print_is_canonical_decimal n).valid '-' (by rw [shape]; simp)
  contradiction

private theorem signedValue_negative (field : String) (negative : field.startsWith "-" = true) :
    signedValue field = (unsigned (field.drop 1).toString).bind (fun magnitude =>
      if magnitude == 0 then .error .invalidWire else .ok (-Int.ofNat magnitude)) := by
  unfold signedValue
  split
  · rfl
  · contradiction

private theorem signedValue_nonnegative (field : String) (nonnegative : field.startsWith "-" = false) :
    signedValue field = (unsigned field).map Int.ofNat := by
  simp only [signedValue, nonnegative, Bool.false_eq_true, ite_false]

private theorem signedValue_eq_ok_iff (field : String) (value : Int) :
    signedValue field = .ok value ↔ field = toString value ∧ value.natAbs < 2 ^ 64 := by
  constructor
  · intro parsed
    by_cases negative : field.startsWith "-" = true
    · rw [signedValue_negative field negative] at parsed
      cases contents : unsigned (field.drop 1).toString with
      | error failure =>
        rw [contents] at parsed
        change (.error failure : Except Error Int) = .ok value at parsed
        cases parsed
      | ok magnitude =>
        rw [contents] at parsed
        change (if magnitude == 0 then Except.error Error.invalidWire else Except.ok (-Int.ofNat magnitude)) =
          Except.ok value at parsed
        split at parsed
        · cases parsed
        · rename_i nonzero
          have positive : magnitude ≠ 0 := fun zero => nonzero (by rw [zero]; rfl)
          obtain ⟨digits, fits⟩ := (unsigned_eq_ok_iff _ _).mp contents
          rw [← Except.ok.inj parsed, negative_decimal_print magnitude positive, Int.natAbs_neg]
          exact ⟨(wire_drop_first field '-' negative).trans (congrArg (String.append "-") digits), fits⟩
    · rw [signedValue_nonnegative field (Bool.eq_false_iff.mpr negative)] at parsed
      cases contents : unsigned field with
      | error failure =>
        rw [contents] at parsed
        change (.error failure : Except Error Int) = .ok value at parsed
        cases parsed
      | ok magnitude =>
        rw [contents] at parsed
        change Except.ok (Int.ofNat magnitude) = .ok value at parsed
        rw [← Except.ok.inj parsed]
        exact (unsigned_eq_ok_iff field magnitude).mp contents
  · rintro ⟨rfl, fits⟩
    cases value with
    | ofNat magnitude =>
      change signedValue (toString magnitude) = .ok (Int.ofNat magnitude)
      have parsed := (unsigned_eq_ok_iff (toString magnitude) magnitude).mpr ⟨rfl, fits⟩
      rw [signedValue_nonnegative _ (natural_decimal_without_minus magnitude), parsed]
      rfl
    | negSucc smaller =>
      let magnitude := smaller + 1
      change signedValue (String.singleton '-' ++ toString magnitude) = .ok (Int.negSucc smaller)
      obtain ⟨negative, removed⟩ := wire_prepend_char '-' (toString magnitude)
      have parsed := (unsigned_eq_ok_iff (toString magnitude) magnitude).mpr ⟨rfl, fits⟩
      rw [signedValue_negative _ negative, removed, parsed]
      change (if magnitude == 0 then Except.error Error.invalidWire else Except.ok (-Int.ofNat magnitude)) =
        Except.ok (Int.negSucc smaller)
      have nonzero : (magnitude == 0) = false := by simp [magnitude]
      simp only [nonzero, Bool.false_eq_true, ite_false]
      rfl

/-- The actual coefficient field reader accepts precisely the signed printed values in range. -/
theorem signed_eq_ok_iff (field : String) (value : Int) :
    signed field = .ok value ↔
      field = toString value ∧ -((2 : Int) ^ 63) ≤ value ∧ value < (2 : Int) ^ 63 := by
  constructor
  · intro parsed
    cases contents : signedValue field with
    | error failure =>
      simp only [signed, contents, Except.bind] at parsed
      cases parsed
    | ok n =>
      have fits : coefficientFits n = true := by
        cases allowed : coefficientFits n with
        | true => rfl
        | false =>
          have bad : signed field = .error .capacity := by
            simp only [signed, contents, Except.bind, allowed, Bool.false_eq_true, ite_false]
          rw [bad] at parsed
          cases parsed
      have same : n = value := by
        simpa only [signed, contents, Except.bind, fits, ite_true, Except.ok.injEq] using parsed
      subst value
      exact ⟨((signedValue_eq_ok_iff field n).mp contents).1, (coefficient_fits_iff n).mp fits⟩
  · rintro ⟨rfl, range⟩
    have magnitude : value.natAbs < 2 ^ 64 := by omega
    have parsed := (signedValue_eq_ok_iff (toString value) value).mpr ⟨rfl, magnitude⟩
    have fits := (coefficient_fits_iff value).mpr range
    simp only [signed, parsed, Except.bind, fits, ite_true]

private def validateWireTerm (phase : Phase) (coefficient : Coefficient) : Except Error Term :=
  if max phase.exponent coefficient.exponent > maxExponent then .error .capacity
  else if !phase.valid || !coefficient.valid then .error .invalidWire
  else .ok ⟨phase, coefficient⟩

private def splitWireFields (field : String) (separator : Char) : List String :=
  (field.split separator).toList.map String.Slice.copy

/-- A single-character split preserves the original message, including empty fields. -/
private theorem rejoin_wire_fields (field : String) (separator : Char) :
    String.intercalate (String.singleton separator) (splitWireFields field separator) = field := by
  apply String.toList_inj.mp
  simp only [splitWireFields, String.toList_intercalate, String.toList_singleton,
    String.toList_split_char, List.map_map, Function.comp_def, String.toList_ofList]
  change [separator].intercalate ((field.toList.splitOn separator).map id) = field.toList
  rw [List.map_id, List.intercalate_splitOn]

/-- Joining fields and then splitting is exact when no field contains the separator. -/
private theorem split_joined_fields (fields : List String) (separator : Char)
    (nonempty : fields ≠ []) (safe : ∀ field ∈ fields, separator ∉ field.toList) :
    splitWireFields (String.intercalate (String.singleton separator) fields) separator = fields := by
  simp only [splitWireFields, String.toList_split_intercalate safe, nonempty, ite_false]

private theorem wire_endsWith_singleton (body : String) (c : Char) :
    (body ++ String.singleton c).endsWith c = true :=
  String.endsWith_char_iff_exists_append.mpr ⟨body, rfl⟩

private theorem wire_dropEnd_singleton (body : String) (c : Char) :
    ((body ++ String.singleton c).dropEnd 1).toString = body := by
  apply String.toList_inj.mp
  have dropped := String.toList_copy_dropEnd (s := body ++ String.singleton c) (n := 1)
  change ((body ++ String.singleton c).dropEnd 1).toString.toList =
    (body ++ String.singleton c).toList.take ((body ++ String.singleton c).toList.length - 1) at dropped
  rw [dropped]
  simp

private theorem wire_recover_suffix (wire : String) (c : Char)
    (ending : wire.endsWith c = true) :
    (wire.dropEnd 1).toString ++ String.singleton c = wire := by
  obtain ⟨body, rfl⟩ := String.endsWith_char_iff_exists_append.mp ending
  rw [wire_dropEnd_singleton]

private def parseTerm (line : String) : Except Error Term := do
  let [phaseNum, phaseExp, coeffNum, coeffExp] := splitWireFields line ' ' | throw .invalidWire
  let phase := ⟨← unsigned phaseNum, ← unsigned phaseExp⟩
  let coeff := ⟨← signed coeffNum, ← unsigned coeffExp⟩
  validateWireTerm phase coeff

private def wireTermFields (term : Term) : List String :=
  [toString term.phase.numerator, toString term.phase.exponent,
    toString term.coefficient.numerator, toString term.coefficient.exponent]

private def renderWireTerm (term : Term) : String :=
  String.intercalate (String.singleton ' ') (wireTermFields term)

structure WireTermValid (term : Term) : Prop where
  phaseNumerator : term.phase.numerator < 2 ^ 64
  exponents : max term.phase.exponent term.coefficient.exponent ≤ 1000000
  coefficient : -((2 : Int) ^ 63) ≤ term.coefficient.numerator ∧ term.coefficient.numerator < (2 : Int) ^ 63
  phaseCanonical : term.phase.valid = true
  coefficientCanonical : term.coefficient.valid = true

private theorem numeric_digits_exclude (n : Nat) (delim : Char) (notDigit : delim.isDigit = false) :
    delim ∉ (toString n).toList := by
  intro member
  have impossible := (WireDecimal.print_is_canonical_decimal n).valid delim member
  rw [notDigit] at impossible
  contradiction

private theorem signed_digits_exclude (n : Int) (delim : Char) (notDigit : delim.isDigit = false)
    (notSign : delim ≠ '-') : delim ∉ (toString n).toList := by
  cases n with
  | ofNat magnitude => exact numeric_digits_exclude _ _ notDigit
  | negSucc smaller =>
    change delim ∉ ("-" ++ toString (smaller + 1)).toList
    simp only [String.toList_append, List.mem_append]
    exact fun found => found.elim (fun sign => notSign (List.mem_singleton.mp sign))
      (numeric_digits_exclude _ _ notDigit)

private theorem split_rendered_wire_term (term : Term) :
    splitWireFields (renderWireTerm term) ' ' = wireTermFields term := by
  unfold renderWireTerm
  apply split_joined_fields
  · simp [wireTermFields]
  · intro field member
    simp only [wireTermFields, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact numeric_digits_exclude _ _ (by decide)
    · exact numeric_digits_exclude _ _ (by decide)
    · exact signed_digits_exclude _ _ (by decide) (by decide)
    · exact numeric_digits_exclude _ _ (by decide)

private theorem validateWireTerm_eq_ok_iff (phase : Phase) (coefficient : Coefficient) (term : Term) :
    validateWireTerm phase coefficient = .ok term ↔
      term = ⟨phase, coefficient⟩ ∧ max phase.exponent coefficient.exponent ≤ 1000000 ∧
        phase.valid = true ∧ coefficient.valid = true := by
  unfold validateWireTerm maxExponent
  by_cases fits : max phase.exponent coefficient.exponent ≤ 1000000
  · have notWide : ¬ 1000000 < max phase.exponent coefficient.exponent := Nat.not_lt_of_ge fits
    simp only [notWide, ite_false, fits, true_and]
    cases phase.valid <;> cases coefficient.valid <;> simp [eq_comm]
  · have wide : 1000000 < max phase.exponent coefficient.exponent := Nat.lt_of_not_ge fits
    simp [wide, fits]

/-- The actual line reader accepts exactly a canonical term's rendering and preserves the term. -/
theorem parseTerm_eq_ok_iff (line : String) (term : Term) :
    parseTerm line = .ok term ↔ line = renderWireTerm term ∧ WireTermValid term := by
  constructor
  · intro parsed
    unfold parseTerm at parsed
    split at parsed
    · rename_i phaseNum phaseExp coeffNum coeffExp fields
      cases numerator : unsigned phaseNum with
      | error error => simp [numerator, bind, Except.bind] at parsed
      | ok p =>
        cases exponent : unsigned phaseExp with
        | error error => simp [numerator, exponent, bind, Except.bind] at parsed
        | ok e =>
          cases coefficient : signed coeffNum with
          | error error => simp [numerator, exponent, coefficient, bind, Except.bind] at parsed
          | ok n =>
            cases scale : unsigned coeffExp with
            | error error => simp [numerator, exponent, coefficient, scale, bind, Except.bind] at parsed
            | ok k =>
              simp only [numerator, exponent, coefficient, scale, bind, Except.bind] at parsed
              obtain ⟨rfl, exponentLimit, validPhase, validCoefficient⟩ :=
                (validateWireTerm_eq_ok_iff _ _ term).mp parsed
              obtain ⟨pField, pFits⟩ := (unsigned_eq_ok_iff _ _).mp numerator
              have eField := ((unsigned_eq_ok_iff _ _).mp exponent).1
              obtain ⟨nField, nFits⟩ := (signed_eq_ok_iff _ _).mp coefficient
              have kField := ((unsigned_eq_ok_iff _ _).mp scale).1
              refine ⟨?_, ⟨pFits, exponentLimit, nFits, validPhase, validCoefficient⟩⟩
              have rebuilt := rejoin_wire_fields line ' '
              rw [fields, pField, eField, nField, kField] at rebuilt
              exact rebuilt.symm
    · cases parsed
  · rintro ⟨rfl, valid⟩
    have numerator := (unsigned_eq_ok_iff _ _).mpr ⟨rfl, valid.phaseNumerator⟩
    have pBound := Nat.le_trans (Nat.le_max_left _ _) valid.exponents
    have exponent := (unsigned_eq_ok_iff _ _).mpr ⟨rfl, show term.phase.exponent < 2 ^ 64 by omega⟩
    have coefficient := (signed_eq_ok_iff _ _).mpr ⟨rfl, valid.coefficient⟩
    have kBound := Nat.le_trans (Nat.le_max_right _ _) valid.exponents
    have scale := (unsigned_eq_ok_iff _ _).mpr ⟨rfl, show term.coefficient.exponent < 2 ^ 64 by omega⟩
    unfold parseTerm
    rw [split_rendered_wire_term]
    simp only [wireTermFields, numerator, exponent, coefficient, scale, bind, Except.bind]
    exact (validateWireTerm_eq_ok_iff _ _ _).mpr ⟨by cases term; rfl, valid.exponents,
      valid.phaseCanonical, valid.coefficientCanonical⟩

private def parseTermsStep (reversed : List Term) (line : String) : Except Error (List Term) :=
  match parseTerm line with
  | .error error => .error error
  | .ok term =>
    if reversed.head?.any (fun previous => phaseOrder previous.phase term.phase != .lt)
    then .error .invalidWire
    else .ok (term :: reversed)

private def parseTerms (lines : List String) : Except Error (List Term) :=
  (lines.foldlM parseTermsStep []).map List.reverse

private theorem phaseOrder_lt_trans (first middle last : Phase)
    (left : phaseOrder first middle = .lt) (right : phaseOrder middle last = .lt) :
    phaseOrder first last = .lt := by
  let level := max first.exponent (max middle.exponent last.exponent)
  have firstFits : first.exponent ≤ level + 1 := by dsimp [level]; omega
  have middleFits : middle.exponent ≤ level + 1 := by dsimp [level]; omega
  have lastFits : last.exponent ≤ level + 1 := by dsimp [level]; omega
  rw [phaseOrder_numeratorAtLevel _ _ level firstFits middleFits] at left
  rw [phaseOrder_numeratorAtLevel _ _ level middleFits lastFits] at right
  rw [phaseOrder_numeratorAtLevel _ _ level firstFits lastFits]
  exact Nat.compare_eq_lt.mpr (Nat.lt_trans (Nat.compare_eq_lt.mp left) (Nat.compare_eq_lt.mp right))

private def ReversedCanonical (terms : List Term) : Prop :=
  (∀ term ∈ terms, WireTermValid term) ∧
    terms.Pairwise (fun later earlier => phaseOrder earlier.phase later.phase = .lt)

private theorem parseTermsStep_canonical (line : String) (input output : List Term)
    (canonical : ReversedCanonical input) (parsed : parseTermsStep input line = .ok output) :
    ReversedCanonical output := by
  unfold parseTermsStep at parsed
  split at parsed
  · cases parsed
  · rename_i term actual
    split at parsed
    · cases parsed
    · rename_i accepted
      cases parsed
      refine ⟨fun earlier found => ?_, List.pairwise_cons.mpr ⟨?_, canonical.2⟩⟩
      · rcases List.mem_cons.mp found with rfl | member
        · exact ((parseTerm_eq_ok_iff line _).mp actual).2
        · exact canonical.1 earlier member
      · cases input with
        | nil => simp
        | cons previous tail =>
          have ordered : phaseOrder previous.phase term.phase = .lt := by
            simpa [bne_iff_ne] using accepted
          intro earlier found
          rcases List.mem_cons.mp found with rfl | member
          · exact ordered
          · exact phaseOrder_lt_trans earlier.phase previous.phase term.phase
              (List.rel_of_pairwise_cons canonical.2 member) ordered

private theorem parseTerms_fold_canonical (lines : List String) (input output : List Term)
    (canonical : ReversedCanonical input)
    (parsed : lines.foldlM parseTermsStep input = .ok output) : ReversedCanonical output := by
  induction lines generalizing input with
  | nil =>
    cases parsed
    exact canonical
  | cons line rest ih =>
    rw [List.foldlM_cons] at parsed
    cases step : parseTermsStep input line with
    | error error => simp [step, bind, Except.bind] at parsed
    | ok next =>
      simp only [step, bind, Except.bind] at parsed
      exact ih next (parseTermsStep_canonical line input next canonical step) parsed

private theorem parseTerms_checked (lines : List String) (terms : List Term)
    (parsed : parseTerms lines = .ok terms) :
    (Scalar.mk terms).Canonical ∧ ∀ term ∈ terms, WireTermValid term := by
  unfold parseTerms at parsed
  cases folded : lines.foldlM parseTermsStep [] with
  | error error => simp [folded, Except.map] at parsed
  | ok reversed =>
    simp only [folded, Except.map] at parsed
    cases parsed
    have canonical := parseTerms_fold_canonical lines [] reversed (by simp [ReversedCanonical]) folded
    have valid term (found : term ∈ reversed.reverse) :=
      canonical.1 term (List.mem_reverse.mp found)
    exact ⟨⟨fun term found => ⟨(valid term found).phaseCanonical, (valid term found).coefficientCanonical⟩,
      List.pairwise_reverse.mpr canonical.2⟩, valid⟩

private theorem parseTerms_fold_rendered (lines : List String) (input output : List Term)
    (parsed : lines.foldlM parseTermsStep input = .ok output) :
    output.reverse.map renderWireTerm = input.reverse.map renderWireTerm ++ lines := by
  induction lines generalizing input with
  | nil =>
    cases parsed
    simp
  | cons line rest ih =>
    rw [List.foldlM_cons] at parsed
    cases one : parseTerm line with
    | error failure => simp [parseTermsStep, one, bind, Except.bind] at parsed
    | ok term =>
      by_cases disorder : input.head?.any
          (fun previous => phaseOrder previous.phase term.phase != .lt) = true
      · simp [parseTermsStep, one, disorder, bind, Except.bind] at parsed
      · simp only [parseTermsStep, one, disorder, bind, Except.bind] at parsed
        have spelling := ((parseTerm_eq_ok_iff line term).mp one).1
        rw [ih (term :: input) parsed, List.reverse_cons, List.map_append]
        simp [spelling]

private theorem parseTerms_rendered (lines : List String) (terms : List Term)
    (parsed : parseTerms lines = .ok terms) :
    terms.map renderWireTerm = lines := by
  unfold parseTerms at parsed
  cases folded : lines.foldlM parseTermsStep [] with
  | error failure => simp [folded, Except.map] at parsed
  | ok reversed =>
    simp only [folded, Except.map] at parsed
    cases parsed
    simpa using parseTerms_fold_rendered lines [] reversed folded

private def decodeLines (wire : String) : Except Error (List String) :=
  if wire.utf8ByteSize > maxWireBytes then .error .capacity
  else if !wire.endsWith '\n' then .error .invalidWire
  else match splitWireFields (wire.dropEnd 1).toString '\n' with
    | version :: countField :: lines =>
      if version != wireVersion then .error .invalidWire
      else (unsigned countField).bind fun count =>
        if count > maxTerms then .error .capacity
        else if lines.length != count then .error .invalidWire
        else .ok lines
    | _ => .error .invalidWire

def decode (wire : String) : Except Error Scalar := do
  let lines ← decodeLines wire
  return ⟨← parseTerms lines⟩

/-- Decode canonical `rinfty-sparse-v1` bytes, checking length before UTF-8 and fields. -/
def decodeBytes (wire : ByteArray) : Except Error Scalar :=
  if wire.size > maxWireBytes then .error .capacity
  else match String.fromUTF8? wire with
    | some text => decode text
    | none => .error .invalidWire

/-- The decoder rejects oversized input before parsing any fields. -/
theorem decode_refuses_oversized (wire : String) (oversized : 256 * 1024 < wire.utf8ByteSize) :
    decode wire = .error .capacity := by
  have limit : maxWireBytes < wire.utf8ByteSize := oversized
  simp [decode, decodeLines, limit, bind, Except.bind] <;> rfl

private theorem decode_parts (wire : String) (scalar : Scalar) (decoded : decode wire = .ok scalar) :
    ∃ lines, decodeLines wire = .ok lines ∧ parseTerms lines = .ok scalar.terms := by
  cases framing : decodeLines wire with
  | error failure => simp [decode, framing, bind, Except.bind] at decoded
  | ok lines =>
    cases payload : parseTerms lines with
    | error failure => simp [decode, framing, payload, bind, Except.bind] at decoded
    | ok terms =>
      have result : Scalar.mk terms = scalar := by
        simpa [decode, framing, payload, bind, Except.bind, pure, Except.pure] using decoded
      subst scalar
      exact ⟨lines, rfl, payload⟩

/-- Every successful decode produces a canonical stored term list. -/
theorem decode_canonical (wire : String) (scalar : Scalar) (decoded : decode wire = .ok scalar) :
    scalar.Canonical := by
  obtain ⟨lines, _, payload⟩ := decode_parts wire scalar decoded
  simpa using (parseTerms_checked lines scalar.terms payload).1

private def wireFields (scalar : Scalar) : List String :=
  wireVersion :: toString scalar.terms.length :: scalar.terms.map renderWireTerm

def encode (scalar : Scalar) : String :=
  String.join ((wireFields scalar).map (· ++ "\n"))

/-- Encode this scalar as canonical `rinfty-sparse-v1` ASCII bytes. -/
def encodeBytes (scalar : Scalar) : ByteArray := (encode scalar).toUTF8

private theorem join_wire_lines (first : String) (rest : List String) :
    String.join ((first :: rest).map (· ++ "\n")) =
      String.intercalate (String.singleton '\n') (first :: rest) ++ String.singleton '\n' := by
  induction rest generalizing first with
  | nil => simp
  | cons next rest ih =>
    rw [List.map_cons, String.join_cons, String.intercalate_cons_cons, ih]
    simp only [String.append_assoc]
    rfl

private theorem decodeLines_rendered (wire : String) (lines : List String)
    (parsed : decodeLines wire = .ok lines) :
    (wire = String.intercalate (String.singleton '\n') (wireVersion :: toString lines.length :: lines)
      ++ String.singleton '\n') ∧ lines.length ≤ maxTerms := by
  unfold decodeLines at parsed
  split at parsed
  · cases parsed
  · split at parsed
    · cases parsed
    · rename_i ending
      have lf : wire.endsWith '\n' = true := by simpa using ending
      split at parsed
      · rename_i version countField rest fields
        split at parsed
        · cases parsed
        · rename_i versionMatches
          have versionOk : version = wireVersion := by simpa [bne_iff_ne] using versionMatches
          cases readCount : unsigned countField with
          | error failure => simp [readCount, Except.bind] at parsed
          | ok count =>
            simp only [readCount, Except.bind] at parsed
            split at parsed
            · cases parsed
            · rename_i countBound
              split at parsed
              · cases parsed
              · rename_i lengthMatches
                have lengthOk : rest.length = count := by simpa [bne_iff_ne] using lengthMatches
                have countSpelling := ((unsigned_eq_ok_iff countField count).mp readCount).1
                have equalLines : rest = lines := Except.ok.inj parsed
                subst lines
                refine ⟨?_, lengthOk ▸ Nat.ge_of_not_lt countBound⟩
                rw [← wire_recover_suffix wire '\n' lf,
                  ← rejoin_wire_fields (wire.dropEnd 1).toString '\n', fields,
                  versionOk, countSpelling, lengthOk]
      · cases parsed

/-- Successful decoding preserves every byte of the canonical message. -/
theorem encode_of_decode (wire : String) (scalar : Scalar) (decoded : decode wire = .ok scalar) :
    encode scalar = wire := by
  obtain ⟨lines, framing, payload⟩ := decode_parts wire scalar decoded
  have rendered := parseTerms_rendered lines scalar.terms payload
  have lengthEq : scalar.terms.length = lines.length := by
    simpa using congrArg List.length rendered
  simp only [encode, wireFields, join_wire_lines]
  rw [lengthEq, rendered]
  exact (decodeLines_rendered wire lines framing).1.symm

private theorem parseTerms_fold_encoded (terms input : List Term)
    (valid : ∀ term ∈ terms, WireTermValid term)
    (ordered : (input.reverse ++ terms).Pairwise (fun a b => phaseOrder a.phase b.phase = .lt)) :
    (terms.map renderWireTerm).foldlM parseTermsStep input = .ok (terms.reverse ++ input) := by
  induction terms generalizing input with
  | nil => rfl
  | cons term rest ih =>
    have rendered : parseTerm (renderWireTerm term) = .ok term :=
      (parseTerm_eq_ok_iff _ _).mpr ⟨rfl, valid term (by simp)⟩
    have step : parseTermsStep input (renderWireTerm term) = .ok (term :: input) := by
      cases input with
      | nil => simp [parseTermsStep, rendered]
      | cons previous tail =>
        have before := (List.pairwise_append.mp ordered).2.2 previous (by simp) term (by simp)
        simp [parseTermsStep, rendered, before]
    have nextOrdered : ((term :: input).reverse ++ rest).Pairwise
        (fun a b => phaseOrder a.phase b.phase = .lt) := by
      simpa using ordered
    have folded := ih (term :: input)
      (fun later member => valid later (List.mem_cons_of_mem term member)) nextOrdered
    simp only [List.map_cons, List.foldlM_cons, step, bind, Except.bind, folded, List.reverse_cons,
      List.append_assoc, List.singleton_append]

private theorem parseTerms_encoded (scalar : Scalar)
    (valid : ∀ term ∈ scalar.terms, WireTermValid term)
    (canonical : scalar.Canonical) :
    parseTerms (scalar.terms.map renderWireTerm) = .ok scalar.terms := by
  have ordered : (([] : List Term).reverse ++ scalar.terms).Pairwise
      (fun a b => phaseOrder a.phase b.phase = .lt) := by
    simpa using canonical.2
  simp [parseTerms, parseTerms_fold_encoded scalar.terms [] valid ordered, Except.map]

private theorem decimal_byte_bound (n digits : Nat) (positive : 0 < digits) (fits : n < 10 ^ digits) :
    (toString n).utf8ByteSize ≤ digits := by
  rw [Nat.toString_eq_ofList_toDigits, WireDecimal.utf8_size_of_decimal_digits _
    (WireDecimal.decimal_print_canonical n).valid]
  exact (Nat.length_toDigits_le_iff (by decide : 1 < 10) positive).mpr fits

private theorem signed_byte_bound (n : Int) (fits : n.natAbs < 2 ^ 64) :
    (toString n).utf8ByteSize ≤ 21 := by
  cases n with
  | ofNat magnitude =>
    exact Nat.le_trans (WireDecimal.print_decimal_capacity magnitude fits) (by decide)
  | negSucc smaller =>
    change ("-" ++ toString (smaller + 1)).utf8ByteSize ≤ 21
    rw [String.utf8ByteSize_append]
    have bytes := WireDecimal.print_decimal_capacity (smaller + 1) fits
    change 1 + (toString (smaller + 1)).utf8ByteSize ≤ 21
    omega

private theorem renderedTerm_byte_bound (term : Term) (valid : WireTermValid term) :
    (renderWireTerm term).utf8ByteSize ≤ 58 := by
  have p := WireDecimal.print_decimal_capacity _ valid.phaseNumerator
  have phaseBound := Nat.le_trans (Nat.le_max_left _ _) valid.exponents
  have coeffBound := Nat.le_trans (Nat.le_max_right _ _) valid.exponents
  have e := decimal_byte_bound term.phase.exponent 7 (by decide) (by omega)
  have k := decimal_byte_bound term.coefficient.exponent 7 (by decide) (by omega)
  obtain ⟨lower, upper⟩ := valid.coefficient
  have n := signed_byte_bound term.coefficient.numerator (by omega)
  simp only [renderWireTerm, wireTermFields, String.intercalate_cons_cons, String.intercalate_singleton,
    String.utf8ByteSize_append]
  change ((toString term.phase.numerator).utf8ByteSize + 1 +
    ((toString term.phase.exponent).utf8ByteSize + 1 +
      ((toString term.coefficient.numerator).utf8ByteSize + 1 +
        (toString term.coefficient.exponent).utf8ByteSize))) ≤ 58
  omega

private theorem renderedTerm_excludes_lf (term : Term) : '\n' ∉ (renderWireTerm term).toList := by
  simp only [renderWireTerm, wireTermFields, String.intercalate_cons_cons, String.intercalate_singleton,
    String.toList_append, List.mem_append]
  have natural (n : Nat) := numeric_digits_exclude n '\n' (by decide)
  have signedNumerator := signed_digits_exclude term.coefficient.numerator '\n' (by decide) (by decide)
  have space : '\n' ∉ (String.singleton ' ').toList := by decide
  simp only [not_or]
  exact ⟨⟨natural _, space⟩, ⟨⟨natural _, space⟩, ⟨⟨signedNumerator, space⟩, natural _⟩⟩⟩

private theorem renderedTerms_byte_bound (terms : List Term) (valid : ∀ term ∈ terms, WireTermValid term) :
    (String.join (terms.map fun term => renderWireTerm term ++ "\n")).utf8ByteSize ≤ 59 * terms.length := by
  induction terms with
  | nil => decide
  | cons term rest ih =>
    have first := renderedTerm_byte_bound term (valid term (by simp))
    have other := ih (fun later member => valid later (List.mem_cons_of_mem term member))
    simp only [List.map_cons, String.join_cons, String.utf8ByteSize_append, List.length_cons]
    change (renderWireTerm term).utf8ByteSize + 1 +
      (String.join (rest.map fun term => renderWireTerm term ++ "\n")).utf8ByteSize ≤ 59 * (rest.length + 1)
    omega

private theorem encode_byte_bound (scalar : Scalar) (capacity : scalar.terms.length ≤ maxTerms)
    (valid : ∀ term ∈ scalar.terms, WireTermValid term) : (encode scalar).utf8ByteSize ≤ maxWireBytes := by
  have termBytes := renderedTerms_byte_bound scalar.terms valid
  have lengthBound : scalar.terms.length ≤ 4096 := capacity
  have countBytes := WireDecimal.print_decimal_capacity scalar.terms.length (by omega)
  simp only [encode, wireFields, List.map_cons, String.join_cons, String.utf8ByteSize_append,
    List.map_map, Function.comp_def]
  change 16 + 1 + ((toString scalar.terms.length).utf8ByteSize + 1 +
    (String.join (scalar.terms.map fun term => renderWireTerm term ++ "\n")).utf8ByteSize) ≤ 256 * 1024
  omega

private theorem split_encoded_body (scalar : Scalar) :
    splitWireFields ((encode scalar).dropEnd 1).toString '\n' = wireFields scalar := by
  have encoded : encode scalar =
      String.intercalate (String.singleton '\n') (wireFields scalar) ++ String.singleton '\n' :=
    join_wire_lines wireVersion _
  rw [encoded, wire_dropEnd_singleton, split_joined_fields]
  · simp [wireFields]
  · intro field member
    simp only [wireFields, List.mem_cons, List.mem_map] at member
    rcases member with rfl | rfl | ⟨term, _, rfl⟩
    · decide
    · exact numeric_digits_exclude scalar.terms.length '\n' (by decide)
    · exact renderedTerm_excludes_lf term

private theorem decodeLines_encoded (scalar : Scalar) (capacity : scalar.terms.length ≤ maxTerms)
    (valid : ∀ term ∈ scalar.terms, WireTermValid term) :
    decodeLines (encode scalar) = .ok (scalar.terms.map renderWireTerm) := by
  have bytes := Nat.not_lt_of_ge (encode_byte_bound scalar capacity valid)
  have countFits : scalar.terms.length < 2 ^ 64 := by
    have bound : scalar.terms.length ≤ 4096 := capacity
    omega
  have count := (unsigned_eq_ok_iff _ scalar.terms.length).mpr ⟨rfl, countFits⟩
  have encoded : encode scalar =
      String.intercalate (String.singleton '\n') (wireFields scalar) ++ String.singleton '\n' :=
    join_wire_lines wireVersion _
  have ending : (encode scalar).endsWith '\n' = true := by
    rw [encoded]
    exact wire_endsWith_singleton _ _
  unfold decodeLines
  rw [split_encoded_body]
  simp only [bytes, ite_false, ending, Bool.not_true, Bool.false_eq_true, wireFields,
    bne_self_eq_false, count, Except.bind, Nat.not_lt_of_ge capacity, List.length_map]

/-- Every scalar in the canonical bounded wire profile decodes from its encoding exactly. -/
theorem decode_encode (scalar : Scalar) (capacity : scalar.terms.length ≤ maxTerms)
    (valid : ∀ term ∈ scalar.terms, WireTermValid term) (canonical : scalar.Canonical) :
    decode (encode scalar) = .ok scalar := by
  have framing := decodeLines_encoded scalar capacity valid
  have payload := parseTerms_encoded scalar valid canonical
  cases scalar
  simp only [decode, framing, payload, bind, Except.bind, pure, Except.pure]

/-- Encoded bytes decode to the original scalar throughout the canonical bounded profile. -/
theorem decodeBytes_encodeBytes (scalar : Scalar) (capacity : scalar.terms.length ≤ maxTerms)
    (valid : ∀ term ∈ scalar.terms, WireTermValid term) (canonical : scalar.Canonical) :
    decodeBytes (encodeBytes scalar) = .ok scalar := by
  have byteBound : (encodeBytes scalar).size ≤ maxWireBytes := encode_byte_bound scalar capacity valid
  have utf8 (text : String) : String.fromUTF8? text.toUTF8 = some text := by
    simp only [String.toUTF8_eq_toByteArray, String.fromUTF8?]
    split
    · cases text
      rfl
    · exact False.elim (‹¬ _› text.isValidUTF8)
  unfold decodeBytes
  split
  · exact False.elim ((Nat.not_lt.mpr byteBound) ‹_ < _›)
  · have parsed : String.fromUTF8? (encodeBytes scalar) = some (encode scalar) := utf8 _
    rw [parsed]
    exact decode_encode scalar capacity valid canonical

/-- Wire acceptance is exactly the canonical rendering of a scalar in the bounded profile. -/
theorem decode_eq_ok_iff (wire : String) (scalar : Scalar) :
    decode wire = .ok scalar ↔
      wire = encode scalar ∧ scalar.terms.length ≤ maxTerms ∧ scalar.Canonical ∧
        ∀ term ∈ scalar.terms, WireTermValid term := by
  constructor
  · intro decoded
    obtain ⟨lines, framing, payload⟩ := decode_parts wire scalar decoded
    have rendered := parseTerms_rendered lines scalar.terms payload
    have lengthEq : scalar.terms.length = lines.length := by
      simpa using congrArg List.length rendered
    obtain ⟨canonical, valid⟩ := parseTerms_checked lines scalar.terms payload
    exact ⟨(encode_of_decode wire scalar decoded).symm,
      lengthEq.symm ▸ (decodeLines_rendered wire lines framing).2, by simpa using canonical, valid⟩
  · rintro ⟨rfl, capacity, canonical, valid⟩
    exact decode_encode scalar capacity valid canonical

private structure MergeState where
  left : List Term
  reversed : List Term
  right : List Term

private def mergeStep (combine : Coefficient → Coefficient → Except Error (Option Coefficient))
    (rightOnly : Term → Except Error Term) (state : MergeState) : Except Error (ForInStep MergeState) :=
  let ⟨left, reversed, right⟩ := state
  match left, right with
  | [], _ | _, [] => .ok (.done state)
  | a :: as, b :: bs =>
    match phaseOrder a.phase b.phase with
    | .lt => .ok (.yield ⟨as, a :: reversed, right⟩)
    | .gt => do
      let term ← rightOnly b
      return .yield ⟨left, term :: reversed, bs⟩
    | .eq => do
      let coefficient ← combine a.coefficient b.coefficient
      match coefficient with
      | none => .ok (.yield ⟨as, reversed, bs⟩)
      | some value => .ok (.yield ⟨as, ⟨a.phase, value⟩ :: reversed, bs⟩)

private def merge_step (_ : Nat) := mergeStep Coefficient.add Except.ok

private def finish_merge (state : MergeState) : List Term :=
  state.reversed.reverse ++ state.left ++ state.right

private def merge (left right : List Term) : Except Error (List Term) :=
  (forIn ([:left.length + right.length] : Std.Legacy.Range)
    (⟨left, [], right⟩ : MergeState) merge_step).map finish_merge

/-- The production coefficient subtraction used in the extracted Rust comparison. -/
def coefficientSubReference (left right : Coefficient) : Except Error (Option Coefficient) :=
  left.sub right

private def mergeReferenceStep (tailResult : List Term → List Term → Except Error (List Term)) :
    List Term → List Term → Except Error (List Term)
  | [], right => .ok right
  | left, [] => .ok left
  | a :: as, b :: bs =>
    match compare (a.phase.numerator * 2 ^ b.phase.exponent)
        (b.phase.numerator * 2 ^ a.phase.exponent) with
    | .lt => (tailResult as (b :: bs)).map (a :: ·)
    | .gt => (tailResult (a :: as) bs).map (b :: ·)
    | .eq => do
      let coefficient ← coefficientAddReference a.coefficient b.coefficient
      let tail ← tailResult as bs
      return coefficient.toList.map (Term.mk a.phase) ++ tail

/-- Subtraction changes the sign of the aligned wide numerator before normalization. -/
theorem coefficientSubReference_eq_add_neg (left right : Coefficient) :
    coefficientSubReference left right =
      coefficientAddReference left { right with numerator := -right.numerator } := by
  unfold coefficientSubReference coefficientAddReference Coefficient.sub Coefficient.add Coefficient.combine
  simp [Int.neg_mul, Int.sub_eq_add_neg]

-- Proof-only specification for the merge loop. Each recursive call consumes
-- one step of fuel and at least one input term.
def mergeReference (fuel : Nat) : List Term → List Term → Except Error (List Term) :=
  Nat.repeat mergeReferenceStep fuel (fun left right => .ok (left ++ right))

theorem mergeReference_zero (left right : List Term) :
    mergeReference 0 left right = .ok (left ++ right) := rfl

theorem mergeReference_succ (fuel : Nat) (left right : List Term) :
    mergeReference (fuel + 1) left right =
  match left, right with
  | [], right => .ok right
  | left, [] => .ok left
  | a :: as, b :: bs =>
    match compare (a.phase.numerator * 2 ^ b.phase.exponent)
        (b.phase.numerator * 2 ^ a.phase.exponent) with
    | .lt => (mergeReference fuel as (b :: bs)).map (a :: ·)
    | .gt => (mergeReference fuel (a :: as) bs).map (b :: ·)
    | .eq => do
      let coefficient ← coefficientAddReference a.coefficient b.coefficient
      let tail ← mergeReference fuel as bs
      return coefficient.toList.map (Term.mk a.phase) ++ tail := by
  cases left <;> cases right <;> rfl

private theorem merge_loop_eq (indices : List Nat) (left right reversed : List Term) :
    (forIn indices (⟨left, reversed, right⟩ : MergeState) merge_step).map finish_merge =
      (mergeReference indices.length left right).map (reversed.reverse ++ ·) := by
  induction indices generalizing left right reversed with
  | nil => simp [mergeReference_zero, finish_merge, Except.map, pure, Except.pure, List.append_assoc]
  | cons index remaining ih =>
    rw [List.length_cons]
    cases left with
    | nil =>
      simp [merge_step, mergeStep, mergeReference_succ, finish_merge, Except.map, bind, Except.bind, pure, Except.pure]
    | cons a as =>
      cases right with
      | nil =>
        simp [merge_step, mergeStep, mergeReference_succ, finish_merge, Except.map, bind, Except.bind, pure, Except.pure]
      | cons b bs =>
        cases order : phaseOrder a.phase b.phase with
        | lt =>
          simp only [List.forIn_cons, merge_step, mergeStep, order, bind, Except.bind,
            mergeReference_succ, ← phase_order_exact]
          rw [ih]
          cases mergeReference remaining.length as (b :: bs) <;>
            simp [Except.map, List.reverse_cons, List.append_assoc]
        | gt =>
          simp only [List.forIn_cons, merge_step, mergeStep, order, bind, Except.bind, pure, Except.pure,
            mergeReference_succ, ← phase_order_exact]
          rw [ih]
          cases mergeReference remaining.length (a :: as) bs <;>
            simp [Except.map, List.reverse_cons, List.append_assoc]
        | eq =>
          cases addition : a.coefficient.add b.coefficient with
          | error error =>
            simp [merge_step, mergeStep, mergeReference_succ, coefficientAddReference, ← phase_order_exact, order, addition, bind, Except.bind, Except.map]
          | ok coefficient =>
            cases coefficient with
            | none =>
              simp only [List.forIn_cons, merge_step, mergeStep, order, coefficientAddReference, addition, bind, Except.bind,
                pure, Except.pure, Option.toList, List.map_nil, List.nil_append,
                mergeReference_succ, ← phase_order_exact]
              rw [ih]
              cases mergeReference remaining.length as bs <;> rfl
            | some coefficient =>
              simp only [List.forIn_cons, merge_step, mergeStep, order, coefficientAddReference, addition, bind, Except.bind,
                pure, Except.pure, Option.toList, List.map_cons, List.map_nil, List.cons_append,
                List.nil_append, mergeReference_succ, ← phase_order_exact]
              rw [ih]
              cases mergeReference remaining.length as bs <;>
                simp [Except.map, List.reverse_cons, List.append_assoc]

private theorem merge_eq_reference (left right : List Term) :
    merge left right = mergeReference (left.length + right.length) left right := by
  unfold merge
  rw [Std.Legacy.Range.forIn_eq_forIn_range', merge_loop_eq]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.length_range', List.reverse_nil, List.nil_append]
  cases mergeReference (left.length + right.length) left right <;> rfl

private theorem merge_empty_left (right : List Term) : merge [] right = .ok right := by
  cases right <;> simp [merge, merge_step, mergeStep, finish_merge, List.range'_succ, bind, Except.bind, pure, Except.pure, Except.map]

private theorem merge_empty_right (left : List Term) : merge left [] = .ok left := by
  cases left <;> simp [merge, merge_step, mergeStep, finish_merge, List.range'_succ, bind, Except.bind, pure, Except.pure, Except.map]

def checkedAdd (a b : Scalar) : Except Error Scalar := do
  let terms ← merge a.terms b.terms
  if terms.length > maxTerms then throw .capacity
  return ⟨terms⟩

/-- Reverse each coefficient's sign while preserving the sorted support. -/
def checkedNeg (scalar : Scalar) : Except Error Scalar :=
  (scalar.terms.mapM Term.checkedNeg).map Scalar.mk

/-- The term operation used by public sign reversal. -/
def termNegReference (term : Term) : Except Error Term := term.checkedNeg

/-- A successful term sign reversal negates the numerator at the same phase and exponent. -/
theorem termNegReference_coordinates {term result : Term}
    (negated : termNegReference term = .ok result) :
    result.phase = term.phase ∧ result.coefficient.exponent = term.coefficient.exponent ∧
      result.coefficient.numerator = -term.coefficient.numerator :=
  Term.checkedNeg_coordinates negated

/-- The term operation used by public conjugation. -/
def termConjReference (term : Term) : Except Error Term := term.checkedConj

theorem termConjReference_reduction (term : Term) :
    termConjReference term =
      (phaseReductionReference (-Int.ofNat term.phase.numerator) term.phase.exponent).bind
        (fun (phase, negative) =>
          let reflected := { term with phase }
          if negative then termNegReference reflected else .ok reflected) := rfl

theorem checkedConj_terms (scalar : Scalar) :
    (checkedConj scalar).map Scalar.terms =
      match scalar.terms with
      | [] => .ok []
      | first :: rest =>
        if first.phase.numerator = 0 then (rest.reverse.mapM termConjReference).map (first :: ·)
        else ((first :: rest).reverse.mapM termConjReference) := by
  unfold checkedConj termConjReference
  cases terms : scalar.terms with
  | nil => simp [Except.map, terms]
  | cons first rest =>
    by_cases zero : first.phase.numerator = 0
    · simp only [zero, beq_self_eq_true, ite_true]
      cases rest.reverse.mapM Term.checkedConj <;> rfl
    · simp only [beq_iff_eq, zero, ite_false]
      cases (first :: rest).reverse.mapM Term.checkedConj <;> rfl

theorem termNegReference_spec (term : Term)
    (fits : -((2 : Int) ^ 63) ≤ term.coefficient.numerator ∧ term.coefficient.numerator < (2 : Int) ^ 63) :
    termNegReference term = if term.coefficient.numerator = -((2 : Int) ^ 63) then .error .capacity
      else .ok { term with coefficient := { term.coefficient with numerator := -term.coefficient.numerator } } := by
  have signFits : coefficientFits (-term.coefficient.numerator) = true ↔
      term.coefficient.numerator ≠ -((2 : Int) ^ 63) := by
    simp only [coefficientFits, signedLimit, Bool.and_eq_true]
    obtain ⟨lower, upper⟩ := fits
    constructor
    · rintro ⟨_, bound⟩
      have strict := of_decide_eq_true bound
      omega
    · intro notMinimum
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  unfold termNegReference Term.checkedNeg
  by_cases minimum : term.coefficient.numerator = -((2 : Int) ^ 63)
  · have rejected : coefficientFits (-term.coefficient.numerator) = false :=
      Bool.eq_false_iff.mpr (fun ok => signFits.mp ok minimum)
    simp only [rejected, Bool.not_false, ite_true]
    split
    · rfl
    · contradiction
  · simp only [signFits.mpr minimum, Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · contradiction
    · rfl

theorem checkedNeg_terms (scalar : Scalar) :
    (checkedNeg scalar).map Scalar.terms = scalar.terms.mapM termNegReference := by
  unfold checkedNeg termNegReference
  cases scalar.terms.mapM Term.checkedNeg <;> rfl

private def subtract_step (_ : Nat) := mergeStep Coefficient.sub Term.checkedNeg

private def finish_subtract (state : MergeState) : Except Error (List Term) := do
  let right ← state.right.mapM termNegReference
  return finish_merge { state with right }

private def subtract (left right : List Term) : Except Error (List Term) := do
  let state ← forIn ([:left.length + right.length] : Std.Legacy.Range)
    (⟨left, [], right⟩ : MergeState) subtract_step
  finish_subtract state

/-- Subtract equal-phase coefficients before normalization and narrowing. -/
def checkedSub (left right : Scalar) : Except Error Scalar := do
  let terms ← subtract left.terms right.terms
  if terms.length > maxTerms then throw .capacity
  return ⟨terms⟩

private def subtractReferenceStep (tailResult : List Term → List Term → Except Error (List Term)) :
    List Term → List Term → Except Error (List Term)
  | [], right => right.mapM termNegReference
  | left, [] => .ok left
  | a :: as, b :: bs =>
    match compare (a.phase.numerator * 2 ^ b.phase.exponent)
        (b.phase.numerator * 2 ^ a.phase.exponent) with
    | .lt => (tailResult as (b :: bs)).map (a :: ·)
    | .gt => do
      let negative ← termNegReference b
      (tailResult (a :: as) bs).map (negative :: ·)
    | .eq => do
      let coefficient ← coefficientSubReference a.coefficient b.coefficient
      let tail ← tailResult as bs
      return coefficient.toList.map (Term.mk a.phase) ++ tail

/-- List specification of subtraction, with exact phase comparisons and lazy sign reversal. -/
def subtractReference (fuel : Nat) : List Term → List Term → Except Error (List Term) :=
  Nat.repeat subtractReferenceStep fuel (fun left right => (right.mapM termNegReference).map (left ++ ·))

theorem subtractReference_zero (left right : List Term) :
    subtractReference 0 left right = (right.mapM termNegReference).map (left ++ ·) := rfl

theorem subtractReference_succ (fuel : Nat) (left right : List Term) :
    subtractReference (fuel + 1) left right =
  match left, right with
  | [], right => right.mapM termNegReference
  | left, [] => .ok left
  | a :: as, b :: bs =>
    match compare (a.phase.numerator * 2 ^ b.phase.exponent)
        (b.phase.numerator * 2 ^ a.phase.exponent) with
    | .lt => (subtractReference fuel as (b :: bs)).map (a :: ·)
    | .gt => do
      let negative ← termNegReference b
      (subtractReference fuel (a :: as) bs).map (negative :: ·)
    | .eq => do
      let coefficient ← coefficientSubReference a.coefficient b.coefficient
      let tail ← subtractReference fuel as bs
      return coefficient.toList.map (Term.mk a.phase) ++ tail := by
  cases left <;> cases right <;> rfl

private theorem subtract_loop_eq (indices : List Nat) (left right reversed : List Term) :
    (forIn indices (⟨left, reversed, right⟩ : MergeState) subtract_step).bind finish_subtract =
      (subtractReference indices.length left right).map (reversed.reverse ++ ·) := by
  induction indices generalizing left right reversed with
  | nil =>
    cases negated : right.mapM termNegReference <;>
      simp [subtractReference_zero, finish_subtract, finish_merge, Except.map, bind, Except.bind,
        pure, Except.pure, List.append_assoc, negated]
  | cons index remaining ih =>
    simp only [Except.bind] at ih
    rw [List.length_cons]
    cases left with
    | nil =>
      cases negated : right.mapM termNegReference <;>
        simp [subtract_step, mergeStep, subtractReference_succ, finish_subtract, finish_merge,
          Except.map, bind, Except.bind, pure, Except.pure, negated]
    | cons a as =>
      cases right with
      | nil =>
        simp [subtract_step, mergeStep, subtractReference_succ, finish_subtract, finish_merge,
          Except.map, bind, Except.bind, pure, Except.pure]
      | cons b bs =>
        cases order : phaseOrder a.phase b.phase with
        | lt =>
          simp only [List.forIn_cons, subtract_step, mergeStep, order, bind, Except.bind,
            subtractReference_succ, ← phase_order_exact]
          rw [ih]
          cases subtractReference remaining.length as (b :: bs) <;>
            simp [Except.map, List.reverse_cons, List.append_assoc]
        | gt =>
          cases negation : termNegReference b with
          | error error =>
            have executable : b.checkedNeg = .error error := negation
            simp [subtract_step, mergeStep, subtractReference_succ, ← phase_order_exact, order,
              executable, negation, bind, Except.bind, Except.map]
          | ok negative =>
            have executable : b.checkedNeg = .ok negative := negation
            simp only [List.forIn_cons, subtract_step, mergeStep, order, executable, negation,
              bind, Except.bind, pure, Except.pure, subtractReference_succ, ← phase_order_exact]
            rw [ih]
            cases subtractReference remaining.length (a :: as) bs <;>
              simp [Except.map, List.reverse_cons, List.append_assoc]
        | eq =>
          cases difference : a.coefficient.sub b.coefficient with
          | error error =>
            simp [subtract_step, mergeStep, subtractReference_succ, coefficientSubReference,
              ← phase_order_exact, order, difference, bind, Except.bind, Except.map]
          | ok coefficient =>
            cases coefficient with
            | none =>
              simp only [List.forIn_cons, subtract_step, mergeStep, order, coefficientSubReference,
                difference, bind, Except.bind, pure, Except.pure, Option.toList, List.map_nil,
                List.nil_append, subtractReference_succ, ← phase_order_exact]
              rw [ih]
              cases subtractReference remaining.length as bs <;> rfl
            | some coefficient =>
              simp only [List.forIn_cons, subtract_step, mergeStep, order, coefficientSubReference,
                difference, bind, Except.bind, pure, Except.pure, Option.toList, List.map_cons,
                List.map_nil, List.cons_append, List.nil_append, subtractReference_succ, ← phase_order_exact]
              rw [ih]
              cases subtractReference remaining.length as bs <;>
                simp [Except.map, List.reverse_cons, List.append_assoc]

private theorem subtract_eq_reference (left right : List Term) :
    subtract left right = subtractReference (left.length + right.length) left right := by
  unfold subtract
  change (forIn ([:left.length + right.length] : Std.Legacy.Range)
    (⟨left, [], right⟩ : MergeState) subtract_step).bind finish_subtract = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range', subtract_loop_eq]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.length_range', List.reverse_nil, List.nil_append]
  cases subtractReference (left.length + right.length) left right <;> rfl

/-- Public subtraction uses the list specification and checks capacity after cancellation. -/
theorem checkedSub_eq_reference (left right : Scalar) :
    (checkedSub left right).map Scalar.terms =
      (subtractReference (left.terms.length + right.terms.length) left.terms right.terms).bind
        (fun terms => if terms.length > maxTerms then .error .capacity else .ok terms) := by
  unfold checkedSub
  rw [subtract_eq_reference]
  cases subtractReference (left.terms.length + right.terms.length) left.terms right.terms with
  | error error => rfl
  | ok terms => by_cases full : terms.length > maxTerms <;>
    simp [full, bind, Except.bind, Except.map, pure, Except.pure] <;> rfl

/-- Adding empty support on the left retains the right terms when they fit. -/
private theorem checkedAdd_empty_left (left right : Scalar) (empty : left.terms = []) :
    checkedAdd left right =
      if right.terms.length > maxTerms then .error .capacity else .ok right := by
  by_cases tooMany : right.terms.length > maxTerms
  · simp [checkedAdd, empty, merge_empty_left, tooMany, bind, Except.bind] <;> rfl
  · simp [checkedAdd, empty, merge_empty_left, tooMany, bind, Except.bind, pure, Except.pure]

/-- Adding empty support on the right retains the left terms when they fit. -/
private theorem checkedAdd_empty_right (left right : Scalar) (empty : right.terms = []) :
    checkedAdd left right =
      if left.terms.length > maxTerms then .error .capacity else .ok left := by
  by_cases tooMany : left.terms.length > maxTerms
  · simp [checkedAdd, empty, merge_empty_right, tooMany, bind, Except.bind] <;> rfl
  · simp [checkedAdd, empty, merge_empty_right, tooMany, bind, Except.bind, pure, Except.pure]

/-- The output of checked addition satisfies its term capacity. -/
theorem checkedAdd_term_capacity (left right result : Scalar)
    (added : checkedAdd left right = .ok result) : result.terms.length ≤ maxTerms := by
  unfold checkedAdd at added
  cases merged : merge left.terms right.terms with
  | error failure => simp [merged, bind, Except.bind] at added
  | ok terms =>
    simp only [merged, bind, Except.bind] at added
    split at added
    next exceeded => contradiction
    next within =>
      cases added
      exact Nat.le_of_not_gt within

/-- An in-capacity accumulator is unchanged by adding exact zero. -/
theorem checkedAdd_zero_right (left : Scalar) (bounded : left.terms.length ≤ maxTerms) :
    checkedAdd left zero = .ok left := by
  rw [checkedAdd_empty_right left zero rfl]
  simp [Nat.not_lt_of_ge bounded]

private theorem merge_single_phase (phase : Phase) (left right : Coefficient) :
    merge [⟨phase, left⟩] [⟨phase, right⟩] =
      (left.add right).map (fun coeff => coeff.toList.map (Term.mk phase)) := by
  have same : phaseOrder phase phase = .eq := by
    rw [phase_order_exact]
    exact Nat.compare_eq_eq.2 rfl
  unfold merge
  cases addition : left.add right with
  | error failure =>
    simp [same, addition, merge_step, mergeStep, List.range'_succ, bind, Except.bind, Except.map]
  | ok coeff =>
    cases coeff <;>
      simp [same, addition, merge_step, mergeStep, finish_merge, List.range'_succ, bind, Except.bind, pure,
        Except.pure, Except.map]

theorem checkedAdd_single_phase_result (left right : Scalar) (phase : Phase)
    (a b : Coefficient) (leftTerms : left.terms = [⟨phase, a⟩]) (rightTerms : right.terms = [⟨phase, b⟩]) :
    (checkedAdd left right).map Scalar.terms =
      (coefficientAddReference a b).map (fun coeff => coeff.toList.map (Term.mk phase)) := by
  unfold checkedAdd coefficientAddReference
  rw [leftTerms, rightTerms, merge_single_phase]
  cases addition : a.add b with
  | error failure => rfl
  | ok coeff => cases coeff <;> cbv

private theorem normalize_agrees_with_reduction (sum : Int) (exponent : Nat)
    (bound : sum.natAbs < 2 ^ 128) (value : Coefficient)
    (reduced : ∃ removed : Nat,
      value.exponent + removed = exponent ∧ value.numerator * (2 : Int) ^ removed = sum)
    (canonical : value.exponent = 0 ∨ ¬ (2 : Int) ∣ value.numerator) :
    normalize 128 sum exponent = value := by
  obtain ⟨answer, _, _, unique⟩ := Coefficient.exists_unique_canonical ⟨sum, exponent⟩
  apply (unique _ (normalize_canonical 127 _ _ bound) (normalize_same_value 128 _ _)).trans
  apply Eq.symm
  apply unique value
  · rcases canonical with integer | odd
    · exact Or.inl integer
    · exact Or.inr (fun even => odd (Int.dvd_iff_emod_eq_zero.mpr even))
  · obtain ⟨removed, exactExponent, scaled⟩ := reduced
    change value.numerator * (2 : Int) ^ exponent = sum * (2 : Int) ^ value.exponent
    calc
      value.numerator * (2 : Int) ^ exponent =
          value.numerator * ((2 : Int) ^ removed * (2 : Int) ^ value.exponent) := by
        rw [← exactExponent, Int.pow_add, Int.mul_comm ((2 : Int) ^ value.exponent)]
      _ = sum * (2 : Int) ^ value.exponent := by rw [← Int.mul_assoc, scaled]

/-- The only refusal from a legacy coordinate is its storage capacity. -/
theorem legacyCoordinate_error (numerator : Int) (exponent : Nat) (error : Error)
    (rejected : legacyCoordinate numerator exponent = .error error) : error = .capacity := by
  unfold legacyCoordinate at rejected
  dsimp only at rejected
  split at rejected
  · exact (Except.error.inj rejected).symm
  · cases rejected

/-- A canonical numerator outside signed 128 bits cannot shrink in the legacy reducer. -/
theorem legacyCoordinate_capacity_of_canonical (value : Coefficient) (canonical : value.Canonical)
    (wide : ¬ (-((2 : Int) ^ 127) ≤ value.numerator ∧ value.numerator < (2 : Int) ^ 127)) :
    legacyCoordinate value.numerator value.exponent = .error .capacity := by
  unfold legacyCoordinate
  rw [normalize_of_canonical _ _ canonical]
  have outside : legacyNumeratorFits value.numerator = false := by
    apply Bool.eq_false_iff.mpr
    intro fits
    simp only [legacyNumeratorFits, Bool.and_eq_true] at fits
    exact wide ⟨of_decide_eq_true fits.1, of_decide_eq_true fits.2⟩
  simp [outside] <;> rfl

/-- A machine-sized exact reduction fixes the result of the production legacy coordinate check. -/
theorem legacyCoordinate_of_reduction (numerator : Int) (exponent : Nat) (value : Coefficient)
    (bound : numerator.natAbs < 2 ^ 128)
    (fits : -((2 : Int) ^ 127) ≤ value.numerator ∧ value.numerator < (2 : Int) ^ 127)
    (reduced : ∃ removed : Nat,
      value.exponent + removed = exponent ∧ value.numerator * (2 : Int) ^ removed = numerator)
    (canonical : value.exponent = 0 ∨ ¬ (2 : Int) ∣ value.numerator) :
    legacyCoordinate numerator exponent = if 126 < value.exponent then .error .capacity else .ok value := by
  unfold legacyCoordinate
  rw [normalize_agrees_with_reduction numerator exponent bound value reduced canonical]
  have numeratorFits := legacy_numerator_fits value.numerator fits
  by_cases exceeds : 126 < value.exponent <;>
    simp [maxLegacyExponent, exceeds, numeratorFits, pure, Except.pure] <;> rfl

/-- Every exact dyadic reduction gives the same production phase result. -/
theorem phaseReductionReference_spec (numerator : Int) (exponent : Nat) (value : Coefficient)
    (within : -((2 : Int) ^ 127) ≤ numerator ∧ numerator < (2 : Int) ^ 127)
    (nonzero : numerator ≠ 0)
    (reduced : ∃ removed : Nat,
      value.exponent + removed = exponent ∧ value.numerator * (2 : Int) ^ removed = numerator)
    (canonical : value.exponent = 0 ∨ ¬ (2 : Int) ∣ value.numerator) :
    phaseReductionReference numerator exponent = phaseReductionSpec value.numerator value.exponent := by
  obtain ⟨lower, upper⟩ := within
  have width : numerator.natAbs < 2 ^ 128 := by omega
  simp only [phaseReductionReference, Phase.reduceSigned, Int.not_lt.mpr lower, Int.not_le.mpr upper,
    or_false, nonzero, ite_false]
  rw [normalize_agrees_with_reduction numerator exponent width value reduced canonical]

/-- Public phase construction feeds the result of the production reducer into a singleton. -/
theorem checkedPhase_terms (numerator : Int) (exponent : Nat) :
    (checkedPhase numerator exponent).map Scalar.terms =
      (phaseReductionReference numerator exponent).map fun (phase, negative) =>
        [⟨phase, ⟨if negative then -1 else 1, 0⟩⟩] := by
  unfold checkedPhase phaseReductionReference
  cases Phase.reduceSigned numerator exponent with
  | error error => rfl
  | ok value => cases value; rfl

/-- Canonical dyadic reduction and signed numerator capacity of a wide coefficient. -/
def NormalizedCoefficientSpec (numerator : Int) (exponent : Nat)
    (observed : Except Error (Option Coefficient)) : Prop :=
    if numerator = 0 then observed = .ok none
    else ∀ coefficient : Coefficient,
      (∃ removed : Nat,
        coefficient.exponent + removed = exponent ∧
          coefficient.numerator * (2 : Int) ^ removed = numerator) →
      (coefficient.exponent = 0 ∨ ¬ (2 : Int) ∣ coefficient.numerator) →
      observed =
        if -((2 : Int) ^ 63) ≤ coefficient.numerator ∧ coefficient.numerator < (2 : Int) ^ 63
        then .ok (some coefficient) else .error .capacity

private theorem coefficient_finish_of_canonical (value : Coefficient) (canonical : value.Canonical) :
    value.finish =
      if value.numerator = 0 then .ok none
      else if -((2 : Int) ^ 63) ≤ value.numerator ∧ value.numerator < (2 : Int) ^ 63
      then .ok (some value) else .error .capacity := by
  by_cases zero : value.numerator = 0
  · simp [Coefficient.finish, zero, pure, Except.pure]
  · simp only [zero, ite_false]
    have valid : value.valid = true := by
      rcases canonical with integer | odd
      · simp [Coefficient.valid, zero, integer]
      · simp [Coefficient.valid, zero, odd]
    split
    · rename_i signed
      have fits := (coefficient_fits_iff _).2 signed
      unfold Coefficient.finish
      simp [zero, valid, fits] <;> rfl
    · rename_i unsigned
      have noFit : coefficientFits value.numerator = false :=
        Bool.eq_false_iff.mpr (fun fits => unsigned ((coefficient_fits_iff _).1 fits))
      unfold Coefficient.finish
      simp [zero, noFit] <;> rfl

/-- Canonical wide coefficients need only the zero and signed capacity checks. -/
theorem normalizedCoefficientReference_of_canonical (value : Coefficient) (canonical : value.Canonical) :
    normalizedCoefficientReference value.numerator value.exponent =
      if value.numerator = 0 then .ok none
      else if -((2 : Int) ^ 63) ≤ value.numerator ∧ value.numerator < (2 : Int) ^ 63
      then .ok (some value) else .error .capacity := by
  unfold normalizedCoefficientReference
  rw [normalize_of_canonical _ _ canonical, coefficient_finish_of_canonical _ canonical]

/-- Narrowing can only refuse a coefficient for capacity. -/
theorem normalizedCoefficientReference_error (numerator : Int) (exponent : Nat) (error : Error)
    (rejected : normalizedCoefficientReference numerator exponent = .error error) : error = .capacity := by
  simp only [normalizedCoefficientReference, Coefficient.finish, bind, Except.bind, pure, Except.pure] at rejected
  split at rejected
  · cases rejected
  · split at rejected
    · cases rejected
      rfl
    · cases rejected

/-- All wide inputs within the normalization budget give their exact canonical coefficient or a typed refusal. -/
theorem normalizedCoefficientReference_spec (numerator : Int) (exponent : Nat)
    (bound : numerator.natAbs < 2 ^ 128) :
    NormalizedCoefficientSpec numerator exponent (normalizedCoefficientReference numerator exponent) := by
  unfold NormalizedCoefficientSpec
  by_cases zero : numerator = 0
  · simp only [zero, ite_true]
    rfl
  · simp only [zero, ite_false]
    intro coefficient reduced canonical
    unfold normalizedCoefficientReference
    rw [normalize_agrees_with_reduction numerator exponent bound coefficient reduced canonical]
    have nonzero : coefficient.numerator ≠ 0 := by
      intro impossible
      obtain ⟨_, _, scaled⟩ := reduced
      rw [impossible, Int.zero_mul] at scaled
      exact zero scaled.symm
    have canonicalParts : coefficient.Canonical := by
      rcases canonical with integer | odd
      · exact Or.inl integer
      · exact Or.inr (fun even => odd (Int.dvd_iff_emod_eq_zero.mpr even))
    simp only [coefficient_finish_of_canonical _ canonicalParts, nonzero, ite_false]

/-- Exact alignment, canonical reduction, and typed capacity behavior of a coefficient operation. -/
def CoefficientOperationSpec (op : Int → Int → Int) (a b : Coefficient)
    (observed : Except Error (Option Coefficient)) : Prop :=
    let exponent := max a.exponent b.exponent
    let sa := exponent - a.exponent
    let sb := exponent - b.exponent
    let sum := op (a.numerator * (2 : Int) ^ sa) (b.numerator * (2 : Int) ^ sb)
    if sa > 63 ∨ sb > 63 then observed = .error .capacity
    else NormalizedCoefficientSpec sum exponent observed

private theorem coefficientOperation_spec (op : Int → Int → Int) (bounded : BoundedOperation op)
    (a b : Coefficient)
    (leftFits : -((2 : Int) ^ 63) ≤ a.numerator ∧ a.numerator < (2 : Int) ^ 63)
    (rightFits : -((2 : Int) ^ 63) ≤ b.numerator ∧ b.numerator < (2 : Int) ^ 63) :
    CoefficientOperationSpec op a b (a.combine op b) := by
  unfold CoefficientOperationSpec Coefficient.combine
  dsimp only
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split
  · rfl
  · rename_i within
    have fits : max a.exponent b.exponent - a.exponent ≤ 63 ∧
        max a.exponent b.exponent - b.exponent ≤ 63 := by
      simpa only [not_or, Nat.not_lt] using within
    let e := max a.exponent b.exponent
    let sum := op (a.numerator * (2 : Int) ^ (e - a.exponent)) (b.numerator * (2 : Int) ^ (e - b.exponent))
    have bound : sum.natAbs < 2 ^ 128 := aligned_operation_bound op bounded _ _ _ _
      ((coefficient_fits_iff _).2 leftFits) ((coefficient_fits_iff _).2 rightFits) fits.1 fits.2
    exact normalizedCoefficientReference_spec sum e bound

/-- Bounded addition follows the canonical sum, zero, and typed refusals. -/
theorem coefficientAddReference_spec (a b : Coefficient)
    (leftFits : -((2 : Int) ^ 63) ≤ a.numerator ∧ a.numerator < (2 : Int) ^ 63)
    (rightFits : -((2 : Int) ^ 63) ≤ b.numerator ∧ b.numerator < (2 : Int) ^ 63) :
    CoefficientOperationSpec (· + ·) a b (coefficientAddReference a b) :=
  coefficientOperation_spec _ addition_bounded a b leftFits rightFits

/-- Bounded subtraction follows the canonical difference, zero, and typed refusals. -/
theorem coefficientSubReference_spec (a b : Coefficient)
    (leftFits : -((2 : Int) ^ 63) ≤ a.numerator ∧ a.numerator < (2 : Int) ^ 63)
    (rightFits : -((2 : Int) ^ 63) ≤ b.numerator ∧ b.numerator < (2 : Int) ^ 63) :
    CoefficientOperationSpec (· - ·) a b (coefficientSubReference a b) :=
  coefficientOperation_spec _ subtraction_bounded a b leftFits rightFits

/-- On singleton supports with an equal phase, the public Lean addition either
refuses the exponent gap, removes a zero sum, or uses the canonical dyadic
coefficient if its numerator fits. -/
theorem checkedAdd_single_phase (left right : Scalar) (phase : Phase) (a b : Coefficient)
    (leftTerms : left.terms = [⟨phase, a⟩]) (rightTerms : right.terms = [⟨phase, b⟩])
    (leftFits : -((2 : Int) ^ 63) ≤ a.numerator ∧ a.numerator < (2 : Int) ^ 63)
    (rightFits : -((2 : Int) ^ 63) ≤ b.numerator ∧ b.numerator < (2 : Int) ^ 63) :
    let exponent := max a.exponent b.exponent
    let sa := exponent - a.exponent
    let sb := exponent - b.exponent
    let sum := a.numerator * (2 : Int) ^ sa + b.numerator * (2 : Int) ^ sb
    let observed := (checkedAdd left right).map Scalar.terms
    if sa > 63 ∨ sb > 63 then observed = .error .capacity
    else if sum = 0 then observed = .ok []
    else ∀ coefficient : Coefficient,
      (∃ removed : Nat,
        coefficient.exponent + removed = exponent ∧
          coefficient.numerator * (2 : Int) ^ removed = sum) →
      (coefficient.exponent = 0 ∨ ¬ (2 : Int) ∣ coefficient.numerator) →
      observed =
        if -((2 : Int) ^ 63) ≤ coefficient.numerator ∧ coefficient.numerator < (2 : Int) ^ 63
        then .ok [⟨phase, coefficient⟩] else .error .capacity := by
  dsimp only
  rw [checkedAdd_single_phase_result left right phase a b leftTerms rightTerms]
  have shared := coefficientAddReference_spec a b leftFits rightFits
  dsimp only [CoefficientOperationSpec, NormalizedCoefficientSpec] at shared
  by_cases gap : max a.exponent b.exponent - a.exponent > 63 ∨
      max a.exponent b.exponent - b.exponent > 63
  · simp only [gap, ite_true] at shared ⊢
    rw [shared] <;> rfl
  · simp only [gap, ite_false] at shared ⊢
    by_cases zero :
        a.numerator * (2 : Int) ^ (max a.exponent b.exponent - a.exponent) +
          b.numerator * (2 : Int) ^ (max a.exponent b.exponent - b.exponent) = 0
    · simp only [zero, ite_true] at shared ⊢
      rw [shared] <;> rfl
    · simp only [zero, ite_false] at shared ⊢
      intro coefficient reduced canonical
      rw [shared coefficient reduced canonical]
      split <;> rfl

/-- The public Lean adder follows the list merge specification for both
successful output and refusal. Its term limit is checked on the final list. -/
theorem checkedAdd_eq_reference (left right : Scalar) :
    (checkedAdd left right).map Scalar.terms = (do
      let terms ← mergeReference (left.terms.length + right.terms.length) left.terms right.terms
      if terms.length > 4096 then .error .capacity else .ok terms) := by
  unfold checkedAdd
  rw [merge_eq_reference]
  cases reference : mergeReference (left.terms.length + right.terms.length) left.terms right.terms with
  | error error => rfl
  | ok terms =>
    by_cases limit : terms.length > 4096 <;>
      simp [bind, Except.bind, pure, Except.pure, maxTerms, limit, Except.map] <;> rfl

private theorem merge_reference_bound (fuel : Nat) (left right output : List Term)
    (evaluated : mergeReference fuel left right = .ok output) :
    output.length ≤ left.length + right.length := by
  induction fuel generalizing left right output with
  | zero =>
    have terms : left ++ right = output := Except.ok.inj evaluated
    simp [← terms, List.length_append]
  | succ fuel ih =>
    cases left with
    | nil =>
      have terms : right = output := Except.ok.inj evaluated
      simp [← terms]
    | cons a as =>
      cases right with
      | nil =>
        have terms : a :: as = output := Except.ok.inj evaluated
        simp [← terms]
      | cons b bs =>
        cases order : phaseOrder a.phase b.phase with
        | lt =>
          cases suffix : mergeReference fuel as (b :: bs) with
          | error error => simp [mergeReference_succ, ← phase_order_exact, order, suffix, Except.map] at evaluated
          | ok terms =>
            have shorter := ih as (b :: bs) terms suffix
            simp [mergeReference_succ, ← phase_order_exact, order, suffix, Except.map] at evaluated
            subst output
            simp only [List.length_cons] at shorter ⊢
            omega
        | gt =>
          cases suffix : mergeReference fuel (a :: as) bs with
          | error error => simp [mergeReference_succ, ← phase_order_exact, order, suffix, Except.map] at evaluated
          | ok terms =>
            have shorter := ih (a :: as) bs terms suffix
            simp [mergeReference_succ, ← phase_order_exact, order, suffix, Except.map] at evaluated
            subst output
            simp only [List.length_cons] at shorter ⊢
            omega
        | eq =>
          cases addition : a.coefficient.add b.coefficient with
          | error error => simp [mergeReference_succ, coefficientAddReference, ← phase_order_exact, order, addition, bind, Except.bind] at evaluated
          | ok coefficient =>
            cases suffix : mergeReference fuel as bs with
            | error error =>
              simp [mergeReference_succ, coefficientAddReference, ← phase_order_exact, order, addition, suffix, bind, Except.bind] at evaluated
            | ok terms =>
              have shorter := ih as bs terms suffix
              simp [mergeReference_succ, coefficientAddReference, ← phase_order_exact, order, addition, suffix, bind, Except.bind, pure, Except.pure]
                at evaluated
              subst output
              cases coefficient <;> simp only [Option.toList, List.map_nil, List.map_cons,
                List.nil_append, List.cons_append, List.length_cons] <;> omega

/-- Successful sparse addition never creates more terms than the inputs
contain in total. -/
theorem checkedAdd_support_bound (left right result : Scalar)
    (added : checkedAdd left right = .ok result) :
    result.terms.length ≤ left.terms.length + right.terms.length := by
  have computed := checkedAdd_eq_reference left right
  rw [added] at computed
  cases reference : mergeReference (left.terms.length + right.terms.length) left.terms right.terms with
  | error error => simp [reference, Except.map, bind, Except.bind] at computed
  | ok terms =>
    rw [reference] at computed
    by_cases limit : 4096 < terms.length
    · simp [limit, Except.map, bind, Except.bind] at computed
    · have exactTerms : result.terms = terms := by
        simpa [limit, Except.map, bind, Except.bind] using computed
      rw [exactTerms]
      exact merge_reference_bound _ _ _ _ reference

private theorem phaseFromRemainder_coordinates {remainder exponent : Nat} {negative : Bool}
    {phase : Phase} {sign : Bool} (accepted : phaseFromRemainder remainder exponent negative = .ok (phase, sign)) :
    remainder < unsignedLimit ∧ phase = (if remainder = 0 then Phase.zero else ⟨remainder, exponent⟩) := by
  unfold phaseFromRemainder at accepted
  split at accepted
  · contradiction
  · rename_i fits
    exact ⟨Nat.lt_of_not_ge fits, (congrArg Prod.fst (Except.ok.inj accepted)).symm⟩

private theorem remainderPhase_valid (remainder exponent : Nat)
    (valid : remainder ≠ 0 → remainder % 2 = 1 ∧ remainder < 2 ^ (exponent - 1)) :
    (if remainder = 0 then Phase.zero else (⟨remainder, exponent⟩ : Phase)).valid = true := by
  by_cases zero : remainder = 0
  · simpa only [zero, ite_true] using (show Phase.zero.valid = true from rfl)
  · have checked : (⟨remainder, exponent⟩ : Phase).valid = true := by
      apply (Phase.valid_iff _).mpr
      simpa only [zero, ite_false] using valid zero
    simpa only [zero, ite_false] using checked

private theorem phaseReductionSpec_valid {numerator : Int} {exponent : Nat} {phase : Phase} {negative : Bool}
    (canonical : (⟨numerator, exponent⟩ : Coefficient).Canonical)
    (accepted : phaseReductionSpec numerator exponent = .ok (phase, negative)) : phase.valid = true := by
  unfold phaseReductionSpec at accepted
  split at accepted
  · have coordinates : Phase.zero = phase := congrArg Prod.fst (Except.ok.inj accepted)
    rw [← coordinates]
    rfl
  · rename_i fractional
    have odd : numerator % 2 = 1 := by
      rcases canonical with integer | odd
      · exact False.elim (fractional integer)
      · change numerator % 2 ≠ 0 at odd
        omega
    split at accepted
    · contradiction
    · split at accepted
      · let half := (2 : Int) ^ (exponent - 1)
        obtain ⟨_, coordinates⟩ := phaseFromRemainder_coordinates accepted
        rw [coordinates]
        apply remainderPhase_valid
        intro nonzero
        have exponentLarge : 1 < exponent := by
          by_cases one : exponent = 1
          · exact False.elim (nonzero (by simp [one]))
          · omega
        have step : exponent - 1 = exponent - 2 + 1 := by omega
        have even : (2 : Int) ∣ half := ⟨(2 : Int) ^ (exponent - 2), by
          rw [show half = (2 : Int) ^ (exponent - 1) from rfl, step, Int.pow_succ']⟩
        have positive : 0 < half := Int.pow_pos (by decide)
        have nonnegative : 0 ≤ numerator % half := Int.emod_nonneg _ (by omega)
        have parity : numerator % half % 2 = 1 := by rw [Int.emod_emod_of_dvd _ even, odd]
        have upper := Int.emod_lt_of_pos numerator positive
        have castHalf : ((2 : Nat) ^ (exponent - 1) : Int) = half := rfl
        change (numerator % half).toNat % 2 = 1 ∧ (numerator % half).toNat < 2 ^ (exponent - 1)
        omega
      · rename_i wide
        split at accepted
        · contradiction
        · rename_i nonnegative
          obtain ⟨fits, coordinates⟩ := phaseFromRemainder_coordinates accepted
          rw [coordinates]
          apply remainderPhase_valid
          intro _
          refine ⟨by omega, Nat.lt_of_lt_of_le fits ?_⟩
          change (2 : Nat) ^ 64 ≤ 2 ^ (exponent - 1)
          exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every successful signed phase reduction returns a valid half-turn key. -/
theorem phaseReductionReference_valid {numerator : Int} {exponent : Nat} {phase : Phase} {negative : Bool}
    (accepted : phaseReductionReference numerator exponent = .ok (phase, negative)) : phase.valid = true := by
  unfold phaseReductionReference Phase.reduceSigned at accepted
  split at accepted
  · contradiction
  · rename_i fits
    split at accepted
    · have coordinates : Phase.zero = phase := congrArg Prod.fst (Except.ok.inj accepted)
      rw [← coordinates]
      rfl
    · apply phaseReductionSpec_valid _ accepted
      exact normalize_canonical 127 numerator exponent (by omega)

/-- Every successful signed phase construction returns a canonical singleton. -/
theorem checkedPhase_canonical (numerator : Int) (exponent : Nat) (result : Scalar)
    (computed : checkedPhase numerator exponent = .ok result) : result.Canonical := by
  cases reduced : Phase.reduceSigned numerator exponent with
  | error error => simp [checkedPhase, reduced, bind, Except.bind] at computed
  | ok coordinates =>
    obtain ⟨phase, negative⟩ := coordinates
    have resultEq : phaseTerm phase negative = result := by
      simpa [checkedPhase, reduced, bind, Except.bind, pure, Except.pure] using computed
    subst result
    constructor
    · intro term member
      have equality : term = ⟨phase, ⟨if negative then -1 else 1, 0⟩⟩ := List.mem_singleton.mp member
      subst term
      have coefficient : (⟨if negative then -1 else 1, 0⟩ : Coefficient).valid = true := by
        cases negative <;> decide
      exact ⟨phaseReductionReference_valid reduced, coefficient⟩
    · simp [phaseTerm]

private def negatedTerm (term : Term) : Term :=
  { term with coefficient := { term.coefficient with numerator := -term.coefficient.numerator } }

private theorem negatedTerm_valid {term : Term} (valid : term.coefficient.valid = true) :
    (negatedTerm term).coefficient.valid = true := by
  simpa [Coefficient.valid, negatedTerm] using valid

private theorem termNegReference_eq_negatedTerm {first changed : Term}
    (negated : termNegReference first = .ok changed) : changed = negatedTerm first := by
  obtain ⟨phase, exponent, numerator⟩ := termNegReference_coordinates negated
  rcases changed with ⟨changedPhase, changedNumerator, changedExponent⟩
  change changedPhase = first.phase at phase
  change changedExponent = first.coefficient.exponent at exponent
  change changedNumerator = -first.coefficient.numerator at numerator
  subst changedPhase changedExponent changedNumerator
  rfl

private theorem negatedTerms_eq_map (terms result : List Term)
    (negated : terms.mapM termNegReference = .ok result) : result = terms.map negatedTerm := by
  induction terms generalizing result with
  | nil =>
    cases negated
    rfl
  | cons first rest ih =>
    rw [List.mapM_cons] at negated
    cases head : termNegReference first with
    | error error => simp [head, bind, Except.bind] at negated
    | ok changed =>
      cases tail : rest.mapM termNegReference with
      | error error => simp [head, tail, bind, Except.bind] at negated
      | ok suffix =>
        have termsEq : changed :: suffix = result := by
          simpa [head, tail, bind, Except.bind, pure, Except.pure] using negated
        rw [← termsEq, termNegReference_eq_negatedTerm head, ih _ tail, List.map_cons]

private theorem negatedTerms_canonical (terms result : List Term)
    (canonical : (Scalar.mk terms).Canonical) (computed : terms.mapM termNegReference = .ok result) :
    (Scalar.mk result).Canonical := by
  rw [negatedTerms_eq_map _ _ computed]
  constructor
  · intro term member
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp member
    have valid := canonical.validTerms original found
    exact ⟨valid.1, negatedTerm_valid valid.2⟩
  · change (terms.map negatedTerm).Pairwise _
    rw [List.pairwise_map]
    exact canonical.increasing


/-- Successful checked negation retains valid coefficients and strict phase order. -/
theorem checkedNeg_canonical (scalar result : Scalar) (canonical : scalar.Canonical)
    (negated : checkedNeg scalar = .ok result) : result.Canonical := by
  have computed := checkedNeg_terms scalar
  rw [negated] at computed
  have canonicalTerms := negatedTerms_canonical _ _ canonical computed.symm
  exact (Scalar.eq_of_terms_eq (left := result) (right := ⟨result.terms⟩) rfl).symm ▸ canonicalTerms


private theorem phaseOrder_lt_of_eq_lt (first middle last : Phase)
    (left : phaseOrder first middle = .eq) (right : phaseOrder middle last = .lt) :
    phaseOrder first last = .lt := by
  let level := max first.exponent (max middle.exponent last.exponent)
  have firstFits : first.exponent ≤ level + 1 := by dsimp [level]; omega
  have middleFits : middle.exponent ≤ level + 1 := by dsimp [level]; omega
  have lastFits : last.exponent ≤ level + 1 := by dsimp [level]; omega
  rw [phaseOrder_numeratorAtLevel _ _ level firstFits middleFits] at left
  rw [phaseOrder_numeratorAtLevel _ _ level middleFits lastFits] at right
  rw [phaseOrder_numeratorAtLevel _ _ level firstFits lastFits]
  exact Nat.compare_eq_lt.mpr (Nat.compare_eq_eq.mp left ▸ Nat.compare_eq_lt.mp right)

private abbrev CanonicalTerms (terms : List Term) : Prop := (Scalar.mk terms).Canonical

private theorem canonicalTail {first : Term} {rest : List Term}
    (whole : CanonicalTerms (first :: rest)) : CanonicalTerms rest :=
  ⟨fun term member => whole.validTerms term (List.mem_cons_of_mem _ member),
    (List.pairwise_cons.mp whole.increasing).2⟩

private theorem canonicalCons {first : Term} {rest : List Term}
    (valid : first.phase.valid = true ∧ first.coefficient.valid = true)
    (tail : CanonicalTerms rest)
    (ordered : ∀ term ∈ rest, phaseOrder first.phase term.phase = .lt) :
    CanonicalTerms (first :: rest) := by
  constructor
  · intro term found
    rcases List.mem_cons.mp found with equal | member
    · exact equal.symm ▸ valid
    · exact tail.validTerms _ member
  · exact List.pairwise_cons.mpr ⟨ordered, tail.increasing⟩

private theorem coefficientAddReference_some_valid {a b coefficient : Coefficient}
    (added : coefficientAddReference a b = .ok (some coefficient)) : coefficient.valid = true := by
  simp only [coefficientAddReference, Coefficient.add, Coefficient.combine, bind, Except.bind] at added
  split at added
  · contradiction
  · exact normalizedCoefficientReference_some_valid _ _ _ added

private def UsesOnlyPhases (output left right : List Term) : Prop :=
  ∀ term ∈ output, (∃ source ∈ left, term.phase = source.phase) ∨
    (∃ source ∈ right, term.phase = source.phase)

private theorem UsesOnlyPhases.after {output left right : List Term} (uses : UsesOnlyPhases output left right)
    (phase : Phase) (leftAfter : ∀ term ∈ left, phaseOrder phase term.phase = .lt)
    (rightAfter : ∀ term ∈ right, phaseOrder phase term.phase = .lt) :
    ∀ term ∈ output, phaseOrder phase term.phase = .lt := by
  intro term member
  rcases uses term member with ⟨source, found, equal⟩ | ⟨source, found, equal⟩
  · rw [equal]
    exact leftAfter source found
  · rw [equal]
    exact rightAfter source found

private theorem UsesOnlyPhases.weaken {output left right moreLeft moreRight : List Term}
    (uses : UsesOnlyPhases output left right) (extendLeft : ∀ term ∈ left, term ∈ moreLeft)
    (extendRight : ∀ term ∈ right, term ∈ moreRight) : UsesOnlyPhases output moreLeft moreRight := by
  intro term member
  rcases uses term member with ⟨source, found, equal⟩ | ⟨source, found, equal⟩
  · exact Or.inl ⟨source, extendLeft source found, equal⟩
  · exact Or.inr ⟨source, extendRight source found, equal⟩

private theorem UsesOnlyPhases.cons {first : Term} {output left right : List Term}
    (uses : UsesOnlyPhases output left right)
    (found : (∃ source ∈ left, first.phase = source.phase) ∨
      (∃ source ∈ right, first.phase = source.phase)) : UsesOnlyPhases (first :: output) left right := by
  intro term member
  rcases List.mem_cons.mp member with same | inTail
  · exact same.symm ▸ found
  · exact uses term inTail

private theorem phaseOrder_before_cons {phase : Phase} {first : Term} {rest : List Term}
    (before : phaseOrder phase first.phase = .lt) (list : CanonicalTerms (first :: rest)) :
    ∀ term ∈ first :: rest, phaseOrder phase term.phase = .lt := by
  intro term member
  rcases List.mem_cons.mp member with equal | later
  · exact equal.symm ▸ before
  · exact phaseOrder_lt_trans _ _ _ before ((List.pairwise_cons.mp list.increasing).1 term later)

private theorem mergeReference_canonical (fuel : Nat) (left right result : List Term)
    (leftGood : CanonicalTerms left) (rightGood : CanonicalTerms right)
    (fuelEnough : left.length + right.length ≤ fuel)
    (added : mergeReference fuel left right = .ok result) :
    CanonicalTerms result ∧ UsesOnlyPhases result left right := by
  induction fuel generalizing left right result with
  | zero =>
    have emptyLeft : left = [] := List.length_eq_zero_iff.mp (by omega)
    have emptyRight : right = [] := List.length_eq_zero_iff.mp (by omega)
    subst left right
    change (Except.ok [] : Except Error (List Term)) = .ok result at added
    cases added
    exact ⟨leftGood, by simp [UsesOnlyPhases]⟩
  | succ fuel ih =>
    cases left with
    | nil =>
      have equal : right = result := Except.ok.inj added
      subst result
      exact ⟨rightGood, fun term member => Or.inr ⟨term, member, rfl⟩⟩
    | cons first left =>
      cases right with
      | nil =>
        have equal : first :: left = result := Except.ok.inj added
        subst result
        exact ⟨leftGood, fun term member => Or.inl ⟨term, member, rfl⟩⟩
      | cons second right =>
        have firstBefore := (List.pairwise_cons.mp leftGood.increasing).1
        have secondBefore := (List.pairwise_cons.mp rightGood.increasing).1
        have leftRest := canonicalTail leftGood
        have rightRest := canonicalTail rightGood
        cases order : phaseOrder first.phase second.phase with
        | lt =>
          cases suffix : mergeReference fuel left (second :: right) with
          | error error => simp [mergeReference_succ, ← phase_order_exact, order, suffix, Except.map] at added
          | ok output =>
            obtain ⟨canonical, uses⟩ := ih left (second :: right) output leftRest rightGood
              (by simp only [List.length_cons] at fuelEnough ⊢; omega) suffix
            simp [mergeReference_succ, ← phase_order_exact, order, suffix, Except.map] at added
            subst result
            refine ⟨canonicalCons (leftGood.validTerms _ (by simp)) canonical
              (uses.after _ firstBefore (phaseOrder_before_cons order rightGood)), ?_⟩
            exact (uses.weaken (fun _ => List.mem_cons_of_mem _) (fun _ member => member)).cons
              (Or.inl ⟨first, by simp, rfl⟩)
        | gt =>
          have reverse : phaseOrder second.phase first.phase = .lt := by
            rw [← phaseOrder_swap, order]
            rfl
          cases suffix : mergeReference fuel (first :: left) right with
          | error error => simp [mergeReference_succ, ← phase_order_exact, order, suffix, Except.map] at added
          | ok output =>
            obtain ⟨canonical, uses⟩ := ih (first :: left) right output leftGood rightRest
              (by simp only [List.length_cons] at fuelEnough ⊢; omega) suffix
            simp [mergeReference_succ, ← phase_order_exact, order, suffix, Except.map] at added
            subst result
            refine ⟨canonicalCons (rightGood.validTerms _ (by simp)) canonical
              (uses.after _ (phaseOrder_before_cons reverse leftGood) secondBefore), ?_⟩
            exact (uses.weaken (fun _ member => member) (fun _ => List.mem_cons_of_mem _)).cons
              (Or.inr ⟨second, by simp, rfl⟩)
        | eq =>
          cases coefficient : coefficientAddReference first.coefficient second.coefficient with
          | error error =>
            simp [mergeReference_succ, ← phase_order_exact, order, coefficient, bind, Except.bind] at added
          | ok combined =>
            cases suffix : mergeReference fuel left right with
            | error error =>
              simp [mergeReference_succ, ← phase_order_exact, order, coefficient, suffix, bind, Except.bind] at added
            | ok output =>
              obtain ⟨canonical, uses⟩ := ih left right output leftRest rightRest
                (by simp only [List.length_cons] at fuelEnough; omega) suffix
              simp [mergeReference_succ, ← phase_order_exact, order, coefficient, suffix, bind, Except.bind,
                pure, Except.pure] at added
              subst result
              have allUses := uses.weaken (moreLeft := first :: left) (moreRight := second :: right)
                (fun _ => List.mem_cons_of_mem _) (fun _ => List.mem_cons_of_mem _)
              cases combined with
              | none => exact ⟨canonical, allUses⟩
              | some combined =>
                refine ⟨canonicalCons ⟨(leftGood.validTerms first (by simp)).1,
                  coefficientAddReference_some_valid coefficient⟩ canonical (uses.after _ firstBefore ?_), ?_⟩
                · exact fun term member => phaseOrder_lt_of_eq_lt _ _ _ order (secondBefore term member)
                · exact allUses.cons (Or.inl ⟨first, by simp, rfl⟩)

/-- Successful checked addition returns sorted valid terms for canonical operands. -/
theorem checkedAdd_canonical (left right result : Scalar) (leftGood : left.Canonical)
    (rightGood : right.Canonical) (added : checkedAdd left right = .ok result) : result.Canonical := by
  have contract := checkedAdd_eq_reference left right
  rw [added] at contract
  cases merged : mergeReference (left.terms.length + right.terms.length) left.terms right.terms with
  | error error => simp [merged, Except.map, bind, Except.bind] at contract
  | ok terms =>
    by_cases limit : 4096 < terms.length
    · simp [merged, limit, Except.map, bind, Except.bind] at contract
    · have termsEq : result.terms = terms := by
        simpa [merged, limit, Except.map, bind, Except.bind] using contract
      have canonical := (mergeReference_canonical _ _ _ _ leftGood rightGood (Nat.le_refl _) merged).1
      exact (Scalar.eq_of_terms_eq (left := result) (right := ⟨terms⟩) termsEq).symm ▸ canonical

private theorem coefficientSubReference_some_valid {a b coefficient : Coefficient}
    (subtracted : coefficientSubReference a b = .ok (some coefficient)) : coefficient.valid = true := by
  simp only [coefficientSubReference, Coefficient.sub, Coefficient.combine, bind, Except.bind] at subtracted
  split at subtracted
  · contradiction
  · exact normalizedCoefficientReference_some_valid _ _ _ subtracted

private theorem subtractReference_canonical (fuel : Nat) (left right result : List Term)
    (leftGood : CanonicalTerms left) (rightGood : CanonicalTerms right)
    (fuelEnough : left.length + right.length ≤ fuel)
    (subtracted : subtractReference fuel left right = .ok result) :
    CanonicalTerms result ∧ UsesOnlyPhases result left right := by
  induction fuel generalizing left right result with
  | zero =>
    have emptyLeft : left = [] := List.length_eq_zero_iff.mp (by omega)
    have emptyRight : right = [] := List.length_eq_zero_iff.mp (by omega)
    subst left right
    change (Except.ok [] : Except Error (List Term)) = .ok result at subtracted
    cases subtracted
    exact ⟨leftGood, by simp [UsesOnlyPhases]⟩
  | succ fuel ih =>
    cases left with
    | nil =>
      have negated : right.mapM termNegReference = .ok result := subtracted
      refine ⟨negatedTerms_canonical _ _ rightGood negated, ?_⟩
      rw [negatedTerms_eq_map _ _ negated]
      intro term member
      obtain ⟨source, found, rfl⟩ := List.mem_map.mp member
      exact Or.inr ⟨source, found, rfl⟩
    | cons first left =>
      cases right with
      | nil =>
        have equal : first :: left = result := Except.ok.inj subtracted
        subst result
        exact ⟨leftGood, fun term member => Or.inl ⟨term, member, rfl⟩⟩
      | cons second right =>
        have firstBefore := (List.pairwise_cons.mp leftGood.increasing).1
        have secondBefore := (List.pairwise_cons.mp rightGood.increasing).1
        have leftRest := canonicalTail leftGood
        have rightRest := canonicalTail rightGood
        cases order : phaseOrder first.phase second.phase with
        | lt =>
          cases suffix : subtractReference fuel left (second :: right) with
          | error error => simp [subtractReference_succ, ← phase_order_exact, order, suffix, Except.map] at subtracted
          | ok output =>
            obtain ⟨canonical, uses⟩ := ih left (second :: right) output leftRest rightGood
              (by simp only [List.length_cons] at fuelEnough ⊢; omega) suffix
            simp [subtractReference_succ, ← phase_order_exact, order, suffix, Except.map] at subtracted
            subst result
            refine ⟨canonicalCons (leftGood.validTerms _ (by simp)) canonical
              (uses.after _ firstBefore (phaseOrder_before_cons order rightGood)), ?_⟩
            exact (uses.weaken (fun _ => List.mem_cons_of_mem _) (fun _ member => member)).cons
              (Or.inl ⟨first, by simp, rfl⟩)
        | gt =>
          have reverse : phaseOrder second.phase first.phase = .lt := by
            rw [← phaseOrder_swap, order]
            rfl
          cases sign : termNegReference second with
          | error error =>
            simp [subtractReference_succ, ← phase_order_exact, order, sign, bind, Except.bind] at subtracted
          | ok changed =>
            cases suffix : subtractReference fuel (first :: left) right with
            | error error =>
              simp [subtractReference_succ, ← phase_order_exact, order, sign, suffix, Except.map, bind,
                Except.bind] at subtracted
            | ok output =>
              obtain ⟨canonical, uses⟩ := ih (first :: left) right output leftGood rightRest
                (by simp only [List.length_cons] at fuelEnough ⊢; omega) suffix
              simp [subtractReference_succ, ← phase_order_exact, order, sign, suffix, Except.map, bind,
                Except.bind] at subtracted
              subst result
              have same := termNegReference_eq_negatedTerm sign
              subst changed
              have secondValid := rightGood.validTerms second (by simp)
              refine ⟨canonicalCons ⟨secondValid.1, negatedTerm_valid secondValid.2⟩ canonical
                (uses.after _ (phaseOrder_before_cons reverse leftGood) secondBefore), ?_⟩
              exact (uses.weaken (fun _ member => member) (fun _ => List.mem_cons_of_mem _)).cons
                (Or.inr ⟨second, by simp, rfl⟩)
        | eq =>
          cases coefficient : coefficientSubReference first.coefficient second.coefficient with
          | error error =>
            simp [subtractReference_succ, ← phase_order_exact, order, coefficient, bind, Except.bind] at subtracted
          | ok combined =>
            cases suffix : subtractReference fuel left right with
            | error error =>
              simp [subtractReference_succ, ← phase_order_exact, order, coefficient, suffix, bind,
                Except.bind] at subtracted
            | ok output =>
              obtain ⟨canonical, uses⟩ := ih left right output leftRest rightRest
                (by simp only [List.length_cons] at fuelEnough; omega) suffix
              simp [subtractReference_succ, ← phase_order_exact, order, coefficient, suffix, bind,
                Except.bind, pure, Except.pure] at subtracted
              subst result
              have allUses := uses.weaken (moreLeft := first :: left) (moreRight := second :: right)
                (fun _ => List.mem_cons_of_mem _) (fun _ => List.mem_cons_of_mem _)
              cases combined with
              | none => exact ⟨canonical, allUses⟩
              | some combined =>
                refine ⟨canonicalCons ⟨(leftGood.validTerms first (by simp)).1,
                  coefficientSubReference_some_valid coefficient⟩ canonical (uses.after _ firstBefore ?_), ?_⟩
                · exact fun term member => phaseOrder_lt_of_eq_lt _ _ _ order (secondBefore term member)
                · exact allUses.cons (Or.inl ⟨first, by simp, rfl⟩)

/-- Successful checked subtraction returns sorted valid terms for canonical operands. -/
theorem checkedSub_canonical (left right result : Scalar) (leftGood : left.Canonical)
    (rightGood : right.Canonical) (subtracted : checkedSub left right = .ok result) : result.Canonical := by
  have contract := checkedSub_eq_reference left right
  rw [subtracted] at contract
  cases merged : subtractReference (left.terms.length + right.terms.length) left.terms right.terms with
  | error error => simp [merged, Except.map, Except.bind] at contract
  | ok terms =>
    by_cases limit : maxTerms < terms.length
    · simp [merged, limit, Except.map, Except.bind] at contract
    · have termsEq : result.terms = terms := by
        simpa [merged, limit, Except.map, Except.bind] using contract
      have canonical := (subtractReference_canonical _ _ _ _ leftGood rightGood (Nat.le_refl _) merged).1
      exact (Scalar.eq_of_terms_eq (left := result) (right := ⟨terms⟩) termsEq).symm ▸ canonical

private theorem phaseReflection_coordinates {phase reflected : Phase} {sign : Bool}
    (valid : phase.valid = true) (nonzero : phase.numerator ≠ 0)
    (computed : phaseReductionReference (-(phase.numerator : Int)) phase.exponent = .ok (reflected, sign)) :
    reflected = ⟨2 ^ (phase.exponent - 1) - phase.numerator, phase.exponent⟩ := by
  have phaseValid := (Phase.valid_iff phase).mp valid
  simp only [nonzero, ite_false] at phaseValid
  obtain ⟨odd, withinHalf⟩ := phaseValid
  have positiveExponent := Phase.valid_nonzero_exponent phase valid nonzero
  have numeratorOdd : (⟨-(phase.numerator : Int), phase.exponent⟩ : Coefficient).Canonical := by
    apply Or.inr
    change -(phase.numerator : Int) % 2 ≠ 0
    omega
  have normalized : normalize 128 (-(phase.numerator : Int)) phase.exponent =
      ⟨-(phase.numerator : Int), phase.exponent⟩ := normalize_of_canonical _ _ numeratorOdd
  unfold phaseReductionReference Phase.reduceSigned at computed
  split at computed
  · contradiction
  · split at computed
    · omega
    · rw [normalized] at computed
      change phaseReductionSpec (-(phase.numerator : Int)) phase.exponent = .ok (reflected, sign) at computed
      unfold phaseReductionSpec at computed
      split at computed
      · omega
      · split at computed
        · contradiction
        · split at computed
          · let half := (2 : Nat) ^ (phase.exponent - 1)
            have remainder : -(phase.numerator : Int) % (half : Int) =
                ((half - phase.numerator : Nat) : Int) := by
              rw [Int.neg_emod_eq_sub_emod, Int.ofNat_sub (Nat.le_of_lt withinHalf)]
              apply Int.emod_eq_of_lt <;> omega
            have coordinates := (phaseFromRemainder_coordinates computed).2
            change reflected = (if (-(phase.numerator : Int) % (half : Int)).toNat = 0 then
              Phase.zero else ⟨(-(phase.numerator : Int) % (half : Int)).toNat, phase.exponent⟩) at coordinates
            have halfRemaining : half - phase.numerator ≠ 0 := by omega
            simpa only [remainder, Int.toNat_natCast, halfRemaining, ite_false, half] using coordinates
          · split at computed
            · contradiction
            · omega

private theorem termConjReference_canonical {term result : Term}
    (valid : term.phase.valid = true ∧ term.coefficient.valid = true) (nonzero : term.phase.numerator ≠ 0)
    (computed : termConjReference term = .ok result) :
    (result.phase.valid = true ∧ result.coefficient.valid = true) ∧
      result.phase = ⟨2 ^ (term.phase.exponent - 1) - term.phase.numerator, term.phase.exponent⟩ := by
  rw [termConjReference_reduction] at computed
  cases reduced : phaseReductionReference (-Int.ofNat term.phase.numerator) term.phase.exponent with
  | error error =>
    rw [reduced] at computed
    cases computed
  | ok coordinates =>
    obtain ⟨phase, sign⟩ := coordinates
    have phaseValid := phaseReductionReference_valid reduced
    have phaseEq := phaseReflection_coordinates valid.1 nonzero reduced
    simp only [reduced, Except.bind] at computed
    split at computed
    · have shape := termNegReference_eq_negatedTerm computed
      subst result
      exact ⟨⟨phaseValid, negatedTerm_valid valid.2⟩, phaseEq⟩
    · have shape := Except.ok.inj computed
      subst result
      exact ⟨⟨phaseValid, valid.2⟩, phaseEq⟩

private theorem phaseOrder_reflection {left right reflectedLeft reflectedRight : Phase}
    (leftValid : left.valid = true) (rightValid : right.valid = true)
    (leftNonzero : left.numerator ≠ 0) (rightNonzero : right.numerator ≠ 0)
    (leftReflected : reflectedLeft = ⟨2 ^ (left.exponent - 1) - left.numerator, left.exponent⟩)
    (rightReflected : reflectedRight = ⟨2 ^ (right.exponent - 1) - right.numerator, right.exponent⟩)
    (order : phaseOrder left right = .lt) : phaseOrder reflectedRight reflectedLeft = .lt := by
  let level := max left.exponent right.exponent
  have leftFits : left.exponent ≤ level + 1 := by dsimp [level]; omega
  have rightFits : right.exponent ≤ level + 1 := by dsimp [level]; omega
  have reflectedLeftFits : reflectedLeft.exponent ≤ level + 1 := leftReflected ▸ leftFits
  have reflectedRightFits : reflectedRight.exponent ≤ level + 1 := rightReflected ▸ rightFits
  have reflectionAtLevel (phase reflected : Phase) (valid : phase.valid = true) (nonzero : phase.numerator ≠ 0)
      (fits : phase.exponent ≤ level + 1)
      (reflectedEq : reflected = ⟨2 ^ (phase.exponent - 1) - phase.numerator, phase.exponent⟩) :
      reflected.numeratorAtLevel level = 2 ^ level - phase.numeratorAtLevel level := by
    have atLeastTwo := Phase.valid_nonzero_exponent phase valid nonzero
    have powers : phase.exponent - 1 + (level + 1 - phase.exponent) = level := by omega
    rw [reflectedEq]
    change (2 ^ (phase.exponent - 1) - phase.numerator) * 2 ^ (level + 1 - phase.exponent) =
      2 ^ level - phase.numerator * 2 ^ (level + 1 - phase.exponent)
    rw [Nat.sub_mul, ← Nat.pow_add, powers]
  rw [phaseOrder_numeratorAtLevel _ _ level leftFits rightFits] at order
  have increasing := Nat.compare_eq_lt.mp order
  have half := Phase.numeratorAtLevel_lt right level rightValid rightFits
  rw [phaseOrder_numeratorAtLevel _ _ level reflectedRightFits reflectedLeftFits,
    reflectionAtLevel _ _ rightValid rightNonzero rightFits rightReflected,
    reflectionAtLevel _ _ leftValid leftNonzero leftFits leftReflected]
  exact Nat.compare_eq_lt.mpr (by omega)

private theorem phaseOrder_zero_left {first rest : Phase}
    (zero : first.numerator = 0) (nonzero : rest.numerator ≠ 0) : phaseOrder first rest = .lt := by
  have positive : 0 < rest.numerator := Nat.pos_of_ne_zero nonzero
  simpa [phaseOrder, zero, Nat.compare_eq_lt] using positive

private theorem phaseOrder_right_nonzero {first rest : Phase}
    (order : phaseOrder first rest = .lt) : rest.numerator ≠ 0 := by
  intro zero
  simp [phaseOrder, zero, Nat.compare_eq_lt] at order

private theorem conjugatedTerms_canonical (terms result : List Term)
    (valid : ∀ term ∈ terms, term.phase.valid = true ∧ term.coefficient.valid = true)
    (nonzero : ∀ term ∈ terms, term.phase.numerator ≠ 0)
    (descending : terms.Pairwise (fun first second => phaseOrder second.phase first.phase = .lt))
    (conjugated : terms.mapM termConjReference = .ok result) :
    CanonicalTerms result ∧ ∀ term ∈ result, ∃ source ∈ terms, termConjReference source = .ok term := by
  induction terms generalizing result with
  | nil =>
    cases conjugated
    exact ⟨zero_canonical, fun _ member => by cases member⟩
  | cons first rest ih =>
    rw [List.mapM_cons] at conjugated
    cases head : termConjReference first with
    | error error => simp [head, bind, Except.bind] at conjugated
    | ok reflected =>
      cases tail : rest.mapM termConjReference with
      | error error => simp [head, tail, bind, Except.bind] at conjugated
      | ok suffix =>
        have termsEq : reflected :: suffix = result := by
          simpa [head, tail, bind, Except.bind, pure, Except.pure] using conjugated
        subst result
        have desc := List.pairwise_cons.mp descending
        obtain ⟨canonical, originates⟩ := ih suffix (fun term member => valid term (List.mem_cons_of_mem _ member))
          (fun term member => nonzero term (List.mem_cons_of_mem _ member)) desc.2 tail
        have firstValid := valid first (by simp)
        have firstNonzero := nonzero first (by simp)
        obtain ⟨reflectedValid, reflectedKey⟩ := termConjReference_canonical firstValid firstNonzero head
        refine ⟨canonicalCons reflectedValid canonical ?_, ?_⟩
        · intro term member
          obtain ⟨source, found, computed⟩ := originates term member
          have sourceValid := valid source (List.mem_cons_of_mem _ found)
          have sourceNonzero := nonzero source (List.mem_cons_of_mem _ found)
          have sourceKey := (termConjReference_canonical sourceValid sourceNonzero computed).2
          exact phaseOrder_reflection sourceValid.1 firstValid.1 sourceNonzero firstNonzero
            sourceKey reflectedKey (desc.1 source found)
        · intro term member
          rcases List.mem_cons.mp member with same | inTail
          · exact ⟨first, List.mem_cons_self, same.symm ▸ head⟩
          · obtain ⟨source, found, computed⟩ := originates term inTail
            exact ⟨source, List.mem_cons_of_mem _ found, computed⟩

/-- Successful checked conjugation reverses the nonzero phases while preserving canonical support. -/
theorem checkedConj_canonical (scalar result : Scalar) (canonical : scalar.Canonical)
    (conjugated : checkedConj scalar = .ok result) : result.Canonical := by
  have terms := checkedConj_terms scalar
  rw [conjugated] at terms
  cases support : scalar.terms with
  | nil =>
    rw [support] at terms
    have empty : result.terms = [] := Except.ok.inj terms
    exact (Scalar.eq_of_terms_eq (left := result) (right := zero) empty).symm ▸ zero_canonical
  | cons first rest =>
    have input : CanonicalTerms (first :: rest) := by
      have same := Scalar.eq_of_terms_eq (left := scalar) (right := ⟨first :: rest⟩) support
      change (Scalar.mk (first :: rest)).Canonical
      rw [← same]
      exact canonical
    have inputTail := canonicalTail input
    have ordered := List.pairwise_cons.mp input.increasing
    have tailNonzero : ∀ term ∈ rest, term.phase.numerator ≠ 0 :=
      fun term member => phaseOrder_right_nonzero (ordered.1 term member)
    rw [support] at terms
    by_cases zero : first.phase.numerator = 0
    · simp only [zero, ite_true] at terms
      cases computed : rest.reverse.mapM termConjReference with
      | error error => simp [computed, Except.map] at terms
      | ok output =>
        have resultEq : result.terms = first :: output := by simpa [computed, Except.map] using terms
        obtain ⟨tailGood, origin⟩ := conjugatedTerms_canonical rest.reverse output
          (fun term member => inputTail.validTerms term (List.mem_reverse.mp member))
          (fun term member => tailNonzero term (List.mem_reverse.mp member))
          (List.pairwise_reverse.mpr inputTail.increasing) computed
        have resultGood : CanonicalTerms (first :: output) := by
          refine canonicalCons (input.validTerms first (by simp)) tailGood ?_
          intro term member
          obtain ⟨source, found, reflected⟩ := origin term member
          have inTail := List.mem_reverse.mp found
          have sourceGood := inputTail.validTerms source inTail
          have sourceNonzero := tailNonzero source inTail
          have sourceBelowHalf := (Phase.valid_iff source.phase).mp sourceGood.1
          simp only [sourceNonzero, ite_false] at sourceBelowHalf
          have coordinates := (termConjReference_canonical sourceGood sourceNonzero reflected).2
          apply phaseOrder_zero_left zero
          rw [coordinates]
          exact Nat.sub_ne_zero_of_lt sourceBelowHalf.2
        exact (Scalar.eq_of_terms_eq (left := result) (right := ⟨first :: output⟩) resultEq).symm ▸ resultGood
    · simp only [zero, ite_false] at terms
      have nonzero : ∀ term ∈ first :: rest, term.phase.numerator ≠ 0 := by
        intro term member
        rcases List.mem_cons.mp member with same | tail
        · exact same.symm ▸ zero
        · exact tailNonzero term tail
      have computed : (first :: rest).reverse.mapM termConjReference = .ok result.terms := terms.symm
      have resultGood := (conjugatedTerms_canonical _ _
        (fun term member => input.validTerms term (List.mem_reverse.mp member))
        (fun term member => nonzero term (List.mem_reverse.mp member))
        (List.pairwise_reverse.mpr input.increasing) computed).1
      exact (Scalar.eq_of_terms_eq (left := result) (right := ⟨result.terms⟩) rfl).symm ▸ resultGood

private theorem phaseProductReference_valid {left right phase : Phase} {negative : Bool}
    (leftValid : left.valid = true) (rightValid : right.valid = true)
    (computed : phaseProductReference left right = .ok (phase, negative)) : phase.valid = true := by
  unfold phaseProductReference at computed
  split at computed
  · have same : right = phase := congrArg Prod.fst (Except.ok.inj computed)
    exact same ▸ rightValid
  · split at computed
    · have same : left = phase := congrArg Prod.fst (Except.ok.inj computed)
      exact same ▸ leftValid
    · dsimp only at computed
      split at computed
      · contradiction
      · split at computed
        · exact phaseReductionReference_valid computed
        · split at computed
          · exact phaseReductionReference_valid computed
          · contradiction

private theorem termProductReference_valid {left right term : Term}
    (leftValid : left.phase.valid = true) (rightValid : right.phase.valid = true)
    (computed : termProductReference left right = .ok (some term)) :
    term.phase.valid = true ∧ term.coefficient.valid = true := by
  unfold termProductReference at computed
  cases productPhase : phaseProductReference left.phase right.phase with
  | error error => simp [productPhase, bind, Except.bind] at computed
  | ok coordinates =>
    obtain ⟨phase, negative⟩ := coordinates
    have phaseValid := phaseProductReference_valid leftValid rightValid productPhase
    simp only [productPhase, bind, Except.bind] at computed
    let numerator := if negative then -(left.coefficient.numerator * right.coefficient.numerator)
      else left.coefficient.numerator * right.coefficient.numerator
    let exponent := left.coefficient.exponent + right.coefficient.exponent
    change (normalizedCoefficientReference numerator exponent).bind (termFromProductCoefficient phase) = _ at computed
    cases product : normalizedCoefficientReference numerator exponent with
    | error error => simp [product, Except.bind] at computed
    | ok coefficient =>
      cases coefficient with
      | none => simp [product, Except.bind, termFromProductCoefficient] at computed
      | some coefficient =>
        have coefficientValid := normalizedCoefficientReference_some_valid _ _ _ product
        simp only [product, Except.bind, termFromProductCoefficient] at computed
        split at computed
        · contradiction
        · have same : Term.mk phase coefficient = term := Option.some.inj (Except.ok.inj computed)
          subst term
          exact ⟨phaseValid, coefficientValid⟩

private theorem canonicalSublist {terms subset : List Term} (good : CanonicalTerms terms)
    (sublist : subset.Sublist terms) : CanonicalTerms subset :=
  ⟨fun term member => good.validTerms term (sublist.subset member), good.increasing.sublist sublist⟩

private theorem canonicalSetCoefficient {terms : Array Term} {index : Nat} (present : index < terms.size)
    (good : CanonicalTerms terms.toList) (coefficient : Coefficient) (valid : coefficient.valid = true) :
    CanonicalTerms (terms.set index { terms[index] with coefficient } present).toList := by
  rw [Array.toList_set]
  have presentList : index < terms.toList.length := present
  constructor
  · intro term member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact good.validTerms term old
    · exact ⟨(good.validTerms _ (List.getElem_mem presentList)).1, valid⟩
  · change (terms.toList.set index _).Pairwise _
    rw [← List.pairwise_map (f := Term.phase) (R := fun a b => phaseOrder a b = .lt)]
    rw [List.map_set]
    have samePhase : (terms.toList.map Term.phase)[index]'(by simpa using presentList) = terms[index].phase := by
      rw [List.getElem_map, Array.getElem_toList]
    change ((terms.toList.map Term.phase).set index terms[index].phase).Pairwise _
    rw [← samePhase, List.set_getElem_self]
    exact List.pairwise_map.mpr good.increasing

private theorem insertIdx_eq_take_drop (terms : List Term) (index : Nat) (term : Term)
    (within : index ≤ terms.length) : terms.insertIdx index term = terms.take index ++ term :: terms.drop index := by
  induction terms generalizing index with
  | nil =>
    have zero : index = 0 := by simpa using within
    subst index
    rfl
  | cons first rest ih =>
    cases index with
    | zero => rfl
    | succ index =>
      rw [List.insertIdx_succ_cons, ih index (by simpa using within)]
      rfl

private theorem canonicalInsert {terms : Array Term} {index : Nat} (within : index ≤ terms.size)
    (good : CanonicalTerms terms.toList) (term : Term)
    (valid : term.phase.valid = true ∧ term.coefficient.valid = true)
    (before : ∀ i (present : i < terms.size), i < index → phaseOrder (terms[i]'present).phase term.phase = .lt)
    (after : ∀ i (present : i < terms.size), index ≤ i → phaseOrder term.phase (terms[i]'present).phase = .lt) :
    CanonicalTerms (terms.insertIdx index term within).toList := by
  rw [Array.toList_insertIdx, insertIdx_eq_take_drop _ _ _ (show index ≤ terms.toList.length from within)]
  let prefixTerms := terms.toList.take index
  let suffixTerms := terms.toList.drop index
  have original : (prefixTerms ++ suffixTerms).Pairwise (fun a b => phaseOrder a.phase b.phase = .lt) := by
    simpa only [prefixTerms, suffixTerms, List.take_append_drop] using good.increasing
  obtain ⟨prefixOrdered, suffixOrdered, cross⟩ := List.pairwise_append.mp original
  constructor
  · intro entry member
    rcases List.mem_append.mp member with inPrefix | inRest
    · exact good.validTerms entry (List.mem_of_mem_take inPrefix)
    · rcases List.mem_cons.mp inRest with same | inSuffix
      · exact same.symm ▸ valid
      · exact good.validTerms entry (List.mem_of_mem_drop inSuffix)
  · apply List.pairwise_append.mpr
    refine ⟨prefixOrdered, List.pairwise_cons.mpr ⟨?_, suffixOrdered⟩, ?_⟩
    · intro entry inSuffix
      obtain ⟨offset, present, rfl⟩ := List.mem_drop_iff_getElem.mp inSuffix
      rw [Array.getElem_toList]
      simp only [Array.length_toList] at present
      exact after (index + offset) (by omega) (by omega)
    · intro entry inPrefix next inSuffix
      rcases List.mem_cons.mp inSuffix with same | member
      · subst next
        obtain ⟨i, present, rfl⟩ := List.mem_take_iff_getElem.mp inPrefix
        rw [Array.getElem_toList]
        exact before i (by omega) (by omega)
      · exact cross entry inPrefix next member

private theorem canonicalArray_order {terms : Array Term} (good : CanonicalTerms terms.toList)
    {first second : Nat} (firstPresent : first < terms.size) (secondPresent : second < terms.size)
    (earlier : first < second) : phaseOrder terms[first].phase terms[second].phase = .lt := by
  have ordered := List.pairwise_iff_getElem.mp good.increasing first second firstPresent secondPresent earlier
  simpa only [Array.getElem_toList] using ordered

private theorem phasePartition (terms : Array Term) (phase : Phase) (good : CanonicalTerms terms.toList) :
    ∃ cut ≤ terms.size, ∀ i (present : i < terms.size), phaseOrder terms[i].phase phase = .lt ↔ i < cut := by
  let later (term : Term) := decide (phaseOrder term.phase phase ≠ .lt)
  let cut := terms.toList.findIdx later
  have within : cut ≤ terms.size := List.findIdx_le_length
  refine ⟨cut, within, fun i present => ?_⟩
  by_cases before : i < cut
  · constructor
    · intro _
      exact before
    · intro _
      have early := List.not_of_lt_findIdx before
      exact Classical.not_not.mp (by
        simpa only [later, Array.getElem_toList, decide_eq_false_iff_not] using early)
  · constructor
    · intro less
      have cutPresent : cut < terms.size := by omega
      have notEarlier : phaseOrder terms[cut].phase phase ≠ .lt := by
        have found := List.findIdx_getElem (p := later) (w := (show cut < terms.toList.length from cutPresent))
        simpa only [later, Array.getElem_toList, decide_eq_true_eq] using found
      by_cases atCut : i = cut
      · subst i
        exact False.elim (notEarlier less)
      · exact False.elim (notEarlier (phaseOrder_lt_trans _ _ _
          (canonicalArray_order good cutPresent present (by omega)) less))
    · intro less
      exact False.elim (before less)

private theorem accumulateProductAt_canonical {terms result : Array Term} {term : Term}
    (good : CanonicalTerms terms.toList) (valid : term.phase.valid = true ∧ term.coefficient.valid = true)
    (index : Nat) (within : index ≤ terms.size)
    (partition : ∀ i (present : i < terms.size), phaseOrder terms[i].phase term.phase = .lt ↔ i < index)
    (computed : accumulateProductAt terms term index within = .ok result) : CanonicalTerms result.toList := by
  have inserted (after : ∀ i (present : i < terms.size), index ≤ i → phaseOrder term.phase terms[i].phase = .lt)
      (computed : ((if terms.size = maxTerms then .error .capacity
        else .ok (terms.insertIdx index term within)) : Except Error (Array Term)) = .ok result) :
      CanonicalTerms result.toList := by
    split at computed
    · contradiction
    · cases computed
      exact canonicalInsert within good term valid (fun i present => (partition i present).mpr) after
  unfold accumulateProductAt at computed
  dsimp only at computed
  split at computed
  · rename_i present
    split at computed
    · cases combined : coefficientAddReference terms[index].coefficient term.coefficient with
      | error error => simp [combined, Except.map] at computed
      | ok coefficient =>
        cases coefficient with
        | none =>
          simp [combined, Except.map] at computed
          subst result
          rw [Array.toList_eraseIdx]
          exact canonicalSublist good (List.eraseIdx_sublist _ _)
        | some coefficient =>
          simp [combined, Except.map] at computed
          subst result
          exact canonicalSetCoefficient present good coefficient (coefficientAddReference_some_valid combined)
    · rename_i different
      apply inserted _ computed
      have firstAfter : phaseOrder term.phase terms[index].phase = .lt := by
        have notEarlier := fun earlier => Nat.lt_irrefl _ ((partition index present).mp earlier)
        have order : phaseOrder terms[index].phase term.phase = .gt := by
          cases direction : phaseOrder terms[index].phase term.phase with
          | lt => exact False.elim (notEarlier direction)
          | eq => exact False.elim (different direction)
          | gt => rfl
        rw [← phaseOrder_swap, order]
        rfl
      intro i found atLeastIndex
      by_cases atIndex : i = index
      · subst i
        exact firstAfter
      · exact phaseOrder_lt_trans _ _ _ firstAfter (canonicalArray_order good present found (by omega))
  · rename_i endOfList
    exact inserted (fun i found after => False.elim (endOfList (Nat.lt_of_le_of_lt after found))) computed

private theorem accumulateProduct_canonical {terms result : Array Term} {term : Term}
    (good : CanonicalTerms terms.toList) (valid : term.phase.valid = true ∧ term.coefficient.valid = true)
    (computed : accumulateProduct terms term = .ok result) : CanonicalTerms result.toList := by
  obtain ⟨cut, within, partition⟩ := phasePartition terms term.phase good
  have position := productPosition_eq_of_partition terms term.phase 0 terms.size cut (Nat.le_refl _)
    ⟨Nat.zero_le _, within⟩ partition
  have equivalent : accumulateProductAt terms term cut within = .ok result := by
    simpa only [accumulateProduct, position] using computed
  exact accumulateProductAt_canonical good valid cut within partition equivalent

private theorem multiplyRowReference_canonical (terms result : Array Term) (left : Term) (right : List Term)
    (good : CanonicalTerms terms.toList) (leftValid : left.phase.valid = true)
    (rightValid : ∀ term ∈ right, term.phase.valid = true)
    (computed : multiplyRowReference terms left right = .ok result) : CanonicalTerms result.toList := by
  induction right generalizing terms result with
  | nil =>
    have same : terms = result := Except.ok.inj computed
    exact same ▸ good
  | cons first rest ih =>
    rw [multiplyRowReference_cons] at computed
    have tailValid : ∀ term ∈ rest, term.phase.valid = true :=
      fun term member => rightValid term (List.mem_cons_of_mem _ member)
    cases product : termProductReference left first with
    | error error => simp [product] at computed
    | ok optional =>
      rw [product] at computed
      cases optional with
      | none => exact ih terms result good tailValid computed
      | some term =>
        cases gathered : accumulateProduct terms term with
        | error error => simp [gathered] at computed
        | ok next =>
          have valid := termProductReference_valid leftValid (rightValid first (by simp)) product
          have nextGood := accumulateProduct_canonical good valid gathered
          simp only [gathered] at computed
          exact ih next result nextGood tailValid computed

private theorem multiplySupportsReference_canonical (terms result : Array Term) (left right : List Term)
    (good : CanonicalTerms terms.toList)
    (leftValid : ∀ term ∈ left, term.phase.valid = true)
    (rightValid : ∀ term ∈ right, term.phase.valid = true)
    (computed : multiplySupportsReference terms right left = .ok result) : CanonicalTerms result.toList := by
  induction left generalizing terms result with
  | nil =>
    have same : terms = result := Except.ok.inj computed
    exact same ▸ good
  | cons first rest ih =>
    rw [multiplySupportsReference_cons] at computed
    cases row : multiplyRowReference terms first right with
    | error error => simp [row] at computed
    | ok next =>
      have nextGood := multiplyRowReference_canonical _ _ _ _ good (leftValid first (by simp)) rightValid row
      simp only [row] at computed
      exact ih next result nextGood (fun term member => leftValid term (List.mem_cons_of_mem _ member)) computed

/-- Successful checked multiplication accumulates a sorted list of valid nonzero terms. -/
theorem checkedMul_canonical (left right result : Scalar) (leftGood : left.Canonical)
    (rightGood : right.Canonical) (computed : checkedMul left right = .ok result) : result.Canonical := by
  unfold checkedMul at computed
  split at computed
  · cases computed
    exact zero_canonical
  · split at computed
    · contradiction
    · cases supports : multiplySupportsReference #[] right.terms left.terms with
      | error error => simp [supports, Except.map] at computed
      | ok terms =>
        have same : Scalar.mk terms.toList = result := by simpa [supports, Except.map] using computed
        subst result
        exact multiplySupportsReference_canonical _ _ _ _ zero_canonical
          (fun term member => (leftGood.validTerms term member).1)
          (fun term member => (rightGood.validTerms term member).1) supports

/-- A canonical exact dyadic reduction determines basis normalization on machine inputs. -/
theorem normalizeBasisReference_of_reduction (raw : Phase) (value : Coefficient)
    (nonzero : raw.numerator ≠ 0) (within : raw.numerator < 2 ^ 64)
    (reduced : ∃ shift, value.exponent + shift = raw.exponent ∧
      value.numerator * (2 : Int) ^ shift = Int.ofNat raw.numerator)
    (canonical : value.exponent = 0 ∨ ¬ (2 : Int) ∣ value.numerator) :
    normalizeBasisReference raw =
      let phase : Phase := ⟨value.numerator.toNat, value.exponent⟩
      if !phase.valid then .ok none
      else if phase.exponent > 1000000 then .error .capacity else .ok (some phase) := by
  have small : ¬ raw.numerator ≥ unsignedLimit := Nat.not_le.mpr within
  have wide : (Int.ofNat raw.numerator).natAbs < 2 ^ 128 :=
    Nat.lt_trans within (by decide : (2 : Nat) ^ 64 < 2 ^ 128)
  simp only [normalizeBasisReference, nonzero, small, ite_false,
    normalize_agrees_with_reduction (Int.ofNat raw.numerator) raw.exponent wide value reduced canonical]
  rfl

private theorem normalizeBasisReference_nonzero (raw phase : Phase) (nonzero : raw.numerator ≠ 0)
    (computed : normalizeBasisReference raw = .ok (some phase)) :
    let reduced := normalize 128 (Int.ofNat raw.numerator) raw.exponent
    phase = ⟨reduced.numerator.toNat, reduced.exponent⟩ ∧ phase.valid = true ∧
      raw.numerator < unsignedLimit ∧ phase.exponent ≤ maxExponent := by
  unfold normalizeBasisReference at computed
  simp only [nonzero, ite_false] at computed
  split at computed
  · cases computed
  · rename_i within
    let reduced := normalize 128 (Int.ofNat raw.numerator) raw.exponent
    let found : Phase := ⟨reduced.numerator.toNat, reduced.exponent⟩
    change (if !found.valid then Except.ok none
      else if found.exponent > maxExponent then Except.error Error.capacity
      else Except.ok (some found)) = Except.ok (some phase) at computed
    cases valid : found.valid with
    | false => simp [valid] at computed
    | true =>
      by_cases large : found.exponent > maxExponent
      · simp [valid, large] at computed
      · have same : found = phase := by simpa [valid, large] using computed
        exact ⟨same.symm, same ▸ valid, Nat.lt_of_not_ge within, same ▸ Nat.le_of_not_gt large⟩

theorem normalizeBasisReference_valid (raw phase : Phase)
    (computed : normalizeBasisReference raw = .ok (some phase)) : phase.valid = true := by
  by_cases zero : raw.numerator = 0
  · have same : Phase.zero = phase := by simpa [normalizeBasisReference, zero] using computed
    subst phase
    decide
  · exact (normalizeBasisReference_nonzero raw phase zero computed).2.1

theorem normalizeBasisReference_value (raw phase : Phase)
    (computed : normalizeBasisReference raw = .ok (some phase)) :
    ∃ shift : Nat, phase.exponent + shift = raw.exponent ∧
      phase.numerator * 2 ^ shift = raw.numerator := by
  by_cases zero : raw.numerator = 0
  · have same : Phase.zero = phase := by simpa [normalizeBasisReference, zero] using computed
    subst phase
    exact ⟨raw.exponent, by simp [Phase.zero], by simp [Phase.zero, zero]⟩
  · rw [(normalizeBasisReference_nonzero raw phase zero computed).1]
    obtain ⟨shift, exponent, exactValue⟩ := normalize_value 128 (Int.ofNat raw.numerator) raw.exponent
    refine ⟨shift, exponent, ?_⟩
    have powerPos : 0 < (2 : Int) ^ shift := Int.pow_pos (by decide)
    have nonnegative : 0 ≤ (normalize 128 (Int.ofNat raw.numerator) raw.exponent).numerator := by
      apply Int.nonneg_of_mul_nonneg_left _ powerPos
      rw [exactValue]
      exact Int.natCast_nonneg _
    have natural := congrArg Int.toNat exactValue
    rw [Int.toNat_mul nonnegative (Int.le_of_lt powerPos)] at natural
    have power : ((2 : Int) ^ shift).toNat = (2 : Nat) ^ shift := by
      have cast : (((2 : Nat) ^ shift : Nat) : Int) = (2 : Int) ^ shift := Int.natCast_pow 2 shift
      rw [← cast, Int.toNat_natCast]
    rw [power] at natural
    exact natural

private def NormalizationTermFits (term : Term) : Prop :=
  term.phase.numerator < unsignedLimit ∧ term.phase.exponent ≤ maxExponent ∧
    coefficientFits term.coefficient.numerator = true ∧ term.coefficient.exponent ≤ maxExponent

private structure NormalizationSupport (terms : Array Term) : Prop where
  canonical : CanonicalTerms terms.toList
  size : terms.size ≤ maxTerms
  termsFit : ∀ term ∈ terms, NormalizationTermFits term

private theorem normalizeBasisReference_fits (raw phase : Phase)
    (computed : normalizeBasisReference raw = .ok (some phase)) :
    phase.numerator < unsignedLimit ∧ phase.exponent ≤ maxExponent := by
  by_cases zero : raw.numerator = 0
  · have same : Phase.zero = phase := by simpa [normalizeBasisReference, zero] using computed
    subst phase
    decide
  · obtain ⟨_, _, rawFits, exponentFits⟩ := normalizeBasisReference_nonzero raw phase zero computed
    obtain ⟨shift, _, scaled⟩ := normalizeBasisReference_value raw phase computed
    have less : phase.numerator ≤ phase.numerator * 2 ^ shift := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact ⟨Nat.lt_of_le_of_lt (scaled ▸ less) rawFits, exponentFits⟩

private theorem normalizedCoefficientReference_fits {numerator : Int} {exponent : Nat} {result : Coefficient}
    (computed : normalizedCoefficientReference numerator exponent = .ok (some result)) :
    coefficientFits result.numerator = true ∧ result.exponent ≤ exponent := by
  have value := normalizedCoefficientReference_value _ _ (some result) computed
  have exponentFits : result.exponent ≤ exponent := by obtain ⟨_, exactExponent, _⟩ := value; omega
  simp only [normalizedCoefficientReference, Coefficient.finish, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  · split at computed
    · contradiction
    · rename_i accepted
      cases computed
      constructor
      · cases fits : coefficientFits (normalize 128 numerator exponent).numerator with
        | false => simp [fits] at accepted
        | true => rfl
      · exact exponentFits

private theorem coefficientAddReference_fits {left right result : Coefficient}
    (computed : coefficientAddReference left right = .ok (some result)) :
    coefficientFits result.numerator = true ∧ result.exponent ≤ max left.exponent right.exponent := by
  unfold coefficientAddReference Coefficient.add Coefficient.combine at computed
  dsimp only at computed
  split at computed
  · cases computed
  · exact normalizedCoefficientReference_fits computed

private theorem accumulateProduct_termsFit {stored result : Array Term} {input : Term}
    (storedFits : ∀ term ∈ stored, NormalizationTermFits term)
    (inputFits : NormalizationTermFits input) (computed : accumulateProduct stored input = .ok result) :
    ∀ term ∈ result, NormalizationTermFits term := by
  have insert {index : Nat} (within : index ≤ stored.size)
      (inserted : ((if stored.size = maxTerms then .error .capacity
        else .ok (stored.insertIdx index input within)) : Except Error (Array Term)) = .ok result) :
      ∀ term ∈ result, NormalizationTermFits term := by
    split at inserted
    · cases inserted
    · cases inserted
      intro term member
      rcases Array.mem_insertIdx.mp member with rfl | found
      · exact inputFits
      · exact storedFits term found
  unfold accumulateProduct accumulateProductAt at computed
  dsimp only at computed
  split at computed
  · rename_i present
    split at computed
    · generalize addition : coefficientAddReference _ _ = combined at computed
      cases combined with
      | error error => cases computed
      | ok optional =>
        cases optional with
        | none =>
          simp [Except.map] at computed
          subst result
          exact fun term member => storedFits term (Array.mem_of_mem_eraseIdx member)
        | some coefficient =>
          simp [Except.map] at computed
          subst result
          intro term member
          rcases Array.mem_or_eq_of_mem_set member with old | rfl
          · exact storedFits term old
          · have existing := storedFits _ (Array.getElem_mem present)
            obtain ⟨numFits, expFits⟩ := coefficientAddReference_fits addition
            exact ⟨existing.1, existing.2.1, numFits, Nat.le_trans expFits
              (Nat.max_le.mpr ⟨existing.2.2.2, inputFits.2.2.2⟩)⟩
    · exact insert _ computed
  · exact insert _ computed

private theorem normalizeSupportStep_preserves (stored result : Array Term) (raw : Term)
    (good : NormalizationSupport stored) (computed : normalizeSupportStep stored raw = .ok (some result)) :
    NormalizationSupport result := by
  cases key : normalizeBasisReference raw.phase with
  | error error => simp [normalizeSupportStep, key] at computed
  | ok optional =>
    cases optional with
    | none => simp [normalizeSupportStep, key] at computed
    | some phase =>
      simp only [normalizeSupportStep, key] at computed
      by_cases narrow : raw.coefficient.numerator < -((2 : Int) ^ 127) ∨
          (2 : Int) ^ 127 ≤ raw.coefficient.numerator
      · simp only [narrow, ite_true] at computed
        cases computed
      · simp only [narrow, ite_false] at computed
        cases reduced : normalizedCoefficientReference raw.coefficient.numerator
            raw.coefficient.exponent with
        | error error => rw [reduced] at computed; cases computed
        | ok optional =>
          cases optional with
          | none =>
            have same : stored = result := by
              simpa only [reduced, Except.ok.injEq, Option.some.injEq] using computed
            exact same ▸ good
          | some coefficient =>
            rw [reduced] at computed
            by_cases large : coefficient.exponent > maxExponent
            · simp only [large, ite_true] at computed
              cases computed
            · simp only [large, ite_false] at computed
              cases inserted : accumulateProduct stored ⟨phase, coefficient⟩ with
              | error error =>
                simp only [inserted, Except.map] at computed
                cases computed
              | ok next =>
                have same : next = result := by
                  simpa only [inserted, Except.map, Except.ok.injEq, Option.some.injEq] using computed
                subst result
                obtain ⟨phaseNumerator, phaseExponent⟩ := normalizeBasisReference_fits _ _ key
                exact ⟨accumulateProduct_canonical good.canonical
                    ⟨normalizeBasisReference_valid _ _ key,
                      normalizedCoefficientReference_some_valid _ _ _ reduced⟩ inserted,
                  accumulateProduct_support_bound _ _ _ good.size inserted,
                  accumulateProduct_termsFit good.termsFit
                    ⟨phaseNumerator, phaseExponent, (normalizedCoefficientReference_fits reduced).1,
                      Nat.le_of_not_gt large⟩ inserted⟩

private theorem normalizeSupportFrom_preserves (stored result : Array Term) (raw : List Term)
    (good : NormalizationSupport stored) (computed : normalizeSupportFrom stored raw = .ok (some result)) :
    NormalizationSupport result := by
  induction raw generalizing stored with
  | nil =>
    have same : stored = result := by simpa only [normalizeSupportFrom_nil, Except.ok.injEq, Option.some.injEq] using computed
    exact same ▸ good
  | cons term rest ih =>
    cases step : normalizeSupportStep stored term with
    | error error => simp [normalizeSupportFrom_cons, step] at computed
    | ok optional =>
      cases optional with
      | none => simp [normalizeSupportFrom_cons, step] at computed
      | some next =>
        apply ih next (normalizeSupportStep_preserves stored next term good step)
        simpa [normalizeSupportFrom_cons, step] using computed

private theorem normalizationSupport_empty : NormalizationSupport #[] :=
  ⟨zero_canonical, by decide, by simp⟩

private theorem checkedNormalize_support (raw : List Term) (result : Scalar)
    (computed : checkedNormalize raw = .ok (some result)) : NormalizationSupport result.terms.toArray := by
  unfold checkedNormalize at computed
  split at computed
  · cases computed
  · cases gathered : normalizeSupportFrom #[] raw with
    | error error => simp [gathered, Except.map] at computed
    | ok optional =>
      cases optional with
      | none => simp [gathered, Except.map] at computed
      | some terms =>
        have same : Scalar.mk terms.toList = result := by simpa [gathered, Except.map] using computed
        subst result
        simpa using normalizeSupportFrom_preserves #[] terms raw normalizationSupport_empty gathered

/-- Successful normalization of raw support returns strictly ordered canonical terms. -/
theorem checkedNormalize_canonical (raw : List Term) (result : Scalar)
    (computed : checkedNormalize raw = .ok (some result)) : result.Canonical := by
  simpa using (checkedNormalize_support raw result computed).canonical

private theorem normalizeBasisReference_fixed (phase : Phase) (valid : phase.valid = true)
    (numeratorFits : phase.numerator < unsignedLimit) (exponentFits : phase.exponent ≤ maxExponent) :
    normalizeBasisReference phase = .ok (some phase) := by
  by_cases zero : phase.numerator = 0
  · obtain ⟨numerator, exponent⟩ := phase
    simp only at zero
    subst numerator
    have exponentZero : exponent = 0 := by simpa [Phase.valid] using valid
    subst exponent
    rfl
  · have odd := (Phase.valid_iff phase).mp valid
    simp only [zero, ite_false] at odd
    have canonical : (⟨Int.ofNat phase.numerator, phase.exponent⟩ : Coefficient).Canonical := by
      right
      change (phase.numerator : Int) % 2 ≠ 0
      omega
    have reduced := normalize_of_canonical 128 _ canonical
    have within : ¬ phase.numerator ≥ unsignedLimit := Nat.not_le.mpr numeratorFits
    simp only [normalizeBasisReference, zero, within, ite_false]
    change (if !(⟨(normalize 128 (Int.ofNat phase.numerator) phase.exponent).numerator.toNat,
      (normalize 128 (Int.ofNat phase.numerator) phase.exponent).exponent⟩ : Phase).valid then
        Except.ok none else _) = Except.ok (some phase)
    rw [show normalize 128 (Int.ofNat phase.numerator) phase.exponent =
      ⟨Int.ofNat phase.numerator, phase.exponent⟩ from reduced]
    have same : (⟨(Int.ofNat phase.numerator).toNat, phase.exponent⟩ : Phase) = phase := by
      cases phase
      rfl
    simp only [same, valid, Bool.not_true, Bool.false_eq_true, ite_false, Nat.not_lt.mpr exponentFits]

private theorem normalizeSupportStep_append (stored : Array Term) (term : Term)
    (before : ∀ prior ∈ stored.toList, phaseOrder prior.phase term.phase = .lt)
    (room : stored.size < maxTerms) (phaseValid : term.phase.valid = true)
    (coefficientValid : term.coefficient.valid = true) (fits : NormalizationTermFits term) :
    normalizeSupportStep stored term = .ok (some (stored.push term)) := by
  have freshPhase := normalizeBasisReference_fixed term.phase phaseValid fits.1 fits.2.1
  have coefficientFits' := (coefficient_fits_iff _).mp fits.2.2.1
  have parts := coefficientValid
  simp only [Coefficient.valid, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at parts
  have canonical : term.coefficient.Canonical := parts.2
  have narrowed : ¬ (term.coefficient.numerator < -((2 : Int) ^ 127) ∨
      (2 : Int) ^ 127 ≤ term.coefficient.numerator) := by omega
  simp only [normalizeSupportStep, freshPhase, narrowed, ite_false,
    normalizedCoefficientReference_of_canonical _ canonical, parts.1, coefficientFits', and_self, ite_true,
    Nat.not_lt.mpr fits.2.2.2]
  unfold accumulateProduct
  have position := productPosition_eq_of_partition stored term.phase 0 stored.size stored.size
    (Nat.le_refl _) ⟨Nat.zero_le _, Nat.le_refl _⟩ fun i present =>
      ⟨fun _ => present, fun _ => before _ (List.getElem_mem (show i < stored.toList.length from present))⟩
  simp only [position, accumulateProductAt, Nat.lt_irrefl, dite_false,
    Nat.ne_of_lt room, ite_false, Array.insertIdx_size_self, Except.map]

private theorem normalizeSupportFrom_append (stored : Array Term) (raw : List Term)
    (ordered : CanonicalTerms (stored.toList ++ raw))
    (bounded : stored.size + raw.length ≤ maxTerms)
    (fit : ∀ term ∈ raw, NormalizationTermFits term) :
    normalizeSupportFrom stored raw = .ok (some (stored.toList ++ raw).toArray) := by
  induction raw generalizing stored with
  | nil => simp
  | cons term rest ih =>
    have whole := List.pairwise_append.mp ordered.increasing
    obtain ⟨phaseValid, coefficientValid⟩ := ordered.validTerms term (by simp)
    have room : stored.size < maxTerms := by simp only [List.length_cons] at bounded; omega
    rw [normalizeSupportFrom_cons, normalizeSupportStep_append stored term
      (fun prior member => whole.2.2 prior member term (by simp)) room phaseValid coefficientValid (fit _ (by simp))]
    simpa only [Array.toList_push, List.append_assoc, List.singleton_append] using
      ih (stored.push term)
        (by simpa only [Array.toList_push, List.append_assoc, List.singleton_append] using ordered)
        (by simp only [Array.size_push, List.length_cons] at bounded ⊢; omega)
        (fun term member => fit term (List.mem_cons_of_mem _ member))

/-- Every successful support normalization is unchanged by a second normalization. -/
theorem checkedNormalize_idempotent (raw : List Term) (result : Scalar)
    (computed : checkedNormalize raw = .ok (some result)) : checkedNormalize result.terms = .ok (some result) := by
  have support := checkedNormalize_support raw result computed
  have sizeBound : result.terms.length ≤ maxTerms := by simpa using support.size
  have listBound : ¬ result.terms.length > maxNormalizeTerms :=
    Nat.not_lt.mpr (Nat.le_trans sizeBound (by decide))
  have good : CanonicalTerms (#[].toList ++ result.terms) := by simpa using support.canonical
  have fitted : ∀ term ∈ result.terms, NormalizationTermFits term := by simpa using support.termsFit
  unfold checkedNormalize
  simp only [listBound, ite_false, normalizeSupportFrom_append #[] result.terms good (by simpa using sizeBound) fitted,
    List.nil_append, Except.map, Option.map_some]

#print axioms phase_order_exact
#print axioms Phase.valid_iff
#print axioms Phase.valid_nonzero_exponent
#print axioms Phase.numeratorAtLevel_lt
#print axioms Phase.numeratorAtLevel_value
#print axioms phaseOrder_numeratorAtLevel
#print axioms Phase.exists_common_level
#print axioms normalize_idempotent
#print axioms normalize_same_value
#print axioms Coefficient.exists_unique_canonical
#print axioms Coefficient.combine_of_fits
#print axioms normalizedCoefficientReference_value
#print axioms normalizedCoefficientReference_sameValue
#print axioms Term.checkedNeg_coordinates
#print axioms termNegReference_spec
#print axioms checkedNeg_terms
#print axioms checkedNeg_canonical
#print axioms phaseReductionReference_valid
#print axioms checkedPhase_canonical
#print axioms checkedAdd_empty_left
#print axioms checkedAdd_empty_right
#print axioms coefficientAddReference_spec
#print axioms coefficientSubReference_spec
#print axioms normalizedCoefficientReference_of_canonical
#print axioms normalizedCoefficientReference_error
#print axioms normalizedCoefficientReference_spec
#print axioms productPosition_within
#print axioms productPosition_eq_of_partition
#print axioms accumulateProduct_support_bound
#print axioms checkedMul_terms
#print axioms checkedMul_canonical
#print axioms checkedFromLegacy_terms
#print axioms checkedFromLegacy_valid_terms
#print axioms checkedFromLegacy_canonical
#print axioms checkedToLegacy_supported
#print axioms legacyInverseReference_of_guard
#print axioms legacyInverseReference_of_clear
#print axioms legacyCoordinate_error
#print axioms legacyCoordinate_capacity_of_canonical
#print axioms checkedToLegacy_none_iff
#print axioms checkedToLegacy_values
#print axioms legacyCoordinate_of_reduction
#print axioms unsigned_eq_ok_iff
#print axioms signed_eq_ok_iff
#print axioms parseTerm_eq_ok_iff
#print axioms encode_of_decode
#print axioms decode_encode
#print axioms decodeBytes_encodeBytes
#print axioms decode_eq_ok_iff
#print axioms decode_canonical
#print axioms decode_refuses_oversized
#print axioms phaseReductionReference_spec
#print axioms checkedPhase_terms
#print axioms checkedAdd_single_phase
#print axioms checkedAdd_eq_reference
#print axioms checkedSub_eq_reference
#print axioms checkedSub_canonical
#print axioms checkedAdd_support_bound
#print axioms checkedAdd_canonical
#print axioms checkedConj_canonical
#print axioms normalizeBasisReference_valid
#print axioms normalizeBasisReference_value
#print axioms checkedNormalize_canonical
#print axioms checkedNormalize_idempotent

namespace Wide

/-! Wide phase-numerator transport over the production scalar types (#823).
This block is additive: it changes no earlier declaration and no earlier declaration sees
it. No checker route calls it until a later #823 change wires it, except for the
term-equality instances below, which `CoefficientParadigm.checkInclusion` already used
before they moved here. Only the phase-numerator reader is width-specific: the framing,
the other three field readers and the row validation are the word decoder's own
definitions, and the row reader and fold are parameterized copies that equal the word
ones by `rfl` at `unsigned`. -/

-- The one derivation of term equality. `CoefficientParadigm.checkInclusion` uses these
-- instances, so their names carry the `Wide` namespace.
deriving instance DecidableEq for Phase, Coefficient, Term

-- Fold each small block before multiplying the accumulated wide integer.
private def accumulateBlock (state : List Char × Nat) : List Char × Nat :=
  let (digits, value) := state
  let block := digits.take 18
  (digits.drop 18, 10 ^ block.length * value + Nat.ofDigitChars 10 block 0)

private def finishDigits (state : List Char × Nat) : Nat :=
  Nat.ofDigitChars 10 state.1 state.2

private theorem accumulateBlock_eq (state : List Char × Nat) :
    finishDigits (accumulateBlock state) = finishDigits state := by
  obtain ⟨digits, value⟩ := state
  change Nat.ofDigitChars 10 (digits.drop 18)
    (10 ^ (digits.take 18).length * value + Nat.ofDigitChars 10 (digits.take 18) 0) =
    Nat.ofDigitChars 10 digits value
  rw [← Nat.ofDigitChars_eq_ofDigitChars_zero, ← Nat.ofDigitChars_append, List.take_append_drop]

private def accumulateDigits (fuel : Nat) (digits : List Char) (value : Nat) : Nat :=
  finishDigits (Nat.repeat accumulateBlock fuel (digits, value))

private theorem accumulateDigits_eq (fuel : Nat) (digits : List Char) (value : Nat) :
    accumulateDigits fuel digits value = Nat.ofDigitChars 10 digits value := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change finishDigits (accumulateBlock (Nat.repeat accumulateBlock fuel (digits, value))) = _
    rw [accumulateBlock_eq]
    exact ih

private def readDigits (size : Nat) (digits : List Char) : Nat :=
  if size ≤ 20 then Nat.ofDigitChars 10 digits 0 else accumulateDigits ((size + 17) / 18) digits 0

private theorem readDigits_eq (size : Nat) (digits : List Char) :
    readDigits size digits = Nat.ofDigitChars 10 digits 0 := by
  simp [readDigits, accumulateDigits_eq]

/-- Read a canonical unsigned decimal phase numerator of any width; it never reports `capacity`. -/
def wideUnsigned (field : String) : Except Error Nat :=
  if field.isEmpty || !field.toList.all Char.isDigit || (field.startsWith "0" && field != "0") then
    .error .invalidWire
  else .ok (readDigits field.utf8ByteSize field.toList)

private def exceedsCapacity (term : Term) : Bool :=
  max term.phase.exponent term.coefficient.exponent > maxExponent ||
    term.coefficient.numerator < -((2 : Int) ^ 63) || (2 : Int) ^ 63 ≤ term.coefficient.numerator

private def strictlyIncreasing (terms : List Term) : Bool :=
  (terms.zip terms.tail).all fun (first, second) => phaseOrder first.phase second.phase == .lt

private def canonicalTerms (terms : List Term) : Bool :=
  terms.all (fun term => term.phase.valid && term.coefficient.valid) && strictlyIncreasing terms

/-- Admit an ordered canonical term list constructed by wide scalar arithmetic. -/
def checkedTerms (terms : List Term) : Except Error Scalar :=
  if terms.length > maxTerms ∨ terms.any exceedsCapacity = true then .error .capacity
  else if !canonicalTerms terms then .error .invalidWire
  else .ok ⟨terms⟩

private theorem strictlyIncreasing_iff (terms : List Term) :
    strictlyIncreasing terms = true ↔ terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt) := by
  induction terms with
  | nil => simp [strictlyIncreasing]
  | cons first remaining ih =>
    cases remaining with
    | nil => simp [strictlyIncreasing]
    | cons second rest =>
      change (phaseOrder first.phase second.phase == .lt && strictlyIncreasing (second :: rest)) = true ↔ _
      simp only [Bool.and_eq_true, beq_iff_eq, ih]
      constructor
      · rintro ⟨adjacent, tail⟩
        refine List.pairwise_cons.mpr ⟨?_, tail⟩
        intro later found
        rcases List.mem_cons.mp found with rfl | member
        · exact adjacent
        · exact phaseOrder_lt_trans first.phase second.phase later.phase adjacent
            (List.rel_of_pairwise_cons tail member)
      · intro ordered
        obtain ⟨before, tail⟩ := List.pairwise_cons.mp ordered
        exact ⟨before second (by simp), tail⟩

private theorem checkedTerms_coordinates (terms : List Term) (scalar : Scalar)
    (accepted : checkedTerms terms = .ok scalar) :
    scalar.terms = terms ∧ canonicalTerms scalar.terms = true := by
  unfold checkedTerms at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · rename_i canonical
      cases accepted
      exact ⟨rfl, by simpa using canonical⟩

private theorem canonical_iff (terms : List Term) : canonicalTerms terms = true ↔
    (∀ term ∈ terms, term.phase.valid = true ∧ term.coefficient.valid = true) ∧
      terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt) := by
  simp [canonicalTerms, strictlyIncreasing_iff, Bool.and_eq_true, List.all_eq_true]

/-- The checked constructor stores exactly the admitted term list. -/
theorem checkedTerms_terms (terms : List Term) (scalar : Scalar)
    (accepted : checkedTerms terms = .ok scalar) : scalar.terms = terms :=
  (checkedTerms_coordinates terms scalar accepted).1

/-- Every scalar admitted by the checked constructor is canonical. -/
theorem checkedTerms_canonical (terms : List Term) (scalar : Scalar)
    (accepted : checkedTerms terms = .ok scalar) : scalar.Canonical := by
  obtain ⟨valid, ordered⟩ := (canonical_iff _).mp (checkedTerms_coordinates terms scalar accepted).2
  exact ⟨valid, ordered⟩

/-- The wire bounds on one term, without `WireTermValid`'s 64-bit phase-numerator bound. -/
structure TermValid (term : Term) : Prop where
  exponents : max term.phase.exponent term.coefficient.exponent ≤ 1000000
  coefficient : -((2 : Int) ^ 63) ≤ term.coefficient.numerator ∧ term.coefficient.numerator < (2 : Int) ^ 63
  phaseCanonical : term.phase.valid = true
  coefficientCanonical : term.coefficient.valid = true

/-- The word wire profile is exactly the wide profile plus the 64-bit phase-numerator bound. -/
theorem wireTermValid_iff (term : Term) :
    WireTermValid term ↔ TermValid term ∧ term.phase.numerator < 2 ^ 64 :=
  ⟨fun v => ⟨⟨v.exponents, v.coefficient, v.phaseCanonical, v.coefficientCanonical⟩, v.phaseNumerator⟩,
    fun ⟨v, p⟩ => ⟨p, v.exponents, v.coefficient, v.phaseCanonical, v.coefficientCanonical⟩⟩

/-- Every scalar admitted by the checked constructor fits the term count and the wide term bounds. -/
theorem checkedTerms_valid (terms : List Term) (scalar : Scalar)
    (accepted : checkedTerms terms = .ok scalar) :
    scalar.terms.length ≤ maxTerms ∧ ∀ term ∈ scalar.terms, TermValid term := by
  have canonical := (checkedTerms_coordinates terms scalar accepted).2
  unfold checkedTerms at accepted
  split at accepted
  · cases accepted
  · rename_i notCap
    split at accepted
    · cases accepted
    · cases accepted
      have parts := not_or.mp notCap
      refine ⟨Nat.le_of_not_gt parts.1, fun term member => ?_⟩
      have fits : exceedsCapacity term = false :=
        Bool.eq_false_iff.mpr fun bad => parts.2 (List.any_eq_true.mpr ⟨term, member, bad⟩)
      simp only [exceedsCapacity, Bool.or_eq_false_iff, decide_eq_false_iff_not] at fits
      have valid := ((canonical_iff _).mp canonical).1 term member
      refine ⟨?_, ⟨?_, ?_⟩, valid.1, valid.2⟩
      · have := fits.1.1; unfold maxExponent at this; omega
      · omega
      · omega

/-- Read one row with a chosen phase-numerator reader; every other field uses the word readers. -/
def parseTermWith (readPhase : String → Except Error Nat) (line : String) : Except Error Term := do
  let [phaseNum, phaseExp, coeffNum, coeffExp] := splitWireFields line ' ' | throw .invalidWire
  let phase := ⟨← readPhase phaseNum, ← unsigned phaseExp⟩
  let coeff := ⟨← signed coeffNum, ← unsigned coeffExp⟩
  validateWireTerm phase coeff

private def parseTermsStepWith (readPhase : String → Except Error Nat) (reversed : List Term)
    (line : String) : Except Error (List Term) :=
  match parseTermWith readPhase line with
  | .error error => .error error
  | .ok term =>
    if reversed.head?.any (fun previous => phaseOrder previous.phase term.phase != .lt)
    then .error .invalidWire
    else .ok (term :: reversed)

private def parseTermsWith (readPhase : String → Except Error Nat) (lines : List String) :
    Except Error (List Term) :=
  (lines.foldlM (parseTermsStepWith readPhase) []).map List.reverse

/-- Decode text with the word framing and row fold and a chosen phase-numerator reader. -/
def decodeWith (readPhase : String → Except Error Nat) (wire : String) : Except Error Scalar := do
  let lines ← decodeLines wire
  return ⟨← parseTermsWith readPhase lines⟩

/-- With the word reader, the parameterized row reader is the production `parseTerm`. -/
theorem parseTermWith_unsigned : parseTermWith unsigned = parseTerm := rfl

private theorem parseTermsStepWith_unsigned : parseTermsStepWith unsigned = parseTermsStep := rfl

private theorem parseTermsWith_unsigned : parseTermsWith unsigned = parseTerms := rfl

/-- With the word reader, the parameterized decoder is the production `decode`. -/
theorem decodeWith_unsigned : decodeWith unsigned = decode := rfl

/-- Decode canonical `rinfty-sparse-v1` bytes whose phase numerators may exceed 64 bits,
checking length before UTF-8 and fields. -/
def decodeWideBytes (wire : ByteArray) : Except Error Scalar :=
  if wire.size > maxWireBytes then .error .capacity
  else match String.fromUTF8? wire with
    | some text => decodeWith wideUnsigned text
    | none => .error .invalidWire

/-- The wide field reader accepts precisely the printed natural numbers, without a width bound. -/
theorem wideUnsigned_eq_ok_iff (field : String) (value : Nat) :
    wideUnsigned field = .ok value ↔ field = toString value := by
  constructor
  · intro parsed
    unfold wideUnsigned at parsed
    split at parsed
    · cases parsed
    · rename_i good
      have canonical := (WireDecimal.field_is_canonical_decimal field).mp (Bool.eq_false_iff.mpr good)
      rw [readDigits_eq] at parsed
      cases parsed
      exact WireDecimal.canonical_decimal_reprints field canonical
  · rintro rfl
    have good := (WireDecimal.field_is_canonical_decimal (toString value)).mpr
      (WireDecimal.print_is_canonical_decimal value)
    have digits : Nat.ofDigitChars 10 (toString value).toList 0 = value := by
      rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.ofDigitChars_ten_toDigits]
    simp only [wideUnsigned, good, Bool.false_eq_true, ite_false, readDigits_eq, digits]

/-- The wide field reader has no width bound, so it never reports `capacity`. -/
theorem wideUnsigned_ne_capacity (field : String) : wideUnsigned field ≠ .error .capacity := by
  unfold wideUnsigned
  split <;> intro refused <;> cases refused

private theorem wideUnsigned_of_unsigned (field : String) (word : unsigned field ≠ .error .capacity) :
    wideUnsigned field = unsigned field := by
  by_cases bad : (field.isEmpty || !field.toList.all Char.isDigit ||
      (field.startsWith "0" && field != "0")) = true
  · have left : unsigned field = .error .invalidWire := by
      simp only [unsigned, bad, ite_true]
      rfl
    have right : wideUnsigned field = .error .invalidWire := by
      simp only [wideUnsigned, bad, ite_true]
    rw [left, right]
  · have canonical := (WireDecimal.field_is_canonical_decimal field).mp (Bool.eq_false_iff.mpr bad)
    rw [unsigned_of_canonical_decimal field canonical] at word ⊢
    split at word
    · exact absurd rfl word
    · split at word
      · exact absurd rfl word
      · rename_i small fits
        simp only [small, fits, ite_false, wideUnsigned, bad, Bool.false_eq_true, readDigits_eq]

private theorem parseTermWith_wide_of_word (line : String)
    (word : parseTermWith unsigned line ≠ .error .capacity) :
    parseTermWith wideUnsigned line = parseTermWith unsigned line := by
  unfold parseTermWith at word ⊢
  split
  · rename_i phaseNum phaseExp coeffNum coeffExp fields
    by_cases cap : unsigned phaseNum = .error .capacity
    · simp [fields, cap, bind, Except.bind] at word
    · rw [wideUnsigned_of_unsigned _ cap]
  · rfl

private theorem foldWith_wide_of_word (lines : List String) (input : List Term)
    (word : lines.foldlM (parseTermsStepWith unsigned) input ≠ .error .capacity) :
    lines.foldlM (parseTermsStepWith wideUnsigned) input =
      lines.foldlM (parseTermsStepWith unsigned) input := by
  induction lines generalizing input with
  | nil => rfl
  | cons line rest ih =>
    simp only [List.foldlM_cons] at word ⊢
    by_cases cap : parseTermWith unsigned line = .error .capacity
    · simp [parseTermsStepWith, cap, bind, Except.bind] at word
    · have same : parseTermsStepWith wideUnsigned input line = parseTermsStepWith unsigned input line := by
        unfold parseTermsStepWith
        rw [parseTermWith_wide_of_word line cap]
      rw [same]
      cases step : parseTermsStepWith unsigned input line with
      | error e => rfl
      | ok next =>
        simp only [step, bind, Except.bind] at word ⊢
        exact ih next word

/-- Wherever the word decoder does not report `capacity`, the wide reader gives its exact result. -/
theorem decodeWith_wide_of_word (wire : String) (word : decode wire ≠ .error .capacity) :
    decodeWith wideUnsigned wire = decode wire := by
  rw [← decodeWith_unsigned] at word ⊢
  cases framing : decodeLines wire with
  | error e => simp [decodeWith, framing, bind, Except.bind]
  | ok lines =>
    have fold : lines.foldlM (parseTermsStepWith unsigned) [] ≠ .error .capacity := by
      intro h
      apply word
      simp [decodeWith, framing, parseTermsWith, h, bind, Except.bind, Except.map]
    simp only [decodeWith, framing, parseTermsWith, foldWith_wide_of_word lines [] fold, bind, Except.bind]

/-- Wherever the word byte decoder does not report `capacity`, the wide decoder gives its exact result. -/
theorem decodeWideBytes_eq_decodeBytes (wire : ByteArray) (word : decodeBytes wire ≠ .error .capacity) :
    decodeWideBytes wire = decodeBytes wire := by
  unfold decodeWideBytes decodeBytes at *
  by_cases big : wire.size > maxWireBytes
  · simp only [big, ite_true] at word
    exact absurd rfl word
  · simp only [big, ite_false] at word ⊢
    cases utf8 : String.fromUTF8? wire with
    | none => rfl
    | some text =>
      simp only [utf8] at word ⊢
      exact decodeWith_wide_of_word text word

/-- The wide decoder accepts every message the word decoder accepts, with the same scalar. -/
theorem decodeWideBytes_of_decodeBytes (wire : ByteArray) (scalar : Scalar)
    (decoded : decodeBytes wire = .ok scalar) : decodeWideBytes wire = .ok scalar := by
  rw [decodeWideBytes_eq_decodeBytes wire (by rw [decoded]; intro h; cases h)]
  exact decoded

private theorem decodeBytes_wireTermValid (wire : ByteArray) (scalar : Scalar)
    (decoded : decodeBytes wire = .ok scalar) : ∀ term ∈ scalar.terms, WireTermValid term := by
  unfold decodeBytes at decoded
  split at decoded
  · cases decoded
  · split at decoded
    · exact ((decode_eq_ok_iff _ _).mp decoded).2.2.2
    · cases decoded

/-- The word decoder reports `capacity` for every wide message with a phase numerator of 2^64 or more. -/
theorem decodeBytes_capacity_of_wide (wire : ByteArray) (scalar : Scalar)
    (decoded : decodeWideBytes wire = .ok scalar)
    (wide : ∃ term ∈ scalar.terms, 2 ^ 64 ≤ term.phase.numerator) :
    decodeBytes wire = .error .capacity := by
  cases word : decodeBytes wire with
  | error e =>
    cases e with
    | capacity => rfl
    | invalidWire =>
      have same := decodeWideBytes_eq_decodeBytes wire (by rw [word]; intro h; cases h)
      rw [same, word] at decoded
      cases decoded
  | ok s =>
    have same := decodeWideBytes_eq_decodeBytes wire (by rw [word]; intro h; cases h)
    rw [same, word] at decoded
    cases decoded
    obtain ⟨term, member, big⟩ := wide
    have fits := (decodeBytes_wireTermValid wire _ word term member).phaseNumerator
    omega

-- Copy of `parseTerm_eq_ok_iff` with the wide phase-numerator reader and `TermValid`.
private theorem parseTermWide_eq_ok_iff (line : String) (term : Term) :
    parseTermWith wideUnsigned line = .ok term ↔ line = renderWireTerm term ∧ TermValid term := by
  constructor
  · intro parsed
    unfold parseTermWith at parsed
    split at parsed
    · rename_i phaseNum phaseExp coeffNum coeffExp fields
      cases numerator : wideUnsigned phaseNum with
      | error error => simp [numerator, bind, Except.bind] at parsed
      | ok p =>
        cases exponent : unsigned phaseExp with
        | error error => simp [numerator, exponent, bind, Except.bind] at parsed
        | ok e =>
          cases coefficient : signed coeffNum with
          | error error => simp [numerator, exponent, coefficient, bind, Except.bind] at parsed
          | ok n =>
            cases scale : unsigned coeffExp with
            | error error => simp [numerator, exponent, coefficient, scale, bind, Except.bind] at parsed
            | ok k =>
              simp only [numerator, exponent, coefficient, scale, bind, Except.bind] at parsed
              obtain ⟨rfl, exponentLimit, validPhase, validCoefficient⟩ :=
                (validateWireTerm_eq_ok_iff _ _ term).mp parsed
              have pField := (wideUnsigned_eq_ok_iff _ _).mp numerator
              have eField := ((unsigned_eq_ok_iff _ _).mp exponent).1
              obtain ⟨nField, nFits⟩ := (signed_eq_ok_iff _ _).mp coefficient
              have kField := ((unsigned_eq_ok_iff _ _).mp scale).1
              refine ⟨?_, ⟨exponentLimit, nFits, validPhase, validCoefficient⟩⟩
              have rebuilt := rejoin_wire_fields line ' '
              rw [fields, pField, eField, nField, kField] at rebuilt
              exact rebuilt.symm
    · cases parsed
  · rintro ⟨rfl, valid⟩
    have numerator := (wideUnsigned_eq_ok_iff _ term.phase.numerator).mpr rfl
    have pBound := Nat.le_trans (Nat.le_max_left _ _) valid.exponents
    have exponent := (unsigned_eq_ok_iff _ _).mpr ⟨rfl, show term.phase.exponent < 2 ^ 64 by omega⟩
    have coefficient := (signed_eq_ok_iff _ _).mpr ⟨rfl, valid.coefficient⟩
    have kBound := Nat.le_trans (Nat.le_max_right _ _) valid.exponents
    have scale := (unsigned_eq_ok_iff _ _).mpr ⟨rfl, show term.coefficient.exponent < 2 ^ 64 by omega⟩
    unfold parseTermWith
    rw [split_rendered_wire_term]
    simp only [wireTermFields, numerator, exponent, coefficient, scale, bind, Except.bind]
    exact (validateWireTerm_eq_ok_iff _ _ _).mpr ⟨by cases term; rfl, valid.exponents,
      valid.phaseCanonical, valid.coefficientCanonical⟩

private def WideReversed (terms : List Term) : Prop :=
  (∀ term ∈ terms, TermValid term) ∧
    terms.Pairwise (fun later earlier => phaseOrder earlier.phase later.phase = .lt)

private theorem parseTermsStepWide_canonical (line : String) (input output : List Term)
    (canonical : WideReversed input) (parsed : parseTermsStepWith wideUnsigned input line = .ok output) :
    WideReversed output := by
  unfold parseTermsStepWith at parsed
  split at parsed
  · cases parsed
  · rename_i term actual
    split at parsed
    · cases parsed
    · rename_i accepted
      cases parsed
      refine ⟨fun earlier found => ?_, List.pairwise_cons.mpr ⟨?_, canonical.2⟩⟩
      · rcases List.mem_cons.mp found with rfl | member
        · exact ((parseTermWide_eq_ok_iff line _).mp actual).2
        · exact canonical.1 earlier member
      · cases input with
        | nil => simp
        | cons previous tail =>
          have ordered : phaseOrder previous.phase term.phase = .lt := by
            simpa [bne_iff_ne] using accepted
          intro earlier found
          rcases List.mem_cons.mp found with rfl | member
          · exact ordered
          · exact phaseOrder_lt_trans earlier.phase previous.phase term.phase
              (List.rel_of_pairwise_cons canonical.2 member) ordered

private theorem parseTermsWide_fold_canonical (lines : List String) (input output : List Term)
    (canonical : WideReversed input)
    (parsed : lines.foldlM (parseTermsStepWith wideUnsigned) input = .ok output) : WideReversed output := by
  induction lines generalizing input with
  | nil =>
    cases parsed
    exact canonical
  | cons line rest ih =>
    rw [List.foldlM_cons] at parsed
    cases step : parseTermsStepWith wideUnsigned input line with
    | error error => simp [step, bind, Except.bind] at parsed
    | ok next =>
      simp only [step, bind, Except.bind] at parsed
      exact ih next (parseTermsStepWide_canonical line input next canonical step) parsed

private theorem parseTermsWide_checked (lines : List String) (terms : List Term)
    (parsed : parseTermsWith wideUnsigned lines = .ok terms) :
    (Scalar.mk terms).Canonical ∧ ∀ term ∈ terms, TermValid term := by
  unfold parseTermsWith at parsed
  cases folded : lines.foldlM (parseTermsStepWith wideUnsigned) [] with
  | error error => simp [folded, Except.map] at parsed
  | ok reversed =>
    simp only [folded, Except.map] at parsed
    cases parsed
    have canonical := parseTermsWide_fold_canonical lines [] reversed (by simp [WideReversed]) folded
    have valid term (found : term ∈ reversed.reverse) :=
      canonical.1 term (List.mem_reverse.mp found)
    exact ⟨⟨fun term found => ⟨(valid term found).phaseCanonical, (valid term found).coefficientCanonical⟩,
      List.pairwise_reverse.mpr canonical.2⟩, valid⟩

private theorem parseTermsWide_fold_rendered (lines : List String) (input output : List Term)
    (parsed : lines.foldlM (parseTermsStepWith wideUnsigned) input = .ok output) :
    output.reverse.map renderWireTerm = input.reverse.map renderWireTerm ++ lines := by
  induction lines generalizing input with
  | nil =>
    cases parsed
    simp
  | cons line rest ih =>
    rw [List.foldlM_cons] at parsed
    cases one : parseTermWith wideUnsigned line with
    | error failure => simp [parseTermsStepWith, one, bind, Except.bind] at parsed
    | ok term =>
      by_cases disorder : input.head?.any
          (fun previous => phaseOrder previous.phase term.phase != .lt) = true
      · simp [parseTermsStepWith, one, disorder, bind, Except.bind] at parsed
      · simp only [parseTermsStepWith, one, disorder, bind, Except.bind] at parsed
        have spelling := ((parseTermWide_eq_ok_iff line term).mp one).1
        rw [ih (term :: input) parsed, List.reverse_cons, List.map_append]
        simp [spelling]

private theorem parseTermsWide_rendered (lines : List String) (terms : List Term)
    (parsed : parseTermsWith wideUnsigned lines = .ok terms) :
    terms.map renderWireTerm = lines := by
  unfold parseTermsWith at parsed
  cases folded : lines.foldlM (parseTermsStepWith wideUnsigned) [] with
  | error failure => simp [folded, Except.map] at parsed
  | ok reversed =>
    simp only [folded, Except.map] at parsed
    cases parsed
    simpa using parseTermsWide_fold_rendered lines [] reversed folded

private theorem decodeWide_parts (wire : String) (scalar : Scalar)
    (decoded : decodeWith wideUnsigned wire = .ok scalar) :
    ∃ lines, decodeLines wire = .ok lines ∧ parseTermsWith wideUnsigned lines = .ok scalar.terms := by
  cases framing : decodeLines wire with
  | error failure => simp [decodeWith, framing, bind, Except.bind] at decoded
  | ok lines =>
    cases payload : parseTermsWith wideUnsigned lines with
    | error failure => simp [decodeWith, framing, payload, bind, Except.bind] at decoded
    | ok terms =>
      have result : Scalar.mk terms = scalar := by
        simpa [decodeWith, framing, payload, bind, Except.bind, pure, Except.pure] using decoded
      subst scalar
      exact ⟨lines, rfl, payload⟩

private theorem decodeLines_size (wire : String) (lines : List String)
    (framed : decodeLines wire = .ok lines) : wire.utf8ByteSize ≤ maxWireBytes := by
  unfold decodeLines at framed
  split at framed
  · cases framed
  · exact Nat.le_of_not_gt ‹_›

private theorem encode_of_decodeWide (wire : String) (scalar : Scalar)
    (decoded : decodeWith wideUnsigned wire = .ok scalar) : encode scalar = wire := by
  obtain ⟨lines, framing, payload⟩ := decodeWide_parts wire scalar decoded
  have rendered := parseTermsWide_rendered lines scalar.terms payload
  have lengthEq : scalar.terms.length = lines.length := by
    simpa using congrArg List.length rendered
  simp only [encode, wireFields, join_wire_lines]
  rw [lengthEq, rendered]
  exact (decodeLines_rendered wire lines framing).1.symm

/-- Accepted wide bytes are exactly the encoding of the decoded scalar. -/
theorem encodeBytes_of_decodeWideBytes (wire : ByteArray) (scalar : Scalar)
    (decoded : decodeWideBytes wire = .ok scalar) : encodeBytes scalar = wire := by
  unfold decodeWideBytes at decoded
  split at decoded
  · cases decoded
  · split at decoded
    · rename_i text utf8
      have exactBytes : text.toUTF8 = wire := by
        unfold String.fromUTF8? at utf8
        split at utf8
        · rw [← Option.some.inj utf8]
          rfl
        · cases utf8
      rw [encodeBytes, encode_of_decodeWide text scalar decoded, exactBytes]
    · cases decoded

private theorem parseTermsWide_fold_encoded (terms input : List Term)
    (valid : ∀ term ∈ terms, TermValid term)
    (ordered : (input.reverse ++ terms).Pairwise (fun a b => phaseOrder a.phase b.phase = .lt)) :
    (terms.map renderWireTerm).foldlM (parseTermsStepWith wideUnsigned) input =
      .ok (terms.reverse ++ input) := by
  induction terms generalizing input with
  | nil => rfl
  | cons term rest ih =>
    have rendered : parseTermWith wideUnsigned (renderWireTerm term) = .ok term :=
      (parseTermWide_eq_ok_iff _ _).mpr ⟨rfl, valid term (by simp)⟩
    have step : parseTermsStepWith wideUnsigned input (renderWireTerm term) = .ok (term :: input) := by
      cases input with
      | nil => simp [parseTermsStepWith, rendered]
      | cons previous tail =>
        have before := (List.pairwise_append.mp ordered).2.2 previous (by simp) term (by simp)
        simp [parseTermsStepWith, rendered, before]
    have nextOrdered : ((term :: input).reverse ++ rest).Pairwise
        (fun a b => phaseOrder a.phase b.phase = .lt) := by
      simpa using ordered
    have folded := ih (term :: input)
      (fun later member => valid later (List.mem_cons_of_mem term member)) nextOrdered
    simp only [List.map_cons, List.foldlM_cons, step, bind, Except.bind, folded, List.reverse_cons,
      List.append_assoc, List.singleton_append]

private theorem parseTermsWide_encoded (scalar : Scalar)
    (valid : ∀ term ∈ scalar.terms, TermValid term)
    (canonical : scalar.Canonical) :
    parseTermsWith wideUnsigned (scalar.terms.map renderWireTerm) = .ok scalar.terms := by
  have ordered : (([] : List Term).reverse ++ scalar.terms).Pairwise
      (fun a b => phaseOrder a.phase b.phase = .lt) := by
    simpa using canonical.2
  simp [parseTermsWith, parseTermsWide_fold_encoded scalar.terms [] valid ordered, Except.map]

-- Copy of `decodeLines_encoded` with the byte bound as a hypothesis: wide keys can exceed it.
private theorem decodeLines_encoded_of_size (scalar : Scalar) (capacity : scalar.terms.length ≤ maxTerms)
    (size : (encode scalar).utf8ByteSize ≤ maxWireBytes) :
    decodeLines (encode scalar) = .ok (scalar.terms.map renderWireTerm) := by
  have bytes := Nat.not_lt_of_ge size
  have countFits : scalar.terms.length < 2 ^ 64 := by
    have bound : scalar.terms.length ≤ 4096 := capacity
    omega
  have count := (unsigned_eq_ok_iff _ scalar.terms.length).mpr ⟨rfl, countFits⟩
  have encoded : encode scalar =
      String.intercalate (String.singleton '\n') (wireFields scalar) ++ String.singleton '\n' :=
    join_wire_lines wireVersion _
  have ending : (encode scalar).endsWith '\n' = true := by
    rw [encoded]
    exact wire_endsWith_singleton _ _
  unfold decodeLines
  rw [split_encoded_body]
  simp only [bytes, ite_false, ending, Bool.not_true, Bool.false_eq_true, wireFields,
    bne_self_eq_false, count, Except.bind, Nat.not_lt_of_ge capacity, List.length_map]

/-- Wide text acceptance is exactly the canonical rendering of a scalar in the wide profile
whose rendering fits the byte limit. -/
theorem decodeWith_wideUnsigned_eq_ok_iff (wire : String) (scalar : Scalar) :
    decodeWith wideUnsigned wire = .ok scalar ↔
      wire = encode scalar ∧ (encode scalar).utf8ByteSize ≤ 256 * 1024 ∧ scalar.terms.length ≤ maxTerms ∧
        scalar.Canonical ∧ ∀ term ∈ scalar.terms, TermValid term := by
  constructor
  · intro decoded
    obtain ⟨lines, framing, payload⟩ := decodeWide_parts wire scalar decoded
    have rendered := parseTermsWide_rendered lines scalar.terms payload
    have lengthEq : scalar.terms.length = lines.length := by
      simpa using congrArg List.length rendered
    obtain ⟨canonical, valid⟩ := parseTermsWide_checked lines scalar.terms payload
    have same := encode_of_decodeWide wire scalar decoded
    have size := decodeLines_size wire lines framing
    exact ⟨same.symm, same ▸ size,
      lengthEq.symm ▸ (decodeLines_rendered wire lines framing).2, by simpa using canonical, valid⟩
  · rintro ⟨rfl, size, capacity, canonical, valid⟩
    have framing := decodeLines_encoded_of_size scalar capacity size
    have payload := parseTermsWide_encoded scalar valid canonical
    cases scalar
    simp only [decodeWith, framing, payload, bind, Except.bind, pure, Except.pure]

/-- Wide byte acceptance is exactly the canonical encoding of a scalar in the wide profile
whose encoding fits the byte limit. -/
theorem decodeWideBytes_eq_ok_iff (wire : ByteArray) (scalar : Scalar) :
    decodeWideBytes wire = .ok scalar ↔
      wire = encodeBytes scalar ∧ (encodeBytes scalar).size ≤ 256 * 1024 ∧ scalar.terms.length ≤ maxTerms ∧
        scalar.Canonical ∧ ∀ term ∈ scalar.terms, TermValid term := by
  have utf8 (text : String) : String.fromUTF8? text.toUTF8 = some text := by
    simp only [String.toUTF8_eq_toByteArray, String.fromUTF8?]
    split
    · cases text
      rfl
    · exact False.elim (‹¬ _› text.isValidUTF8)
  constructor
  · intro decoded
    have bytes := encodeBytes_of_decodeWideBytes wire scalar decoded
    unfold decodeWideBytes at decoded
    split at decoded
    · cases decoded
    · rename_i within
      split at decoded
      · rename_i text _
        obtain ⟨_, _, capacity, canonical, valid⟩ :=
          (decodeWith_wideUnsigned_eq_ok_iff text scalar).mp decoded
        exact ⟨bytes.symm, bytes ▸ Nat.le_of_not_gt within, capacity, canonical, valid⟩
      · cases decoded
  · rintro ⟨rfl, size, capacity, canonical, valid⟩
    unfold decodeWideBytes
    split
    · exact False.elim ((Nat.not_lt.mpr size) ‹_ < _›)
    · have parsed : String.fromUTF8? (encodeBytes scalar) = some (encode scalar) := utf8 _
      rw [parsed]
      exact (decodeWith_wideUnsigned_eq_ok_iff _ _).mpr ⟨rfl, size, capacity, canonical, valid⟩

/-- An accepted wide message is the exact byte encoding of a canonical scalar in the wide profile. -/
theorem decodeWideBytes_sound (wire : ByteArray) (scalar : Scalar)
    (decoded : decodeWideBytes wire = .ok scalar) :
    encodeBytes scalar = wire ∧ scalar.terms.length ≤ maxTerms ∧ scalar.Canonical ∧
      ∀ term ∈ scalar.terms, TermValid term := by
  obtain ⟨same, _, capacity, canonical, valid⟩ := (decodeWideBytes_eq_ok_iff wire scalar).mp decoded
  exact ⟨same.symm, capacity, canonical, valid⟩

/-- Every scalar in the wide profile whose encoding fits the byte limit decodes from that encoding. -/
theorem decodeWideBytes_encodeBytes (scalar : Scalar) (bytes : (encodeBytes scalar).size ≤ 256 * 1024)
    (capacity : scalar.terms.length ≤ maxTerms) (valid : ∀ term ∈ scalar.terms, TermValid term)
    (canonical : scalar.Canonical) : decodeWideBytes (encodeBytes scalar) = .ok scalar :=
  (decodeWideBytes_eq_ok_iff _ _).mpr ⟨rfl, bytes, capacity, canonical, valid⟩

/-- The wide text decoder refuses oversized input with `capacity` before reading any field. -/
theorem decodeWith_refuses_oversized (readPhase : String → Except Error Nat) (wire : String)
    (oversized : 256 * 1024 < wire.utf8ByteSize) : decodeWith readPhase wire = .error .capacity := by
  have limit : maxWireBytes < wire.utf8ByteSize := oversized
  simp [decodeWith, decodeLines, limit, bind, Except.bind] <;> rfl

/-- The wide byte decoder refuses oversized input with `capacity` before UTF-8 and fields. -/
theorem decodeWideBytes_refuses_oversized (wire : ByteArray) (oversized : 256 * 1024 < wire.size) :
    decodeWideBytes wire = .error .capacity := by
  have limit : wire.size > maxWireBytes := oversized
  simp only [decodeWideBytes, limit, ite_true]

#print axioms checkedTerms_terms
#print axioms checkedTerms_canonical
#print axioms wireTermValid_iff
#print axioms checkedTerms_valid
#print axioms parseTermWith_unsigned
#print axioms decodeWith_unsigned
#print axioms wideUnsigned_eq_ok_iff
#print axioms wideUnsigned_ne_capacity
#print axioms decodeWith_wide_of_word
#print axioms decodeWideBytes_eq_decodeBytes
#print axioms decodeWideBytes_of_decodeBytes
#print axioms decodeBytes_capacity_of_wide
#print axioms encodeBytes_of_decodeWideBytes
#print axioms decodeWith_wideUnsigned_eq_ok_iff
#print axioms decodeWideBytes_eq_ok_iff
#print axioms decodeWideBytes_sound
#print axioms decodeWideBytes_encodeBytes
#print axioms decodeWith_refuses_oversized
#print axioms decodeWideBytes_refuses_oversized

end Wide

end QleisliKernel.RInfScalar
