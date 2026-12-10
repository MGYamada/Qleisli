import QleisliKernel.RInfScalar
import QleisliKernel.Semantics.Exact

/-! Admission and exact inclusion over the canonical sparse scalar carrier.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.CoefficientParadigm

open RInfScalar

inductive Paradigm where
  | r3 | rInfinity
  deriving BEq, DecidableEq, Repr

def Paradigm.name : Paradigm → String
  | .r3 => "R_3"
  | .rInfinity => "R_infty"

/-- Only phase keys determine the cyclotomic level. Dyadic coefficient
denominators are permitted in both domains. -/
def admits (paradigm : Paradigm) (scalar : Scalar) : Bool :=
  match paradigm with
  | .r3 => scalar.terms.all fun term => term.phase.exponent ≤ 3
  | .rInfinity => true

theorem r3_admits_iff (scalar : Scalar) :
    admits .r3 scalar = true ↔ ∀ term ∈ scalar.terms, term.phase.exponent ≤ 3 := by
  simp [admits, List.all_eq_true]

theorem legacy_admitted (legacy : LegacyCoordinates) (scalar : Scalar)
    (computed : checkedFromLegacy legacy = .ok scalar) : admits .r3 scalar = true :=
  (r3_admits_iff scalar).mpr (checkedFromLegacy_canonical legacy scalar computed).2

/-- Reuse the four-coordinate bridge for the actual finite checker carrier. -/
def finiteCoordinates (value : Semantics.Exact.Scalar) : LegacyCoordinates :=
  ⟨⟨value.a.numerator,value.a.exponent⟩, ⟨value.b.numerator,value.b.exponent⟩,
    ⟨value.c.numerator,value.c.exponent⟩, ⟨value.d.numerator,value.d.exponent⟩⟩

/-- Phase support of the exact finite carrier before sparse wire narrowing.
The wire's signed storage cap is independent of this domain property. -/
def finiteAdmitted (paradigm : Paradigm) (value : Semantics.Exact.Scalar) : Prop :=
  ∀ term ∈ legacyBasisTerms (finiteCoordinates value),
    (match paradigm with | .r3 => term.phase.exponent ≤ 3 | .rInfinity => True)

theorem finite_admitted (paradigm : Paradigm) (value : Semantics.Exact.Scalar) :
    finiteAdmitted paradigm value := by
  cases paradigm with
  | rInfinity => intro _ _; trivial
  | r3 =>
    suffices ((legacyBasisTerms (finiteCoordinates value)).all
        fun term => decide (term.phase.exponent ≤ 3)) = true by
      intro term member
      exact of_decide_eq_true (List.all_eq_true.mp this term member)
    rfl

inductive Error where
  | malformed | capacity | outside | unequal
  deriving BEq, Repr

structure Member (paradigm : Paradigm) (wire : ByteArray) where
  scalar : Scalar
  decoded : decodeBytes wire = .ok scalar
  inDomain : admits paradigm scalar = true

theorem Member.canonical {paradigm : Paradigm} {wire : ByteArray} (member : Member paradigm wire) :
    member.scalar.Canonical := by
  have decoded := member.decoded
  unfold decodeBytes at decoded
  split at decoded
  · contradiction
  · split at decoded
    · exact decode_canonical _ _ decoded
    · contradiction

def check (paradigm : Paradigm) (wire : ByteArray) : Except Error (Member paradigm wire) :=
  match decoded : decodeBytes wire with
  | .error .invalidWire => .error .malformed
  | .error .capacity => .error .capacity
  | .ok scalar =>
    if inDomain : admits paradigm scalar = true then
      .ok ⟨scalar, decoded, inDomain⟩
    else .error .outside

structure Inclusion (original candidate : ByteArray) where
  source : Member .r3 original
  target : Member .rInfinity candidate
  sameScalar : source.scalar = target.scalar

/-- Canonical inclusion retains the same scalar, including its exact phase. -/
def checkInclusion (original candidate : ByteArray) : Except Error (Inclusion original candidate) := do
  let source ← check .r3 original
  let target ← check .rInfinity candidate
  if same : source.scalar.terms = target.scalar.terms then
    return ⟨source, target, Scalar.eq_of_terms_eq same⟩
  else throw .unequal

/-- A wide R∞ member: the word check refused only for capacity, and the wide reader decoded it. -/
structure WideMember (wire : ByteArray) where
  scalar : Scalar
  decoded : Wide.decodeWideBytes wire = .ok scalar
  escalated : check .rInfinity wire = .error .capacity

/-- R∞ admission: the word check's member, or a wide member after its capacity refusal. -/
inductive RInfinityAdmission (wire : ByteArray) where
  | word (member : Member .rInfinity wire)
  | wide (member : WideMember wire)

/-- The admitted scalar, whichever reader decoded it. -/
def RInfinityAdmission.scalar {wire : ByteArray} : RInfinityAdmission wire → Scalar
  | .word member => member.scalar
  | .wide member => member.scalar

/-- Word check first; the wide reader runs only after its capacity refusal. -/
def admitRInfinity (wire : ByteArray) : Except Error (RInfinityAdmission wire) :=
  match word : check .rInfinity wire with
  | .ok member => .ok (.word member)
  | .error .capacity =>
    match decoded : Wide.decodeWideBytes wire with
    | .ok scalar => .ok (.wide ⟨scalar, decoded, word⟩)
    | .error .invalidWire => .error .malformed
    | .error .capacity => .error .capacity
  | .error error => .error error

/-- A word member is admitted unchanged; the wide reader does not run. -/
theorem admitRInfinity_retained (wire : ByteArray) (member : Member .rInfinity wire)
    (word : check .rInfinity wire = .ok member) : admitRInfinity wire = .ok (.word member) := by
  unfold admitRInfinity
  split
  · rename_i result same
    rw [word] at same
    cases same
    rfl
  · rename_i same
    rw [word] at same
    cases same
  · rename_i error _ same
    rw [word] at same
    cases same

/-- Every word refusal other than capacity is kept; the wide reader does not run. -/
theorem admitRInfinity_refusal (wire : ByteArray) (error : Error)
    (word : check .rInfinity wire = .error error) (retained : error ≠ .capacity) :
    admitRInfinity wire = .error error := by
  unfold admitRInfinity
  split
  · rename_i result same
    rw [word] at same
    cases same
  · rename_i same
    rw [word] at same
    cases same
    exact absurd rfl retained
  · rename_i failure _ same
    rw [word] at same
    cases same
    rfl

/-- Every admission value, word or wide, carries the wide decoder's exact scalar
(`Wide.decodeWideBytes_of_decodeBytes` for the word case), so this holds for whatever
`admitRInfinity` returns. -/
theorem admitRInfinity_scalar (wire : ByteArray) (admitted : RInfinityAdmission wire) :
    Wide.decodeWideBytes wire = .ok admitted.scalar := by
  cases admitted with
  | word member => exact Wide.decodeWideBytes_of_decodeBytes _ _ member.decoded
  | wide member => exact member.decoded

/-- Every wire the wide decoder accepts is admitted with that scalar. The word check never
refuses it except with capacity (`Wide.decodeWideBytes_eq_decodeBytes`), and after that
refusal the wide reader runs. -/
theorem admitRInfinity_complete (wire : ByteArray) (scalar : Scalar)
    (decoded : Wide.decodeWideBytes wire = .ok scalar) :
    ∃ admitted, admitRInfinity wire = .ok admitted ∧ admitted.scalar = scalar := by
  cases admission : admitRInfinity wire with
  | ok admitted =>
    refine ⟨admitted, rfl, ?_⟩
    have same := admitRInfinity_scalar wire admitted
    rw [decoded] at same
    cases same
    rfl
  | error failure =>
    exfalso
    unfold admitRInfinity at admission
    split at admission
    · cases admission
    · split at admission
      · cases admission
      · rename_i refused
        rw [decoded] at refused
        cases refused
      · rename_i refused
        rw [decoded] at refused
        cases refused
    · rename_i error notCapacity word
      unfold check at word
      split at word
      · rename_i refused
        rw [Wide.decodeWideBytes_eq_decodeBytes wire (by rw [refused]; intro same; cases same),
          refused] at decoded
        cases decoded
      · cases word
        exact notCapacity rfl
      · split at word
        · cases word
        · rename_i outside
          exact outside rfl

#print axioms admitRInfinity_retained
#print axioms admitRInfinity_refusal
#print axioms admitRInfinity_scalar
#print axioms admitRInfinity_complete

end QleisliKernel.CoefficientParadigm
