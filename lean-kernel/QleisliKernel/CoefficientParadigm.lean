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

/-- R∞ membership carries the canonical scalar from the wide decoder. -/
structure RInfinityAdmission (wire : ByteArray) where
  scalar : Scalar
  decoded : Wide.decodeWideBytes wire = .ok scalar

/-- Decode R∞ directly in the wide profile. R₃ and inclusion use `check`. -/
def admitRInfinity (wire : ByteArray) : Except Error (RInfinityAdmission wire) :=
  match decoded : Wide.decodeWideBytes wire with
  | .ok scalar => .ok ⟨scalar, decoded⟩
  | .error .invalidWire => .error .malformed
  | .error .capacity => .error .capacity

theorem admitRInfinity_complete (wire : ByteArray) (scalar : Scalar)
    (decoded : Wide.decodeWideBytes wire = .ok scalar) :
    ∃ admitted, admitRInfinity wire = .ok admitted ∧ admitted.scalar = scalar := by
  refine ⟨⟨scalar, decoded⟩, ?_, rfl⟩
  unfold admitRInfinity
  split
  · rename_i actual result
    rw [decoded] at result
    cases result
    rfl
  · rename_i result
    rw [decoded] at result
    cases result
  · rename_i result
    rw [decoded] at result
    cases result

/-- The wide reader keeps the decoded scalar of every successful legacy member. -/
theorem admitRInfinity_retained (wire : ByteArray) (member : Member .rInfinity wire) :
    ∃ admitted, admitRInfinity wire = .ok admitted ∧ admitted.scalar = member.scalar :=
  admitRInfinity_complete wire member.scalar (Wide.decodeWideBytes_of_decodeBytes _ _ member.decoded)

#print axioms admitRInfinity_complete
#print axioms admitRInfinity_retained

end QleisliKernel.CoefficientParadigm
