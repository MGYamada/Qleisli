import QleisliKernel.RInfScalar

/-! Admission and exact inclusion over the canonical sparse scalar carrier.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.CoefficientParadigm

open RInfScalar

inductive Paradigm where
  | r3 | rInfinity
  deriving BEq, DecidableEq, Repr

def Paradigm.name : Paradigm → String
  | .r3 => "R_3"
  | .rInfinity => "R_infinity"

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

deriving instance DecidableEq for Phase, Coefficient, Term

/-- Canonical inclusion retains the same scalar, including its exact phase. -/
def checkInclusion (original candidate : ByteArray) : Except Error (Inclusion original candidate) := do
  let source ← check .r3 original
  let target ← check .rInfinity candidate
  if same : source.scalar.terms = target.scalar.terms then
    return ⟨source, target, Scalar.eq_of_terms_eq same⟩
  else throw .unequal

end QleisliKernel.CoefficientParadigm
