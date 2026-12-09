import QleisliKernel.RInfScalar.WidePhase

/-! Recompute one structural phase and accept only its exact canonical proposal (#823).
This is the pure part of `research/rinf-scalar-proof/WidePhaseComputation.lean` at commit a69d1ea34,
over the production scalar types and errors; reading packets and replying are not part of it.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.RInfScalar.Wide.PhaseComputation

/-- A structural phase request: the sign, numerator and exponent of its dyadic coordinate, and
    the proposed canonical bytes of the result. -/
structure Request where
  inverse : Bool
  numerator : Nat
  exponent : Nat
  proposed : ByteArray

/-- The exact wide phase that the request names, recomputed by the checked constructor. -/
def Request.exact (request : Request) : Except Error Scalar :=
  let numerator := Int.ofNat request.numerator
  Wide.checkedPhase (if request.inverse then -numerator else numerator) request.exponent

/-- A recomputed phase together with the proof that the proposal is its canonical encoding. -/
structure Verified (request : Request) where
  scalar : Scalar
  exact : request.exact = .ok scalar
  canonicalProposal : encodeBytes scalar = request.proposed

/-- Recompute the phase, then decode the proposal, then compare their terms. -/
def verify (request : Request) : Except Error (Verified request) :=
  match computed : request.exact with
  | .error error => .error error
  | .ok reference =>
    match decoded : decodeWideBytes request.proposed with
    | .error error => .error error
    | .ok observed =>
      if same : observed.terms = reference.terms then
        .ok ⟨observed, by rw [Scalar.eq_of_terms_eq same]; exact computed,
          encodeBytes_of_decodeWideBytes _ _ decoded⟩
      else .error .invalidWire

/-- A verified result is the exact recomputed phase, and the proposal is its canonical encoding. -/
theorem verify_ok (request : Request) (result : Verified request) :
    request.exact = .ok result.scalar ∧ request.proposed = encodeBytes result.scalar :=
  ⟨result.exact, result.canonicalProposal.symm⟩

/-- A refusal comes from recomputation, from decoding the proposal, or from terms that differ. -/
theorem verify_error (request : Request) (error : Error) (refused : verify request = .error error) :
    request.exact = .error error ∨ ∃ reference, request.exact = .ok reference ∧
      (decodeWideBytes request.proposed = .error error ∨ (error = .invalidWire ∧
        ∃ observed, decodeWideBytes request.proposed = .ok observed ∧ observed.terms ≠ reference.terms)) := by
  unfold verify at refused
  split at refused
  · rename_i failure computed
    cases refused
    exact .inl computed
  · rename_i reference computed
    split at refused
    · rename_i failure decoded
      cases refused
      exact .inr ⟨reference, computed, .inl decoded⟩
    · rename_i observed decoded
      split at refused
      · cases refused
      · rename_i differ
        cases refused
        exact .inr ⟨reference, computed, .inr ⟨rfl, observed, decoded, differ⟩⟩

/-- The canonical encoding of the exact phase is accepted whenever it fits the wire byte limit. -/
theorem verify_complete (request : Request) (scalar : Scalar) (computed : request.exact = .ok scalar)
    (proposal : request.proposed = encodeBytes scalar) (bytes : (encodeBytes scalar).size ≤ 256 * 1024) :
    ∃ result, verify request = .ok result ∧ result.scalar = scalar := by
  obtain ⟨capacity, canonical, valid⟩ := Wide.checkedPhase_profile _ _ scalar computed
  have decoded : decodeWideBytes request.proposed = .ok scalar := by
    rw [proposal]
    exact (decodeWideBytes_eq_ok_iff _ _).mpr ⟨rfl, bytes, capacity, canonical, valid⟩
  refine ⟨⟨scalar, computed, proposal.symm⟩, ?_, rfl⟩
  unfold verify
  split
  · rename_i failure other
    rw [computed] at other
    cases other
  · rename_i reference other
    rw [computed] at other
    cases other
    split
    · rename_i failure other
      rw [decoded] at other
      cases other
    · rename_i observed other
      rw [decoded] at other
      cases other
      simp

#print axioms verify
#print axioms verify_ok
#print axioms verify_error
#print axioms verify_complete

end QleisliKernel.RInfScalar.Wide.PhaseComputation
