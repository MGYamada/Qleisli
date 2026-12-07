import WidePhase

/-! Validate a proposed wide arithmetic result against the executable Lean reference.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.RInfScalar.WideResult

open WideWire

deriving instance DecidableEq for Phase, Coefficient, Term

/-- Return a proposed result only when it is canonical and agrees with the reference. -/
def checkOutput (expected : Except Error WideScalar) (proposed : ByteArray) : Except Error WideScalar := do
  let reference ← expected
  let observed ← decodeWideBytes proposed
  if observed.terms = reference.terms then return observed else throw .invalidWire

/-- Every accepted response is both the exact reference result and the decode of the supplied bytes. -/
theorem checkOutput_sound (expected : Except Error WideScalar) (proposed : ByteArray) (result : WideScalar)
    (accepted : checkOutput expected proposed = .ok result) :
    expected = .ok result ∧ decodeWideBytes proposed = .ok result := by
  unfold checkOutput at accepted
  cases expected with
  | error error => cases accepted
  | ok reference =>
    simp only [bind, Except.bind] at accepted
    cases decoded : decodeWideBytes proposed with
    | error error => simp [decoded] at accepted
    | ok observed =>
      simp only [decoded] at accepted
      split at accepted
      · rename_i agrees
        have same : observed = result := Except.ok.inj accepted
        subst result
        rw [WideScalar.eq_of_terms_eq agrees]
        exact ⟨rfl, rfl⟩
      · cases accepted

/-- An exact canonical response passes the comparison. -/
theorem checkOutput_of_agreement (expected : Except Error WideScalar) (proposed : ByteArray) (result : WideScalar)
    (reference : expected = .ok result) (decoded : decodeWideBytes proposed = .ok result) :
    checkOutput expected proposed = .ok result := by
  simp [checkOutput, reference, decoded, bind, Except.bind, pure, Except.pure]

#print axioms checkOutput_sound
#print axioms checkOutput_of_agreement

end QleisliKernel.RInfScalar.WideResult
