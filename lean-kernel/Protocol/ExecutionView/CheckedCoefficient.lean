import Protocol.ExecutionView.Packet
import QleisliKernel.CoefficientParadigm
import QleisliKernel.RInfScalar.PhaseComputation

/-! A typed native obligation for canonical scalar bytes. Its checked result
carries no program, execution view, or program acceptance capability.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.ExecutionView.CheckedCoefficient

open Gate
open QleisliKernel.CoefficientParadigm
open QleisliKernel.RInfScalar.Wide
  (PhaseComputation.Request PhaseComputation.Verified PhaseComputation.verify)

inductive Checked where
  | admission (paradigm : Paradigm) (wire : ByteArray) (member : Member paradigm wire)
  | inclusion (original candidate : ByteArray) (checked : Inclusion original candidate)
  | wideAdmission (wire : ByteArray) (member : WideMember wire)
  | phaseComputation (request : PhaseComputation.Request)
      (verified : PhaseComputation.Verified request)

def Checked.fields : Checked → List String
  | .admission paradigm _ _ => [paradigm.name, "membership"]
  | .inclusion _ _ _ => [Paradigm.rInfinity.name, "R_3-inclusion"]
  | .wideAdmission _ _ => [Paradigm.rInfinity.name, "membership"]
  | .phaseComputation _ _ => [Paradigm.rInfinity.name, "phase-computation"]

private def scalarError : CoefficientParadigm.Error → Gate.Error
  | .malformed => .packet
  | .capacity => .native .limit
  | .outside => .coefficientDomain
  | .unequal => .native .equation

private def wireError : RInfScalar.Error → Gate.Error
  | .invalidWire => .packet
  | .capacity => .native .limit

private def Checked.ofRInfinity {wire : ByteArray} : RInfinityAdmission wire → Checked
  | .word member => .admission .rInfinity wire member
  | .wide member => .wideAdmission wire member

/-- The payload begins with a tag: 0 for R₃, 1 for R∞, 2 for R₃ → R∞.
Inclusion has a little-endian source length followed by both scalar wires.
Tag 3 is read by `readPhase`, because its check is charged after its header. -/
def read (bytes : ByteArray) : Except Gate.Error Checked := do
  if bytes.size < 2 then throw .packet
  let tag := bytes[0]!
  if tag == 0 then
    let wire := bytes.extract 1 bytes.size
    return .admission .r3 wire (← (check .r3 wire).mapError scalarError)
  else if tag == 1 then
    let wire := bytes.extract 1 bytes.size
    return Checked.ofRInfinity (← (admitRInfinity wire).mapError scalarError)
  else if tag == 2 then
    if bytes.size < 7 then throw .packet
    let sourceEnd := 5 + Packet.u32 bytes 1
    if sourceEnd ≤ 5 || sourceEnd ≥ bytes.size then throw .packet
    let source := bytes.extract 5 sourceEnd
    let target := bytes.extract sourceEnd bytes.size
    return .inclusion source target (← (checkInclusion source target).mapError scalarError)
  else throw .packet

/-- Tag 3: `[3, inverse, u32 LE numerator, u32 LE exponent, proposal]`, with the bounds of
`Artifact.angleValid`: a u32 numerator below `2 ^ exponent` and an exponent within `maxExponent`. -/
def readPhase (original : ByteArray) : Except Gate.Error PhaseComputation.Request := do
  if original.size ≤ 10 || original[0]! != 3 || original[1]! > 1 then throw .packet
  let exponent := Packet.u32 original 6
  if exponent > RInfScalar.maxExponent || original.size > 10 + 256 * 1024 then
    throw (.native .limit)
  let numerator := Packet.u32 original 2
  if numerator != 0 && numerator.log2 ≥ exponent then throw .packet
  return ⟨original[1]! == 1, numerator, exponent, original.extract 10 original.size⟩

/-- Charge the exponent, recompute the named phase and accept only its canonical bytes. -/
def runPhase (original : ByteArray) : CheckM Checked := do
  let request ← lift (readPhase original)
  native (Finite.exactWork (Exact.charge request.exponent))
  return .phaseComputation request (← lift ((PhaseComputation.verify request).mapError wireError))

def run (bytes : ByteArray) : CheckM Checked := do
  let input ← lift (Packet.read bytes)
  guard (decide (input.scope = .inspection)) .packet
  -- Up to two 256 KiB scalar wires plus the tag and source length.
  guard (input.original.size ≤ 2 * 256 * 1024 + 5) (.native .limit)
  native (Finite.exactWork (Exact.charge input.original.size))
  if input.original[0]! == 3 then runPhase input.original
  else lift (read input.original)

private theorem charge_ok (amount work left : Nat)
    (ok : (native (Finite.exactWork (Exact.charge amount))).run work = (.ok (), left)) :
    left + amount = work := by
  have charged := Finite.exactWork_success _ _ _ _ (native_success _ _ _ _ ok)
  change (if amount > work then (Except.error Exact.Error.workLimit, work)
    else (Except.ok (), work - amount) : Except Exact.Error Unit × Nat) = (.ok (), left) at charged
  split at charged
  · cases charged
  · rename_i enough
    cases charged
    omega

/-- Success binds the original inspection packet. Tags other than 3 are the result of `read`
and are charged the original size. Tag 3 is the header that `readPhase` returns, a verified
phase, and is charged the original size plus the exponent. -/
theorem run_binding (bytes : ByteArray) (checked : Checked) (work left : Nat)
    (ok : (run bytes).run work = (.ok checked, left)) :
    ∃ input, Packet.read bytes = .ok input ∧ input.scope = .inspection ∧
      ((input.original[0]! ≠ 3 ∧ read input.original = .ok checked ∧
          left + input.original.size = work) ∨
       (input.original[0]! = 3 ∧ ∃ request verified, readPhase input.original = .ok request ∧
          checked = .phaseComputation request verified ∧
          left + input.original.size + request.exponent = work)) := by
  unfold run at ok
  obtain ⟨input, afterRead, parsed, next⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_, afterScope, scopeAccepted, next⟩ := bind_success _ _ _ _ _ next
  obtain ⟨_, afterSize, sized, next⟩ := bind_success _ _ _ _ _ next
  obtain ⟨_, afterCharge, charged, next⟩ := bind_success _ _ _ _ _ next
  have read₁ := lift_success _ _ _ _ parsed
  have scope₁ := guard_success _ _ _ _ scopeAccepted
  have size₁ := (guard_success _ _ _ _ sized).2
  have size₂ := charge_ok _ _ _ charged
  refine ⟨input, read₁.1, of_decide_eq_true scope₁.1, ?_⟩
  split at next
  · rename_i tag
    unfold runPhase at next
    obtain ⟨request, afterHeader, header, next⟩ := bind_success _ _ _ _ _ next
    obtain ⟨_, afterPhase, phaseCharged, next⟩ := bind_success _ _ _ _ _ next
    obtain ⟨verified, afterVerify, verifiedOk, last⟩ := bind_success _ _ _ _ _ next
    cases last
    have header₁ := lift_success _ _ _ _ header
    have phase₁ := charge_ok _ _ _ phaseCharged
    have verify₁ := (lift_success _ _ _ _ verifiedOk).2
    refine .inr ⟨beq_iff_eq.mp tag, request, verified, header₁.1, rfl, ?_⟩
    omega
  · rename_i tag
    have readback := lift_success _ _ _ _ next
    exact .inl ⟨fun same => tag (beq_iff_eq.mpr same), readback.1, by omega⟩

private theorem except_bind_ok {ε α β : Type} {e : Except ε α} {f : α → Except ε β} {v : β}
    (ok : (e >>= f) = .ok v) : ∃ x, e = .ok x ∧ f x = .ok v := by
  cases e with
  | error error => cases ok
  | ok x => exact ⟨x, rfl, ok⟩

/-- `read` never returns a phase decision, so a tag-3 decision comes only from `runPhase`. -/
theorem read_not_phase (original : ByteArray) (request : PhaseComputation.Request)
    (verified : PhaseComputation.Verified request) :
    read original ≠ .ok (.phaseComputation request verified) := by
  intro accepted
  unfold read at accepted
  by_cases small : original.size < 2
  · rw [ite_eq_left small] at accepted
    cases accepted
  · rw [ite_eq_right small] at accepted
    by_cases zero : (original[0]! == 0) = true
    · rw [ite_eq_left zero] at accepted
      obtain ⟨_, _, last⟩ := except_bind_ok accepted
      cases last
    · rw [ite_eq_right zero] at accepted
      by_cases one : (original[0]! == 1) = true
      · rw [ite_eq_left one] at accepted
        obtain ⟨admitted, _, last⟩ := except_bind_ok accepted
        cases admitted <;> cases last
      · rw [ite_eq_right one] at accepted
        by_cases two : (original[0]! == 2) = true
        · rw [ite_eq_left two] at accepted
          by_cases short : original.size < 7
          · rw [ite_eq_left short] at accepted
            cases accepted
          · rw [ite_eq_right short] at accepted
            by_cases bad : (decide (5 + Packet.u32 original 1 ≤ 5) ||
                decide (5 + Packet.u32 original 1 ≥ original.size)) = true
            · rw [ite_eq_left bad] at accepted
              cases accepted
            · rw [ite_eq_right bad] at accepted
              obtain ⟨_, _, last⟩ := except_bind_ok accepted
              cases last
        · rw [ite_eq_right two] at accepted
          cases accepted

/-- Tag 1 keeps the word result: a word member is the same `.admission` decision as before. -/
theorem read_rInfinity_word (original : ByteArray)
    (member : Member .rInfinity (original.extract 1 original.size))
    (size : ¬ original.size < 2) (tag : original[0]! = 1)
    (word : check .rInfinity (original.extract 1 original.size) = .ok member) :
    read original = .ok (.admission .rInfinity _ member) := by
  unfold read
  rw [ite_eq_right size, ite_eq_right (by simp [tag]), ite_eq_left (by simp [tag])]
  dsimp only
  rw [admitRInfinity_retained _ _ word]
  rfl

/-- Tag 1 keeps every word refusal other than `capacity`. -/
theorem read_rInfinity_refusal (original : ByteArray) (error : CoefficientParadigm.Error)
    (size : ¬ original.size < 2) (tag : original[0]! = 1)
    (word : check .rInfinity (original.extract 1 original.size) = .error error)
    (retained : error ≠ .capacity) :
    read original = .error (scalarError error) := by
  unfold read
  rw [ite_eq_right size, ite_eq_right (by simp [tag]), ite_eq_left (by simp [tag])]
  dsimp only
  rw [admitRInfinity_refusal _ _ word retained]
  rfl

/-- The tag-3 operands are the bytes of the original frame, within the bounds of `angleValid`. -/
theorem readPhase_operands (original : ByteArray) (request : PhaseComputation.Request)
    (ok : readPhase original = .ok request) :
    original[0]! = 3 ∧ original[1]! ≤ 1 ∧ request.inverse = (original[1]! == 1) ∧
      request.numerator = Packet.u32 original 2 ∧ request.exponent = Packet.u32 original 6 ∧
      request.exponent ≤ RInfScalar.maxExponent ∧
      (request.numerator = 0 ∨ request.numerator.log2 < request.exponent) ∧
      request.proposed = original.extract 10 original.size := by
  unfold readPhase at ok
  by_cases header : (original.size ≤ 10 || original[0]! != 3 || original[1]! > 1) = true
  · rw [ite_eq_left header] at ok
    cases ok
  · rw [ite_eq_right header] at ok
    by_cases large : (Packet.u32 original 6 > RInfScalar.maxExponent ||
        original.size > 10 + 256 * 1024) = true
    · rw [ite_eq_left large] at ok
      cases ok
    · rw [ite_eq_right large] at ok
      by_cases wide : (Packet.u32 original 2 != 0 &&
          (Packet.u32 original 2).log2 ≥ Packet.u32 original 6) = true
      · rw [ite_eq_left wide] at ok
        cases ok
      · rw [ite_eq_right wide] at ok
        cases ok
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
          Decidable.not_not, Bool.and_eq_true, not_and, Nat.not_le] at header large wide
        refine ⟨header.1.2, ?_, rfl, rfl, rfl, Nat.not_lt.mp large.1, ?_, rfl⟩
        · exact UInt8.not_lt.mp header.2
        · by_cases zero : Packet.u32 original 2 = 0
          · exact .inl zero
          · exact .inr (wide zero)

/-- Port of `Decision.exactPacket` from the research module `WidePhaseComputation` at commit
a69d1ea34 (since removed): an accepted tag-3 decision is the exact recomputed phase named by the
operands of the same independently read packet, and the proposal is its canonical encoding. -/
theorem phaseComputation_exact (bytes : ByteArray) (request : PhaseComputation.Request)
    (verified : PhaseComputation.Verified request) (work left : Nat)
    (ok : (run bytes).run work = (.ok (.phaseComputation request verified), left)) :
    ∃ input, Packet.read bytes = .ok input ∧ input.scope = .inspection ∧
      readPhase input.original = .ok request ∧
      request.exact = .ok verified.scalar ∧
      request.proposed = RInfScalar.encodeBytes verified.scalar := by
  obtain ⟨input, parsed, scope, branch⟩ := run_binding _ _ _ _ ok
  rcases branch with ⟨_, readback, _⟩ | ⟨_, request', verified', header, same, _⟩
  · exact absurd readback (read_not_phase _ _ _)
  · cases same
    exact ⟨input, parsed, scope, header,
      RInfScalar.Wide.PhaseComputation.verify_ok request verified⟩

#print axioms run_binding
#print axioms read_rInfinity_word
#print axioms read_rInfinity_refusal
#print axioms read_not_phase
#print axioms readPhase_operands
#print axioms phaseComputation_exact
#print axioms Member.canonical
#print axioms legacy_admitted
#print axioms checkInclusion

end QleisliKernel.Protocol.ExecutionView.CheckedCoefficient
