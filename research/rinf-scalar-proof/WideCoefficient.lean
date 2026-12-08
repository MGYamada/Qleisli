import Protocol.VerificationRequest
import WideWire

/-! Candidate wide R∞ membership replay over the native coefficient request.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0. -/

namespace QleisliKernel.RInfScalar.WideCoefficient

open Protocol Protocol.ExecutionView Gate WideWire

structure Admission (wire : ByteArray) where
  scalar : WideScalar
  decoded : decodeWideBytes wire = .ok scalar

theorem Admission.canonicalBytes {wire : ByteArray} (value : Admission wire) :
    encodeWideBytes value.scalar = wire :=
  (decodeWideBytes_sound _ _ value.decoded).1

private def readWide (wire : ByteArray) : Except Gate.Error (Admission wire) :=
  match decoded : decodeWideBytes wire with
  | .ok scalar => .ok ⟨scalar, decoded⟩
  | .error .invalidWire => .error .packet
  | .error .capacity => .error (.native .limit)

/-- Every previously admitted R∞ wire retains the same exact terms. -/
theorem readWide_of_word (wire : ByteArray) (scalar : Scalar) (decoded : decodeBytes wire = .ok scalar) :
    ∃ result, readWide wire = .ok result ∧ result.scalar.terms = scalar.terms := by
  have wide := decodeWideBytes_of_decodeBytes wire scalar decoded
  refine ⟨⟨ofWord scalar, wide⟩, ?_, rfl⟩
  unfold readWide
  split
  · rename_i result parsed
    have same := Except.ok.inj (parsed.symm.trans wide)
    subst result
    rfl
  · simp_all
  · simp_all

inductive Checked where
  | retained (value : CheckedCoefficient.Checked)
  | wide (wire : ByteArray) (value : Admission wire)

private def selectsWide (body : ByteArray) : Bool :=
  decide (2 ≤ body.size) && body[0]! == 1

private def runInput (packet : ByteArray) (input : Packet.Input) : CheckM Checked := do
  if selectsWide input.original then
    guard (decide (input.scope = .inspection)) .packet
    guard (input.original.size ≤ 2 * 256 * 1024 + 5) (.native .limit)
    native (Finite.exactWork (Exact.charge input.original.size))
    let wire := input.original.extract 1 input.original.size
    return .wide wire (← lift (readWide wire))
  else
    return .retained (← CheckedCoefficient.run packet)

def run (packet : ByteArray) : CheckM Checked := do
  runInput packet (← lift (Packet.read packet))

/-- R₃, inclusion and unrecognized tags return the exact existing result and budget. -/
theorem run_retained (packet : ByteArray) (input : Packet.Input) (work : Nat)
    (parsed : Packet.read packet = .ok input) (legacy : selectsWide input.original = false) :
    (run packet).run work =
      let (value, left) := (CheckedCoefficient.run packet).run work
      (value.map Checked.retained, left) := by
  simp only [run, parsed, bind_run]
  change (runInput packet input).run work = _
  simp only [runInput, legacy, Bool.false_eq_true, ite_false, bind_run]
  cases (CheckedCoefficient.run packet).run work with
  | mk value left => cases value <;> rfl

/-- A wide decision binds the selected canonical bytes and exact scalar to the
    original inspection input. This decision carries only scalar membership. -/
theorem run_wide_binding (packet wire : ByteArray) (value : Admission wire) (work left : Nat)
    (accepted : (run packet).run work = (.ok (.wide wire value), left)) :
    ∃ input, Packet.read packet = .ok input ∧ input.scope = .inspection ∧
      input.original[0]! = 1 ∧ wire = input.original.extract 1 input.original.size ∧
      encodeWideBytes value.scalar = wire ∧ (Exact.charge input.original.size).run work = (.ok (), left) := by
  unfold run at accepted
  obtain ⟨input, _, parsed, next⟩ := bind_success _ _ _ _ _ accepted
  unfold runInput at next
  split at next
  · rename_i tag
    obtain ⟨_, _, scope, next⟩ := bind_success _ _ _ _ _ next
    obtain ⟨_, beforeCharge, bounded, next⟩ := bind_success _ _ _ _ _ next
    obtain ⟨_, afterCharge, charged, next⟩ := bind_success _ _ _ _ _ next
    obtain ⟨_, afterRead, read, last⟩ := bind_success _ _ _ _ _ next
    have payload : input.original.extract 1 input.original.size = wire := by cases last; rfl
    have selected : 2 ≤ input.original.size ∧ input.original[0]! = 1 := by
      simpa only [selectsWide, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using tag
    have initialWork : beforeCharge = work := (guard_success _ _ _ _ bounded).2.trans
      ((guard_success _ _ _ _ scope).2.trans (lift_success _ _ _ _ parsed).2)
    have finalWork : afterCharge = left := (lift_success _ _ _ _ read).2.symm.trans
      (show afterRead = left from congrArg Prod.snd last)
    have charge := Finite.exactWork_success _ _ _ _ (native_success _ _ _ _ charged)
    rw [initialWork, finalWork] at charge
    exact ⟨input, (lift_success _ _ _ _ parsed).1,
      of_decide_eq_true (guard_success _ _ _ _ scope).1,
      selected.2, payload.symm, value.canonicalBytes, charge⟩
  · obtain ⟨_, _, _, last⟩ := bind_success _ _ _ _ _ next
    cases last

private def Checked.fields : Checked → List String
  | .retained value => value.fields
  | .wide _ _ => [CoefficientParadigm.Paradigm.rInfinity.name, "membership"]

/-- Exercise only the candidate coefficient mode in the existing request format. -/
def reply (bytes : ByteArray) : NativeContext.Reply :=
  let failure (error : Gate.Error) : NativeContext.Reply :=
    ⟨false, VerificationRequest.resultLines bytes ["error", Native.errorCode error]⟩
  match VerificationRequest.read bytes with
  | .error error => failure error
  | .ok request =>
    if request.obligation != .coefficient then failure .packet
    else
      match ((run request.packet).run request.work).1 with
      | .error (.native (.arithmetic .workLimit))
      | .error (.native (.arithmetic .arithmeticCapacity)) => failure (.native .limit)
      | .error error => failure error
      | .ok value =>
        ⟨true, VerificationRequest.resultLines bytes
          ([NativeContext.Mode.status .coefficient, toString Packet.Edition.e2026.code, productVersion,
            NativeContext.Mode.name .coefficient, Packet.Scope.inspection.name] ++ value.fields)⟩

#print axioms readWide_of_word
#print axioms run_retained
#print axioms run_wide_binding

end QleisliKernel.RInfScalar.WideCoefficient
