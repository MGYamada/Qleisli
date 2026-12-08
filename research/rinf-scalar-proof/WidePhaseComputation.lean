import Protocol.VerificationRequest
import WideResult

/-! Recompute one structural phase before the compiler uses its exact proposal.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.RInfScalar.WidePhaseComputation

open Protocol Protocol.ExecutionView Gate WideWire

structure Request where
  inverse : Bool
  numerator : Nat
  exponent : Nat
  proposed : ByteArray

def Request.exact (request : Request) : Except Error WideScalar :=
  let numerator := Int.ofNat request.numerator
  WidePhase.checkedPhase (if request.inverse then -numerator else numerator) request.exponent

structure Verified (request : Request) where
  scalar : WideScalar
  exact : request.exact = .ok scalar
  canonicalProposal : encodeWideBytes scalar = request.proposed

private def verify (request : Request) : Except Gate.Error (Verified request) :=
  match checked : WideResult.checkOutput request.exact request.proposed with
  | .ok scalar =>
    let sound := WideResult.checkOutput_sound _ _ _ checked
    .ok ⟨scalar,sound.1,(decodeWideBytes_sound _ _ sound.2).1⟩
  | .error .capacity => .error (.native .limit)
  | .error .invalidWire => .error .packet

def read (input : Packet.Input) : Except Gate.Error Request := do
  let original := input.original
  if input.scope != .inspection || original.size ≤ 10 || original[0]! != 3 || original[1]! > 1 then
    throw .packet
  let exponent := Packet.u32 original 6
  if exponent > maxExponent || original.size > 10 + 256 * 1024 then throw (.native .limit)
  let numerator := Packet.u32 original 2
  if numerator != 0 && numerator.log2 ≥ exponent then throw .packet
  return ⟨original[1]! == 1,numerator,exponent,original.extract 10 original.size⟩

structure Decision (packet : ByteArray) where
  input : Packet.Input
  parsed : Packet.read packet = .ok input
  request : Request
  original : read input = .ok request
  verified : Verified request

def run (packet : ByteArray) : CheckM (Decision packet) := do
  match parsed : Packet.read packet with
  | .error failure => throw failure
  | .ok input =>
    match original : read input with
    | .error failure => throw failure
    | .ok request =>
      native (Finite.exactWork (Exact.charge (request.exponent + input.original.size)))
      return ⟨input,parsed,request,original,← lift (verify request)⟩

/-- The returned bytes are the exact scalar obtained from the operands of the
same independently decoded packet. -/
theorem Decision.exactPacket {packet : ByteArray} (result : Decision packet) :
    ∃ input request scalar, Packet.read packet = .ok input ∧ read input = .ok request ∧
      request.exact = .ok scalar ∧ encodeWideBytes scalar = request.proposed :=
  ⟨result.input,result.request,result.verified.scalar,result.parsed,result.original,
    result.verified.exact,result.verified.canonicalProposal⟩

def reply (bytes : ByteArray) : NativeContext.Reply :=
  let failure (error : Gate.Error) : NativeContext.Reply :=
    ⟨false,VerificationRequest.resultLines bytes ["error", Native.errorCode error]⟩
  match VerificationRequest.read bytes with
  | .error error => failure error
  | .ok request =>
    if request.obligation != .coefficient then failure .packet
    else match ((run request.packet).run request.work).1 with
      | .error (.native (.arithmetic .workLimit)) => failure (.native .limit)
      | .error error => failure error
      | .ok decision =>
        ⟨true,VerificationRequest.resultLines bytes
          [NativeContext.Mode.status .coefficient, toString decision.input.edition.code,
            productVersion, NativeContext.Mode.name .coefficient, decision.input.scope.name,
            "R_infty", "phase-computation"]⟩

#print axioms Decision.exactPacket

end QleisliKernel.RInfScalar.WidePhaseComputation
