import WideResult
import WideMerge

/-! Bounded request binding for the native scalar experiment.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.RInfScalar.WideRequest

open WideWire

def maxFieldBytes : Nat := 256 * 1024

def maxFrameBytes : Nat := 13 + 3 * maxFieldBytes

private def u32 (input : ByteArray) (offset : Nat) : Nat :=
  (List.range 4).foldl (fun value index => value + input[offset + index]!.toNat * 256 ^ index) 0

structure Request where
  operation : UInt8
  left : ByteArray
  right : ByteArray
  proposed : ByteArray

/-- The pilot's operation byte and three little-endian field lengths precede the exact fields. -/
def readFrame (wire : ByteArray) : Except Error Request := do
  if wire.size > maxFrameBytes then throw .capacity
  if wire.size < 13 then throw .invalidWire
  let left := u32 wire 1
  let right := u32 wire 5
  let proposed := u32 wire 9
  if max left (max right proposed) > maxFieldBytes then throw .capacity
  if wire.size != 13 + left + right + proposed then throw .invalidWire
  return ⟨wire[0]!, wire.extract 13 (13 + left), wire.extract (13 + left) (13 + left + right),
    wire.extract (13 + left + right) wire.size⟩

/-- Recompute from the actual operands within the independent Lean bounds. -/
def Request.expected (request : Request) : Except Error WideScalar := do
  match request.operation.toNat with
  | 0 =>
    if request.right.size != 4 then throw .invalidWire
    let some digits := String.fromUTF8? request.left | throw .invalidWire
    WidePhase.checkedPhase (← decodeSignedNumerator digits) (u32 request.right 0)
  | 1 =>
    if !request.right.isEmpty then throw .invalidWire
    (decodeWideBytes request.left).bind WidePhase.checkedConj
  | 2 => WideMerge.checkedAdd (← decodeWideBytes request.left) (← decodeWideBytes request.right)
  | 3 => WideMerge.checkedSub (← decodeWideBytes request.left) (← decodeWideBytes request.right)
  | 4 => WidePhase.checkedMul (← decodeWideBytes request.left) (← decodeWideBytes request.right)
  | _ => throw .invalidWire

def checkFrame (wire : ByteArray) : Except Error WideScalar := do
  let request ← readFrame wire
  WideResult.checkOutput request.expected request.proposed

/-- Every acceptance is bound to operands and the proposal from the same frame. -/
theorem checkFrame_sound (wire : ByteArray) (result : WideScalar) (accepted : checkFrame wire = .ok result) :
    ∃ request, readFrame wire = .ok request ∧ request.expected = .ok result ∧
      encodeWideBytes result = request.proposed := by
  cases parsed : readFrame wire with
  | error failure => simp [checkFrame, parsed, bind, Except.bind] at accepted
  | ok request =>
    simp only [checkFrame, parsed, bind, Except.bind] at accepted
    obtain ⟨computed, decoded⟩ := WideResult.checkOutput_sound _ _ _ accepted
    exact ⟨request, rfl, computed, (decodeWideBytes_sound _ _ decoded).1⟩

/-- Echo the exact verified frame. The proposer may release its bytes only after an exact echo. -/
def acknowledge (wire : ByteArray) : Except Error ByteArray :=
  (checkFrame wire).map fun _ => wire

theorem acknowledge_sound (wire reply : ByteArray) (accepted : acknowledge wire = .ok reply) :
    reply = wire ∧ ∃ request result,
      readFrame wire = .ok request ∧ request.expected = .ok result ∧
      encodeWideBytes result = request.proposed := by
  cases verified : checkFrame wire with
  | error failure => simp [acknowledge, verified, Except.map] at accepted
  | ok result =>
    have exactReply : wire = reply := by simpa [acknowledge, verified, Except.map] using accepted
    obtain ⟨request, parsed, computed, bytes⟩ := checkFrame_sound _ _ verified
    exact ⟨exactReply.symm, request, result, parsed, computed, bytes⟩

#print axioms checkFrame_sound
#print axioms acknowledge_sound

end QleisliKernel.RInfScalar.WideRequest
