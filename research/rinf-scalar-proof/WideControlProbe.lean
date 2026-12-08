import Protocol.VerificationRequest
import WideControl
import WideCoefficient
import WidePhaseComputation
import PeerWire

/-! Replay the compiler's original hierarchy-control request with wide coefficients.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.Hierarchical.WideControlProbe

open Protocol Protocol.ExecutionView Gate
open RInfScalar.WideWire
open CheckedHierarchy.Modes (Core checkCore)

structure Checked where
  decision : NativeContext.Decision .hierarchyCoefficient
  matrices : List WideControl.Matrix

private def check (request : VerificationRequest.Request) : CheckM Checked := do
  guard (decide (request.obligation = .hierarchyCoefficient)) .packet
  let input ← lift (Packet.read request.packet)
  guard (decide (input.scope = .execution) && input.original.size > 2 &&
    input.original[0]! == 1 && input.original[1]! == 1) .packet
  guard (framed input.graph) .invalidView
  let core ← lift (checkCore .controlRequest (input.original.extract 2 input.original.size) true)
  let .request packet structural := core | throw .packet
  let leaves ← native (HierarchyView.reconstructLeaves core.requests)
  native (HierarchicalFinite.checkPairs packet.artifact packet.request packet.pairs structural.binding.requests)
  let controls ← native (packet.controls.toList.mapM (WideControl.check packet.artifact))
  let description ← native (core.plan leaves)
  let expected ← lift ((encode description).mapError fun _ => .encoding)
  guard (input.graph.data == expected.data) .decodedView
  native (Finite.exactWork (Exact.charge (CheckedHierarchyCoefficient.visits core)))
  if admitted : CheckedHierarchyCoefficient.coreAdmitted .rInfinity core = true then
    let value : CheckedHierarchyCoefficient.Checked :=
      ⟨.membership .rInfinity, .control, ⟨core, leaves⟩, admitted⟩
    return ⟨⟨input.edition, input.scope, value⟩, controls⟩
  else throw .coefficientDomain

theorem check_binding (request : VerificationRequest.Request) (result : Checked)
    (work left : Nat) (ok : (check request).run work = (.ok result,left)) :
    ∃ input packet structural beforeLeaves afterLeaves leaves beforeControls afterControls afterView description,
      Packet.read request.packet = .ok input ∧
      result.decision.edition = input.edition ∧ result.decision.scope = input.scope ∧
      checkCore .controlRequest (input.original.extract 2 input.original.size) true =
        .ok (.request packet structural) ∧
      result.decision.value.hierarchy.core = .request packet structural ∧
      result.decision.value.hierarchy.matrices = leaves ∧
      (HierarchyView.reconstructLeaves (Core.request packet structural).requests).run beforeLeaves =
        (.ok leaves,afterLeaves) ∧
      (packet.controls.toList.mapM (WideControl.check packet.artifact)).run beforeControls =
        (.ok result.matrices,afterControls) ∧
      ((Core.request packet structural).plan leaves).run afterControls = (.ok description,afterView) ∧
      encode description = .ok input.graph := by
  unfold check at ok
  obtain ⟨_,_,_,rest⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨input,_,parsed,rest⟩ := bind_success _ _ _ _ _ rest
  obtain ⟨_,_,_,rest⟩ := bind_success _ _ _ _ _ rest
  obtain ⟨_,_,_,rest⟩ := bind_success _ _ _ _ _ rest
  obtain ⟨core,beforeLeaves,checked,rest⟩ := bind_success _ _ _ _ _ rest
  cases core <;> try cases rest
  case request packet structural =>
    obtain ⟨leaves,afterLeaves,rebuilt,rest⟩ := bind_success _ _ _ _ _ rest
    obtain ⟨_,beforeControls,_,rest⟩ := bind_success _ _ _ _ _ rest
    obtain ⟨controls,afterControls,replayed,rest⟩ := bind_success _ _ _ _ _ rest
    obtain ⟨description,afterView,view,rest⟩ := bind_success _ _ _ _ _ rest
    obtain ⟨expected,_,encoded,rest⟩ := bind_success _ _ _ _ _ rest
    obtain ⟨_,_,equalView,rest⟩ := bind_success _ _ _ _ _ rest
    obtain ⟨_,_,_,rest⟩ := bind_success _ _ _ _ _ rest
    split at rest
    · cases rest
      have data : input.graph.data = expected.data := beq_iff_eq.mp
        (guard_success _ _ _ _ equalView).1
      have same : input.graph = expected := congrArg ByteArray.mk data
      have encoder : encode description = .ok input.graph := by
        have lifted := (lift_success _ _ _ _ encoded).1
        rw [same]
        cases encoding : encode description with
        | error error => rw [encoding] at lifted; cases lifted
        | ok result =>
          rw [encoding] at lifted
          have sameResult : result = expected := by
            simpa only [Except.mapError, Except.ok.injEq] using lifted
          rw [sameResult]
      exact ⟨input,packet,structural,beforeLeaves,afterLeaves,leaves,beforeControls,afterControls,afterView,description,
        (lift_success _ _ _ _ parsed).1,rfl,rfl,(lift_success _ _ _ _ checked).1,rfl,rfl,
        native_success _ _ _ _ rebuilt,native_success _ _ _ _ replayed,
        native_success _ _ _ _ view,encoder⟩
    · cases rest

private def appendMatrix (bytes : ByteArray) (matrix : WideControl.Matrix) :
    Except RInfScalar.Error ByteArray := do
  if bytes.size + 16 > 1024 * 1024 then throw .capacity
  matrix.entries.foldlM (fun bytes entry => do
    let wire ← encodeWideBytesChecked entry
    if bytes.size + wire.size + 16 > 1024 * 1024 then throw .capacity
    return bytes ++ s!"{wire.size}\n".toUTF8 ++ wire)
    (bytes ++ s!"{matrix.rows} {matrix.cols}\n".toUTF8)

private def wideError : Gate.Error → Gate.Error
  | .native (.arithmetic .workLimit)
  | .native (.arithmetic .arithmeticCapacity) => .native .limit
  | failure => failure

def reportMatrices (bytes : ByteArray) : IO UInt32 := do
  let result := do
    let request ← VerificationRequest.read bytes
    (check request).run request.work |>.1
  match result with
  | .error failure =>
    IO.eprintln (Native.errorCode (wideError failure))
    return 1
  | .ok checked =>
    PeerWire.writeResult (checked.matrices.foldlM appendMatrix s!"{checked.matrices.length}\n".toUTF8)

/-- Inspect only the selector in the original packet. The selected checker
itself validates the complete envelope, scope and original bytes. -/
private def selectsWideControl (request : VerificationRequest.Request) : Bool :=
  decide (request.obligation = .hierarchyCoefficient) &&
    request.packet[28]? == some 1 && request.packet[29]? == some 1

def reply (bytes : ByteArray) : NativeContext.Reply :=
  match VerificationRequest.read bytes with
  | .ok request =>
    if selectsWideControl request then
      let (result,left) := (check request).run request.work
      let original := NativeContext.reply .hierarchyCoefficient request.work
        ((result.map Checked.decision).mapError wideError) left
      ⟨original.success,VerificationRequest.resultLines bytes original.lines.tail⟩
    else if request.obligation == .coefficient then
      if request.packet[28]? == some 3 then
        RInfScalar.WidePhaseComputation.reply bytes
      else RInfScalar.WideCoefficient.reply bytes
    else VerificationRequest.reply bytes
  | .error _ => VerificationRequest.reply bytes

#print axioms check_binding

end QleisliKernel.Hierarchical.WideControlProbe

open QleisliKernel in
def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | [] =>
    let bytes ← PeerWire.readStdin Protocol.VerificationRequest.maxInputBytes
    Hierarchical.WideControlProbe.reportMatrices bytes
  | ["--verify-request"] =>
    let bytes ← PeerWire.readStdin Protocol.VerificationRequest.maxInputBytes
    let reply := Hierarchical.WideControlProbe.reply bytes
    IO.println (String.intercalate "\n" reply.lines)
    return if reply.success then 0 else 1
  | _ => return 2
