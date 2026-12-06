import Protocol.ExecutionView.Packet
import QleisliKernel.CoefficientParadigm

/-! A typed native obligation for canonical scalar bytes. Its checked result
carries no program, execution view, or program acceptance capability.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.ExecutionView.CheckedCoefficient

open Gate
open QleisliKernel.CoefficientParadigm

inductive Checked where
  | admission (paradigm : Paradigm) (wire : ByteArray) (member : Member paradigm wire)
  | inclusion (original candidate : ByteArray) (checked : Inclusion original candidate)

def Checked.fields : Checked → List String
  | .admission paradigm _ _ => [paradigm.name, "membership"]
  | .inclusion _ _ _ => [Paradigm.rInfinity.name, "R_3-inclusion"]

private def scalarError : CoefficientParadigm.Error → Gate.Error
  | .malformed => .packet
  | .capacity => .native .limit
  | .outside => .coefficientDomain
  | .unequal => .native .equation

/-- The payload begins with a tag: 0 for R₃, 1 for R∞, 2 for R₃ → R∞.
Inclusion has a little-endian source length followed by both scalar wires. -/
def read (bytes : ByteArray) : Except Gate.Error Checked := do
  if bytes.size < 2 then throw .packet
  let tag := bytes[0]!
  if tag == 0 || tag == 1 then
    let paradigm := if tag == 0 then Paradigm.r3 else Paradigm.rInfinity
    let wire := bytes.extract 1 bytes.size
    return .admission paradigm wire (← (check paradigm wire).mapError scalarError)
  else if tag == 2 then
    if bytes.size < 7 then throw .packet
    let sourceEnd := 5 + Packet.u32 bytes 1
    if sourceEnd ≤ 5 || sourceEnd ≥ bytes.size then throw .packet
    let source := bytes.extract 5 sourceEnd
    let target := bytes.extract sourceEnd bytes.size
    return .inclusion source target (← (checkInclusion source target).mapError scalarError)
  else throw .packet

def run (bytes : ByteArray) : CheckM Checked := do
  let input ← lift (Packet.read bytes)
  guard (decide (input.scope = .inspection)) .packet
  -- Up to two 256 KiB scalar wires plus the tag and source length.
  guard (input.original.size ≤ 2 * 256 * 1024 + 5) (.native .limit)
  native (Finite.exactWork (Exact.charge input.original.size))
  lift (read input.original)

theorem run_binding (bytes : ByteArray) (checked : Checked) (work left : Nat)
    (ok : (run bytes).run work = (.ok checked, left)) :
    ∃ input, Packet.read bytes = .ok input ∧ input.scope = .inspection ∧
      read input.original = .ok checked := by
  unfold run at ok
  obtain ⟨input, _, parsed, next⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_, _, scopeAccepted, next⟩ := bind_success _ _ _ _ _ next
  obtain ⟨_, _, _, next⟩ := bind_success _ _ _ _ _ next
  obtain ⟨_, _, _, readback⟩ := bind_success _ _ _ _ _ next
  exact ⟨input, (lift_success _ _ _ _ parsed).1,
    of_decide_eq_true (guard_success _ _ _ _ scopeAccepted).1, (lift_success _ _ _ _ readback).1⟩

#print axioms run_binding
#print axioms Member.canonical
#print axioms legacy_admitted
#print axioms checkInclusion

end QleisliKernel.Protocol.ExecutionView.CheckedCoefficient
