import FamilyTests
import Protocol.Qirf

/-! Decode freshly emitted single-root QIRFs. The CLI's separate native
decisions remain mandatory. This executable test cannot authorize execution.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Tests
open QleisliKernel QleisliKernel.Semantics.Raw QleisliKernel.Semantics.Finite
open FamilyInduction.Register

abbrev Subject := Program × Option (Basis × Basis)

def zeroSubject (n : Nat) : Subject := (initZero n, none)
def flipSubject (n : Nat) : Subject := (flipAll n, some ([.bits n], [.bits n]))

variable {C : Type} [Lean.Grind.CommRing C] {n : Nat} {subject : Subject}

theorem zero_bound (s : Scalars C) (bound : IsInstance subject zeroSubject n) :
    subject.2 = none ∧ ZeroMeaning s n subject.1 :=
  bound.transfer (fun k p => p.2 = none ∧ ZeroMeaning s k p.1)
    (fun k => ⟨rfl, init_zero s k⟩)

theorem flip_bound (s : Scalars C) (bound : IsInstance subject flipSubject n) :
    subject.2 = some ([.bits n],[.bits n]) ∧ FlipMeaning s n subject.1 :=
  bound.transfer (fun k p => p.2 = some ([.bits k],[.bits k]) ∧ FlipMeaning s k p.1)
    (fun k => ⟨rfl, flip_all s k⟩)

-- Equal widths do not identify interfaces. A missing zero-bit input also fails.
example : ¬ IsInstance (flipAll 1, some ([.bit],[.bits 1])) flipSubject 1 := by decide
example : ¬ IsInstance (flipAll 0, none) flipSubject 0 := by decide

/-- Reject extra graphs, classical data and observing operations. Every field
of the remaining Raw program and typed root interface participates in equality. -/
def decode (bytes : ByteArray) : Option Subject := do
  let (.ok (artifact,order),_) := (Protocol.Qirf.read bytes).run exactWorkLimit | none
  guard (order == #[0] && artifact.root == 0 && artifact.programs.size == 1 &&
    artifact.sources.isEmpty && artifact.entries.isEmpty)
  let p ← artifact.programs[0]?
  guard (p.classicalInputs.isEmpty && p.classicalOutputs.isEmpty)
  let ops ← p.operations.mapM fun
    | .pure op => some op
    | _ => none
  return (⟨p.inputs,ops,p.outputs,p.effect⟩, artifact.rootInterface)

def checkOne (path : System.FilePath) (n : Nat) (family : Nat → Subject)
    (matrix : Semantics.Exact.Matrix) : IO Unit := do
  let some subject := decode (← IO.FS.readBinFile path)
    | throw (IO.userError s!"{path}: invalid single-root pure QIRF")
  unless decide (IsInstance subject family n) do
    throw (IO.userError s!"{path}: wrong ordered interface or Raw substitution")
  unless agrees subject.1 matrix do
    throw (IO.userError s!"{path}: bounded exact matrix mismatch")
  IO.println s!"{path.fileName.getD ""} matches the checked family and independent exact matrix"

end FamilyInduction.Tests

open FamilyInduction.Tests FamilyInduction.Register

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected the directory of closed instances")
  let root := System.FilePath.mk directory
  for n in [0,1,2,3] do
    checkOne (root / s!"init_zero.{n}.qirf") n zeroSubject (zeroColumn n)
    checkOne (root / s!"flip_all.{n}.qirf") n flipSubject (complement n)
