/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import Fourier

namespace QDTS.Fourier
open QleisliKernel Triangular

/-- Differential against the existing fixed 256-tick symbolic checker.
The ascending source row differs from the old literal descending template. -/
def bounded (a : Artifact) : Bool :=
  let gates := a.gates.map fun
    | .h j => Interference.Gate.hadamard j
    | .cp j k m d => .diagonal [⟨[k,j], m * 2^(8-d)⟩]
  a.gates.all (fun | .h _ => true | .cp _ _ _ d => d ≤ 8) &&
    Qft.matchCompiledCircuit a.width gates a.outputs

def matchesAt (n : Nat) (a : Artifact) : Bool :=
  checkAt project canonical Request.positiveFourier certificate n a

theorem bound_meaning (n : Nat) (a : Artifact) (h : matchesAt n a = true) :
    a = project n (qft n) ∧ Verify n (qft n) :=
  checkAt_sound project canonical Request.positiveFourier certificate n a h

example : checkFamily ⟨true, false⟩ Request.positiveFourier certificate = false := by decide
example : checkFamily canonical Request.noRotations certificate = false := by decide

-- Reuse the same eliminator with a purely structural H-word contract.
private def word : Plan := ⟨false, false⟩
private def wordProof : Evidence decode spec where
  description := word
  contract := .noRotations
  cases := {
    inv := spec .noRotations
    init := rfl
    step := by
      intro n c ih
      simp only [spec] at ih
      simp [spec, decode, word, flatten, row, List.range_succ, ih]
    exit := fun _ _ h => h }

example (n : Nat) :
    flatten ((decode word).instantiate n).body = (List.range n).reverse.map Gate.h :=
  checkFamily_sound word Request.noRotations wordProof (by decide) n

private def wrongPhase : QRIF 3 :=
  ⟨.stage ⟨[(0,2),(1,2)], by simp⟩ (qft 2).body, true⟩

def changedPhase : Artifact := project 3 wrongPhase
def changedOrder : Artifact := { project 2 (qft 2) with outputs := [0,1] }

example : matchesAt 3 changedPhase = false ∧ bounded changedPhase = false := by cbv
example : matchesAt 2 changedOrder = false ∧ bounded changedOrder = false := by cbv
example : matchesAt 3 (project 2 (qft 2)) = false := by decide

-- The phase and order errors really change a coefficient at x = y = 1.
private def oneBit : Interference.Bits := fun i => i == 0
example : denote 3 wrongPhase oneBit oneBit ≠ reference 3 oneBit oneBit := by decide
example : denote 2 { qft 2 with mirror := false } oneBit oneBit ≠
    reference 2 oneBit oneBit := by decide

#print axioms exact_fourier
#print axioms width2048
#print axioms bound_meaning
#print axioms unique_history
#print axioms swaps_axes
end QDTS.Fourier
