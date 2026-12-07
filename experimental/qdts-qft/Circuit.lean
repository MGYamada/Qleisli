/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import Family
import QleisliKernel.QftGraph
import QleisliKernel.RInfScalar

/-! An indexed projection of a triangular H/controlled-phase circuit on one
ordered Bits register. No checks here are used by the native protocol. -/
namespace QDTS.Triangular
open QleisliKernel Interference

/-- At stage j the H target is j. Rotations act on a lower wire k with
positive angle 1/2^d turns. Keep those parameters literal. -/
structure Row (j : Nat) where
  gates : List (Nat × Nat)
  bounds : ∀ p ∈ gates, p.1 < j ∧ 1 ≤ p.2 ∧ p.2 ≤ j+1

inductive Body : Nat → Type where
  | empty : Body 0
  | stage {j : Nat} (controls : Row j) (rest : Body j) : Body (j+1)

/-- One input and output of type Bits n. The final permutation is data. -/
structure QRIF (n : Nat) where
  body : Body n
  mirror : Bool

structure Plan where
  gradient : Bool
  mirror : Bool
  deriving DecidableEq

def row (j : Nat) (enabled : Bool) : Row j where
  gates := if enabled then (List.range j).map (fun k => (k, j+1-k)) else []
  bounds := by
    intro p hp
    split at hp
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      have := List.mem_range.mp hk
      dsimp
      omega
    · contradiction

def decode (d : Plan) : Recipe QRIF where
  base := ⟨.empty, d.mirror⟩
  step j c := ⟨.stage (row j d.gradient) c.body, c.mirror⟩

/-- Coefficients are addressed by bit functions restricted to the low n axes.
Extra bits are ignored, as in PathSum. -/
def value : Nat → Bits → Nat
  | 0, _ => 0
  | n+1, x => value n x + (x n).toNat * 2^n

def tail (y : Bits) : Bits := fun i => y (i+1)

/-- Each factor is represented by a count of inverse square roots of two
and an integer numerator in units of 1/2^n turns. No scalar products expand. -/
structure Weight where
  count : Nat
  ticks : Nat
  deriving DecidableEq, Repr

def rotation (j : Nat) (x : Bits) (p : Nat × Nat) : Nat :=
  RInfScalar.Phase.numeratorAtLevel ⟨(x p.1).toNat, p.2⟩ j

/-- One H contributes its sign and normalization. The chosen output controls
the diagonal row. The untouched lower wires feed the child. -/
def run {n : Nat} (b : Body n) (x choices : Bits) : Weight :=
  match b with
  | .empty => ⟨0, 0⟩
  | .stage (j := j) r rest =>
    let w := run rest x (tail choices)
    let sign := (x j).toNat * 2^j
    let diagonal := (r.gates.map (rotation j x)).sum
    ⟨w.count + 1, (choices 0).toNat * (sign + diagonal) + 2 * w.ticks⟩

def axes (n : Nat) (mirror : Bool) : List Nat :=
  if mirror then Qft.finalAxes n else List.range n

/-- Hs visit descending physical wires. Apply the final data permutation. -/
def readout (n : Nat) (mirror : Bool) (choices : Bits) : Bits := fun i =>
  choices (n - 1 - LayoutDag.lookup (axes n mirror) i)

def history (n : Nat) (mirror : Bool) (y : Bits) : Bits :=
  if mirror then y else fun i => y (n - 1 - i)

theorem unique_history (n : Nat) (mirror : Bool) (y z : Bits) :
    (∀ i < n, readout n mirror z i = y i) ↔
      (∀ i < n, z i = history n mirror y i) := by
  have rev (i : Nat) (h : i < n) : n - 1 - (n - 1 - i) = i := by omega
  cases mirror
  · constructor <;> intro h i hi <;>
      have a := h (n-1-i) (by omega) <;>
      simp [readout, axes, LayoutDag.lookup, history, hi, rev i hi,
        show n-1-i < n by omega] at a ⊢ <;> exact a
  · have same (i : Nat) (hi : i < n) : readout n true z i = z i := by
      simp only [readout, axes, ↓reduceIte, QftGraph.reversal_index n i hi, rev i hi]
    simp only [history, ↓reduceIte]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]

/-- The source's final static loop transposes opposite axes once per pair.
Track the original wire at position i after k iterations. -/
def swaps (n : Nat) : Nat → Nat → Nat
  | 0, i => i
  | k+1, i =>
    if k+k+2 ≤ n then
      swaps n k (if i = k then n-1-k else if i = n-1-k then k else i)
    else swaps n k i

theorem swaps_invariant (n k i : Nat) (hi : i < n) :
    swaps n k i = if i < k ∨ n-1-i < k then n-1-i else i := by
  induction k generalizing i with
  | zero => simp [swaps]
  | succ k ih =>
    rw [swaps]
    split
    · rw [ih _ (by split <;> first | omega | split <;> omega)]
      repeat' first | omega | split
    · rw [ih i hi]
      split <;> split <;> omega

theorem swaps_axes (n i : Nat) (hi : i < n) :
    swaps n n i = LayoutDag.lookup (axes n true) i := by
  rw [swaps_invariant n n i hi, ite_eq_left (Or.inl hi)]
  exact (QftGraph.reversal_index n i hi).symm

/-- The low n inputs and n H outcomes determine the path weight.
No choice of padding or of unused external bit positions matters. -/
theorem run_congr {n : Nat} (b : Body n) (x x' z z' : Bits)
    (hx : ∀ i < n, x i = x' i) (hz : ∀ i < n, z i = z' i) :
    run b x z = run b x' z' := by
  induction b generalizing z z' with
  | empty => rfl
  | @stage j r rest ih =>
    have diag : r.gates.map (rotation j x) = r.gates.map (rotation j x') := by
      apply List.map_congr_left
      intro p hp
      unfold rotation
      rw [hx p.1 (by have := (r.bounds p hp).1; omega)]
    have child := ih (tail z) (tail z') (fun i h => hx i (by omega))
      (fun i h => hz (i+1) (by omega))
    simp only [Triangular.run, child, diag, hx j (by omega), hz 0 (by omega)]

def denote (n : Nat) (c : QRIF n) (x y : Bits) : Weight :=
  let w := run c.body x (history n c.mirror y)
  ⟨w.count, w.ticks % 2^n⟩

inductive Gate where
  | h (target : Nat)
  | cp (control target numerator exponent : Nat)
  deriving DecidableEq, Repr

def flatten {n : Nat} : Body n → List Gate
  | .empty => []
  | .stage (j := j) r rest =>
    .h j :: (r.gates.map (fun p => Gate.cp j p.1 1 p.2) ++ flatten rest)

structure Artifact where
  width : Nat
  gates : List Gate
  outputs : List Nat
  deriving DecidableEq, Repr

def project (n : Nat) (c : QRIF n) : Artifact :=
  ⟨n, flatten c.body, axes n c.mirror⟩

end QDTS.Triangular
