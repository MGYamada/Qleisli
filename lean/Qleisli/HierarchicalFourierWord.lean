import Qleisli.HierarchicalFourier
import QleisliKernel.Hierarchical.FourierWord

/-! Exact amplitude semantics of the routed Fourier gate word.
The register coordinates refer to the original logical order until reversal.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace Qleisli.HierarchicalFourierWord
open QleisliKernel.Hierarchical.FourierWord
open HierarchicalFourier (hadamard)
open HierarchicalOperators (phase)

abbrev Wave (width : Nat) := (Fin width → Bool) → ℂ

private def bitAt {width : Nat} (bits : Fin width → Bool) (axis : Nat) : Bool :=
  if h : axis < width then bits ⟨axis,h⟩ else false

private noncomputable def hOn {width : Nat} (axis : Fin width) (wave : Wave width) :
    Wave width := fun bits =>
  hadamard (bits axis) false * wave (Function.update bits axis false) +
  hadamard (bits axis) true * wave (Function.update bits axis true)

private noncomputable def phaseOn {width : Nat} (a b j k : Nat)
    (bits : Fin width → Bool) : ℂ :=
  if bitAt bits a && bitAt bits b then phase j k else 1

noncomputable def act {width : Nat} (wave : Wave width) : Event → Wave width
  | .hadamard axis => if h : axis < width then hOn ⟨axis,h⟩ wave else wave
  | .controlledPhase a b j k => fun bits => phaseOn a b j k bits * wave bits

private theorem phase_eq (j k u v : Nat) (turn : j * 2^v = u * 2^k) :
    phase j k = phase u v := by
  have cross : (j : ℂ) * (2 : ℂ)^v = (u : ℂ) * (2 : ℂ)^k := by exact_mod_cast turn
  have ratios : (j : ℂ) / (2 : ℂ)^k = (u : ℂ) / (2 : ℂ)^v :=
    (div_eq_div_iff (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))).mpr cross
  simp only [phase,mul_div_assoc,ratios]

private theorem act_substitute {width : Nat} (a b : Event)
    (equivalent : SameAction a b) (wave : Wave width) :
    act wave a = act wave b := by
  cases a <;> cases b
  · cases equivalent
    rfl
  · cases equivalent
  · cases equivalent
  · rename_i a b j k c d u v
    rcases equivalent with ⟨coords,turn⟩
    rcases coords with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp only [act,phaseOn,phase_eq _ _ _ _ turn]
    · simp only [act,phaseOn,phase_eq _ _ _ _ turn,Bool.and_comm]

private theorem hOn_comm {width : Nat} (a b : Fin width) (separate : a ≠ b)
    (wave : Wave width) : hOn b (hOn a wave) = hOn a (hOn b wave) := by
  funext bits
  simp only [hOn,Function.update_of_ne separate,Function.update_of_ne (Ne.symm separate)]
  have commute (x y : Bool) :
      Function.update (Function.update bits a x) b y = Function.update (Function.update bits b y) a x :=
    Function.update_comm separate x y bits
  simp only [commute]
  ring

private theorem bitAt_update {width : Nat} (bits : Fin width → Bool)
    (a : Fin width) (v : Bool) (b : Nat) (other : b ≠ a.val) :
    bitAt (Function.update bits a v) b = bitAt bits b := by
  unfold bitAt
  split
  next h =>
    apply Function.update_of_ne
    intro same
    exact other (congrArg Fin.val same)
  next _ => rfl

private theorem hOn_phase {width : Nat} (axis : Fin width) (a b j k : Nat)
    (ha : axis.val ≠ a) (hb : axis.val ≠ b) (wave : Wave width) :
    hOn axis (fun bits => phaseOn a b j k bits * wave bits) =
      fun bits => phaseOn a b j k bits * hOn axis wave bits := by
  funext bits
  have static (v : Bool) : phaseOn a b j k (Function.update bits axis v) = phaseOn a b j k bits := by
    simp only [phaseOn,bitAt_update bits axis v a ha.symm,bitAt_update bits axis v b hb.symm]
  simp only [hOn,static]
  ring

private theorem act_commute {width : Nat} (a b : Event) (separate : independent a b = true)
    (wave : Wave width) : act (act wave a) b = act (act wave b) a := by
  cases a <;> cases b
  · rename_i a b
    have different : a ≠ b := by simpa [independent] using separate
    by_cases ha : a < width <;> by_cases hb : b < width <;> simp [act,ha,hb]
    exact hOn_comm _ _ (fun h => different (congrArg Fin.val h)) wave
  · rename_i axis a b j k
    have different : axis ≠ a ∧ axis ≠ b := by simpa [independent] using separate
    by_cases work : axis < width
    · simpa only [act,work,dif_pos] using (hOn_phase ⟨axis,work⟩ a b j k different.1 different.2 wave).symm
    · simp [act,work]
  · rename_i a b j k axis
    have different : axis ≠ a ∧ axis ≠ b := by simpa [independent] using separate
    by_cases work : axis < width
    · simpa only [act,work,dif_pos] using hOn_phase ⟨axis,work⟩ a b j k different.1 different.2 wave
    · simp [act,work]
  · funext bits
    simp only [act,mul_left_comm]

/-- An accepted word has the positive staircase's action on every complex
input amplitude function. The final reversal belongs to the route proof. -/
theorem check_amplitudes (width : Nat) (events : Array Event) (remaining used : Nat)
    (checked : check width events remaining = .ok used) (wave : Wave width) :
    events.toList.foldl act wave = (staircase width).foldl act wave :=
  (check_action act act_substitute act_commute width events remaining used checked wave).2.2

end Qleisli.HierarchicalFourierWord
