import Qleisli.HierarchicalFourier
import QleisliKernel.Hierarchical.FourierRoute

/-! Exact amplitude semantics of the routed Fourier gate word.
The register coordinates refer to the original logical order until reversal.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace Qleisli.HierarchicalFourierWord
open QleisliKernel.Hierarchical
open QleisliKernel.Hierarchical.FourierWord
open HierarchicalFourier (hadamard reversedFourier reversedFourier_step
  fourier reverseBits reverse_fourier)
open HierarchicalOperators (phase)
open HierarchicalGradient (number phase_add phase_axis)
open scoped BigOperators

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
    · simpa only [act,work,dite_eq_left] using (hOn_phase ⟨axis,work⟩ a b j k different.1 different.2 wave).symm
    · simp [act,work]
  · rename_i a b j k axis
    have different : axis ≠ a ∧ axis ≠ b := by simpa [independent] using separate
    by_cases work : axis < width
    · simpa only [act,work,dite_eq_left] using hOn_phase ⟨axis,work⟩ a b j k different.1 different.2 wave
    · simp [act,work]
  · funext bits
    simp only [act,mul_left_comm]

/-- An accepted word has the positive staircase's action on every complex
input amplitude function. The final reversal belongs to the route proof. -/
theorem check_amplitudes (width : Nat) (events : Array Event) (remaining used : Nat)
    (checked : check width events remaining = .ok used) (wave : Wave width) :
    events.toList.foldl act wave = (staircase width).foldl act wave :=
  (check_action act act_substitute act_commute width events remaining used checked wave).2.2

private theorem bitAt_snoc {n : Nat} (bits : Fin n → Bool) (high : Bool) (i : Nat)
    (within : i < n) : bitAt (Fin.snoc bits high) i = bitAt bits i := by
  have full : i < n+1 := by omega
  have cast : (⟨i,full⟩ : Fin (n+1)) = (⟨i,within⟩ : Fin n).castSucc := rfl
  simp only [bitAt,full,within,dite_eq_left,cast,Fin.snoc_castSucc]

private def phasePrefix (high count : Nat) : List Event :=
  (List.range count).map fun low => .controlledPhase low high 1 (high - low + 1)

private theorem staircase_succ (n : Nat) : staircase (n+1) =
    .hadamard n :: phasePrefix n n ++ staircase n := by
  simp [staircase,phasePrefix,List.range_succ,List.reverse_append]

private def prefixNumber (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => prefixNumber bits m + if bits m then 2^m else 0

private theorem prefixNumber_snoc (n m : Nat) (bound : m ≤ n)
    (bits : Fin n → Bool) (high : Bool) :
    prefixNumber (bitAt (Fin.snoc bits high)) m = prefixNumber (bitAt bits) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixNumber,prefixNumber,ih (by omega),bitAt_snoc bits high m (by omega)]

private theorem prefixNumber_eq (n : Nat) (bits : Fin n → Bool) :
    prefixNumber (bitAt bits) n = number n bits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let low := Fin.init bits
    let high := bits (Fin.last n)
    have reconstruct : Fin.snoc low high = bits := Fin.snoc_init_self _
    have restrict : prefixNumber (bitAt bits) n = prefixNumber (bitAt low) n := by
      rw [← reconstruct]
      exact prefixNumber_snoc n n (Nat.le_refl n) low high
    rw [prefixNumber,restrict,ih,number]
    have bound : n < n+1 := Nat.lt_succ_self n
    simp only [bitAt,bound,dite_eq_left]
    rfl

private theorem phasePrefix_apply (n m : Nat) (hm : m ≤ n)
    (wave : Wave (n+1)) (bits : Fin (n+1) → Bool) :
    (phasePrefix n m).foldl act wave bits =
      (if bitAt bits n then phase (prefixNumber (bitAt bits) m) (n+1) else 1) * wave bits := by
  induction m with
  | zero => simp [phasePrefix,prefixNumber,HierarchicalFourier.phase_zero]
  | succ m ih =>
    have hm' : m ≤ n := by omega
    have ex : n - m + 1 = n+1-m := by omega
    have axis : phase 1 (n-m+1) = phase (2^m) (n+1) := by
      rw [ex,phase_axis (n+1) m (by omega)]
    simp only [phasePrefix,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    change phaseOn m n 1 (n-m+1) bits * ((phasePrefix n m).foldl act wave bits) = _
    rw [ih hm',prefixNumber]
    by_cases hn : bitAt bits n = true <;> by_cases hl : bitAt bits m = true
    · simp only [phaseOn,hn,hl,Bool.and_self,ite_true,axis,phase_add]
      ring
    · simp [phaseOn,hn,hl]
    · simp [phaseOn,hn,hl]
    · simp [phaseOn,hn,hl]

private def lastSlice {n : Nat} (wave : Wave (n+1)) (high : Bool) : Wave n :=
  fun low => wave (Fin.snoc low high)

private def Within (n : Nat) : Event → Prop
  | .hadamard axis => axis < n
  | .controlledPhase a b _ _ => a < n ∧ b < n

private theorem staircase_within (n : Nat) (e : Event) (occurs : e ∈ staircase n) : Within n e := by
  simp only [staircase,List.mem_flatMap,List.mem_reverse,List.mem_range,List.mem_cons,List.mem_map] at occurs
  obtain ⟨high,high_lt,rfl | ⟨low,low_lt,rfl⟩⟩ := occurs
  · exact high_lt
  · exact ⟨Nat.lt_trans low_lt high_lt,high_lt⟩

private theorem act_slice (n : Nat) (wave : Wave (n+1)) (high : Bool) (e : Event)
    (within : Within n e) : lastSlice (act wave e) high = act (lastSlice wave high) e := by
  funext bits
  cases e with
  | hadamard axis =>
    change axis < n at within
    have full : axis < n+1 := by omega
    have cast : (⟨axis,full⟩ : Fin (n+1)) = (⟨axis,within⟩ : Fin n).castSucc := rfl
    simp only [act,within,full,dite_eq_left,lastSlice,hOn,cast,Fin.snoc_castSucc,Fin.snoc_update]
  | controlledPhase a b j k =>
    rcases within with ⟨ha,hb⟩
    simp only [act,lastSlice,phaseOn,bitAt_snoc bits high a ha,bitAt_snoc bits high b hb]

private theorem fold_slice (n : Nat) (events : List Event) (wave : Wave (n+1)) (high : Bool)
    (within : ∀ e ∈ events, Within n e) :
    lastSlice (events.foldl act wave) high = events.foldl act (lastSlice wave high) := by
  induction events generalizing wave with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons]
    rw [ih (act wave e) (fun a inRest => within a (List.mem_cons_of_mem e inRest)),
      act_slice n wave high e (within e List.mem_cons_self)]

private theorem act_last (n : Nat) (wave : Wave (n+1)) (high : Bool) (bits : Fin n → Bool) :
    act wave (.hadamard n) (Fin.snoc bits high) =
      hadamard high false * wave (Fin.snoc bits false) +
        hadamard high true * wave (Fin.snoc bits true) := by
  have hn : n < n+1 := by omega
  have axis : (⟨n,hn⟩ : Fin (n+1)) = Fin.last n := rfl
  simp only [act,hn,dite_eq_left,hOn,axis,Fin.snoc_last,Fin.update_snoc_last]

private theorem stage_slice (n : Nat) (wave : Wave (n+1)) (high : Bool)
    (bits : Fin n → Bool) :
    lastSlice ((phasePrefix n n).foldl act (act wave (.hadamard n))) high bits =
      (if high then phase (number n bits) (n+1) else 1) *
        (hadamard high false * wave (Fin.snoc bits false) +
          hadamard high true * wave (Fin.snoc bits true)) := by
  have h : n < n+1 := Nat.lt_succ_self n
  have hi : (⟨n,h⟩ : Fin (n+1)) = Fin.last n := rfl
  simp only [lastSlice,phasePrefix_apply n n (Nat.le_refl n),
    prefixNumber_snoc n n (Nat.le_refl n),prefixNumber_eq,act_last]
  simp only [bitAt,h,dite_eq_left,hi,Fin.snoc_last]

private theorem sum_last_low (n : Nat) (f : (Fin (n+1) → Bool) → ℂ) :
    (∑ bits, f bits) = ∑ high : Bool, ∑ low : Fin n → Bool, f (Fin.snoc low high) := by
  have same : (∑ pair : Bool × (Fin n → Bool), f (Fin.snoc pair.2 pair.1)) = ∑ bits, f bits := by
    apply Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => Bool))
    intro pair
    rfl
  rw [← same,Fintype.sum_prod_type]

/-- The canonical staircase gives the independently specified coefficient for
all widths. The final reversal remains an explicit action on the output. -/
theorem staircase_amplitudes (n : Nat) (wave : Wave n) (output : Fin n → Bool) :
    (staircase n).foldl act wave output = ∑ input, reversedFourier n output input * wave input := by
  induction n with
  | zero =>
    simp [staircase,reversedFourier,number,HierarchicalFourier.phase_zero]
    exact congrArg wave (Subsingleton.elim _ _)
  | succ n ih =>
    let high := output (Fin.last n)
    let low := Fin.init output
    have outEq : Fin.snoc low high = output := Fin.snoc_init_self _
    rw [← outEq,staircase_succ]
    simp only [List.cons_append,List.foldl_cons,List.foldl_append]
    change lastSlice ((staircase n).foldl act ((phasePrefix n n).foldl act
      (act wave (.hadamard n)))) high low = _
    rw [fold_slice n (staircase n) _ high (staircase_within n),ih]
    simp only [stage_slice]
    rw [sum_last_low,Fintype.sum_bool,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro input _
    rw [← reversedFourier_step n _ (Fin.snoc input true),
      ← reversedFourier_step n _ (Fin.snoc input false)]
    simp only [Fin.snoc_last,Fin.snoc_castSucc]
    ring

/-- An accepted routed word followed by its final reversal has the positive
Fourier action on every input wave. Arbitrary reference amplitudes can be
fixed independently, since the theorem holds for every input wave. -/
theorem check_fourier (n : Nat) (events : Array Event) (remaining used : Nat)
    (checked : check n events remaining = .ok used) (wave : Wave n) (output : Fin n → Bool) :
    events.toList.foldl act wave (reverseBits output) = ∑ input, fourier n output input * wave input := by
  rw [check_amplitudes n events remaining used checked wave,staircase_amplitudes]
  simp only [reverse_fourier]

/-- The original-body inspection produces a trace from the initial coordinates
through final reversal. Its selected word has the independent Fourier action.
The leaf equations and preservation of the circuit meaning are separate premises
for interpreting this trace as the original physical operator. -/
theorem inspect_fourier_word (artifact : Artifact.Artifact)
    (root n available : Nat) (pending : FourierRoute.Pending)
    (accepted : FourierRoute.inspect artifact root n available = .ok pending) :
    pending.visits ≤ available ∧
    FourierRoute.Traverses artifact none root
      (List.range n) (List.range n).reverse pending.gates.toList ∧
    ∀ (wave : Wave n) (output : Fin n → Bool),
      (pending.gates.map FourierRoute.Gate.event).toList.foldl act wave
        (reverseBits output) = ∑ input, fourier n output input * wave input := by
  obtain ⟨within,traverses,routed,compared,_,checked⟩ :=
    FourierRoute.inspect_traverses artifact root n available pending accepted
  exact ⟨within,traverses,check_fourier n _ (available-routed) compared checked⟩

end Qleisli.HierarchicalFourierWord
