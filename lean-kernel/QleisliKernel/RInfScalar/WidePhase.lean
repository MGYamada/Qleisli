import QleisliKernel.RInfScalar

/-! Bounded wide signed phase normalization, reflection and multiplication over the production
scalar types (#823), ported from `research/rinf-scalar-proof/WidePhase.lean` at commit a69d1ea34.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.RInfScalar.Wide

/-- A coarser phase can be compared by shifting only its numerator, without rescaling
    both operands. The comparison uses the same exact order as the Lean kernel. -/
theorem order_compare_shifted (left right : Phase) (aligned : left.exponent ≤ right.exponent) :
    phaseOrder left right =
      compare (left.numerator <<< (right.exponent - left.exponent)) right.numerator := by
  rw [phase_order_exact, Nat.shiftLeft_eq]
  have scale : left.numerator * 2 ^ right.exponent =
      (left.numerator * 2 ^ (right.exponent - left.exponent)) * 2 ^ left.exponent := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel aligned]
  rw [scale]
  simp [Nat.compare_eq_ite_lt, Nat.mul_lt_mul_right (Nat.two_pow_pos left.exponent)]

/-- If the left operand has the finer denominator, swapping operands and
    reversing the shifted comparison gives its original exact order. -/
theorem order_compare_shifted_reversed (left right : Phase) (aligned : right.exponent ≤ left.exponent) :
    phaseOrder left right =
      (compare (right.numerator <<< (left.exponent - right.exponent)) left.numerator).swap := by
  rw [← order_compare_shifted right left aligned, phaseOrder_swap]

/-- A shift taken after equal leading positions fits within the bit length of
    the unshifted operand. This also bounds the narrow path's word shift. -/
theorem comparison_shift_fits (left right : Phase) (leftNonzero : left.numerator ≠ 0)
    (aligned : left.exponent ≤ right.exponent)
    (leading : (left.numerator.log2 : Int) + 1 - left.exponent =
      (right.numerator.log2 : Int) + 1 - right.exponent) :
    right.exponent - left.exponent < right.numerator.log2 + 1 ∧
      left.numerator <<< (right.exponent - left.exponent) < 2 ^ (right.numerator.log2 + 1) := by
  have widths : left.numerator.log2 + 1 + (right.exponent - left.exponent) =
      right.numerator.log2 + 1 := by omega
  constructor
  · omega
  · rw [Nat.shiftLeft_eq, ← widths, Nat.pow_add]
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2
      ((Nat.log2_lt leftNonzero).1 (Nat.lt_succ_self _))

private theorem power_dvd_iff (n : Int) (nonzero : n ≠ 0) (width : Nat) :
    (2 : Int) ^ width ∣ n ↔ width ≤ n.trailingZeros := by
  constructor
  · rintro ⟨quotient, eq⟩
    have quotientNonzero : quotient ≠ 0 := by
      intro zero
      apply nonzero
      simp [eq, zero]
    have shifted : n = quotient <<< width := by rw [Int.shiftLeft_eq, Int.mul_comm, ← eq]
    rw [shifted, Int.trailingZeros_shiftLeft quotientNonzero]
    omega
  · intro within
    have power : (2 : Int) ^ width ∣ (2 : Int) ^ n.trailingZeros := by
      refine ⟨(2 : Int) ^ (n.trailingZeros - width), ?_⟩
      rw [← Int.pow_add, Nat.add_sub_of_le within]
    exact Int.dvd_trans power (Int.two_pow_trailingZeros_dvd nonzero)

private theorem trailingZeros_le_log2 (n : Int) (nonzero : n ≠ 0) : n.trailingZeros ≤ n.natAbs.log2 := by
  have magnitude : n.natAbs ≠ 0 := by omega
  apply (Nat.le_log2 magnitude).mpr
  have dvd := (Int.natAbs_dvd_natAbs).mpr (Int.two_pow_trailingZeros_dvd nonzero)
  rw [Int.natAbs_pow] at dvd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero magnitude) dvd

private def midpoint (lo hi : Nat) : Nat := hi - (hi - lo) / 2

private def bisect (keep : Nat → Bool) (fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun lo _ => lo)
    (fun _ next lo hi =>
      if lo < hi then
        let mid := midpoint lo hi
        if keep mid then next mid hi else next lo (mid - 1)
      else lo) fuel

private theorem bisect_eq (keep : Nat → Bool) (target fuel lo hi : Nat)
    (enough : hi - lo < 2 ^ fuel)
    (lower : lo ≤ target) (upper : target ≤ hi) (spec : ∀ i ≤ hi, keep i = true ↔ i ≤ target) :
    bisect keep fuel lo hi = target := by
  induction fuel generalizing lo hi with
  | zero =>
    change lo = target
    simp only [Nat.pow_zero] at enough
    omega
  | succ fuel ih =>
    change (if lo < hi then
      if keep (midpoint lo hi) then bisect keep fuel (midpoint lo hi) hi
      else bisect keep fuel lo (midpoint lo hi - 1)
      else lo) = target
    rw [Nat.pow_succ] at enough
    split
    · rename_i growing
      split
      · rename_i kept
        have midFits : midpoint lo hi ≤ hi := Nat.sub_le _ _
        exact ih _ _ (by unfold midpoint; omega) ((spec _ midFits).mp kept) upper spec
      · rename_i skipped
        have midFits : midpoint lo hi ≤ hi := Nat.sub_le _ _
        have before : ¬ midpoint lo hi ≤ target := fun right => skipped ((spec _ midFits).mpr right)
        exact ih _ _ (by unfold midpoint; omega) lower (by omega) fun i bound => spec i (by omega)
    · omega

private def cancelledBits (n : Int) (exponent : Nat) : Nat :=
  if n % 2 = 1 then 0 else
    let upper := min exponent n.natAbs.log2
    bisect (fun width => decide (n >>> width <<< width = n)) (upper.log2 + 1) 0 upper

private theorem cancelledBits_eq (n : Int) (exponent : Nat) (nonzero : n ≠ 0) :
    cancelledBits n exponent = min exponent n.trailingZeros := by
  unfold cancelledBits
  split
  · rename_i odd
    simp [Int.trailingZeros_eq_zero_of_mod_eq odd]
  · have bound := trailingZeros_le_log2 n nonzero
    apply bisect_eq _ _ _ _ _ (by simpa only [Nat.sub_zero] using Nat.lt_log2_self) (Nat.zero_le _) (by omega)
    intro width fits
    have exponentBound : width ≤ exponent := Nat.le_trans fits (Nat.min_le_left _ _)
    have correct : (n >>> width <<< width = n) ↔ (2 : Int) ^ width ∣ n := by
      constructor
      · intro restored
        exact ⟨n >>> width, by simpa only [Int.shiftLeft_eq, Int.mul_comm] using restored.symm⟩
      · exact Int.shiftRight_shiftLeft_cancel
    rw [decide_eq_true_eq, correct, power_dvd_iff n nonzero]
    omega

private def normalize (n : Int) (exponent : Nat) : Coefficient :=
  if n = 0 then ⟨0, 0⟩ else
    let shift := cancelledBits n exponent
    ⟨n >>> shift, exponent - shift⟩

/-- Cancellation is exact and terminates at an odd numerator or an integral turn. -/
private theorem normalize_correct (n : Int) (exponent : Nat) :
    let reduced := normalize n exponent
    ∃ shift : Nat, reduced.exponent + shift = exponent ∧
      reduced.numerator * (2 : Int) ^ shift = n ∧ reduced.Canonical := by
  by_cases zero : n = 0
  · subst n
    exact ⟨exponent, by simp [normalize], by simp [normalize], Or.inl rfl⟩
  · let shift := min exponent n.trailingZeros
    have selected : normalize n exponent = ⟨n >>> shift, exponent - shift⟩ := by
      simp only [normalize, zero, ite_false, cancelledBits_eq _ _ zero, shift]
    have divisible : (2 : Int) ^ shift ∣ n := (power_dvd_iff n zero _).2 (Nat.min_le_right _ _)
    have exactValue := Int.shiftRight_shiftLeft_cancel divisible
    rw [Int.shiftLeft_eq] at exactValue
    have unscaled := Nat.sub_add_cancel (Nat.min_le_left exponent n.trailingZeros)
    refine ⟨shift, by rw [selected]; exact unscaled, by rw [selected]; exact exactValue, ?_⟩
    rw [selected]
    by_cases integral : exponent ≤ n.trailingZeros
    · exact Or.inl (by simp [shift, Nat.min_eq_left integral])
    · right
      change (n >>> shift) % 2 ≠ 0
      have eq : shift = n.trailingZeros := Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge integral))
      rw [eq, Int.shiftRight_trailingZeros_mod_two zero]
      decide

private def zeroPhase : Phase := ⟨0, 0⟩

private def splitHalfTurn (n : Int) (exponent : Nat) : Phase × Bool :=
  if exponent = 0 then (zeroPhase, false)
  else
    let bit := exponent - 1
    let remainder := (n % (2 : Int) ^ bit).toNat
    (if remainder = 0 then zeroPhase else ⟨remainder, exponent⟩, decide ((n >>> bit) % 2 = 1))

private def fastSplitHalfTurn (n : Int) (exponent : Nat) : Phase × Bool :=
  if 0 < n ∧ n.natAbs.log2 < exponent - 1 then (⟨n.toNat, exponent⟩, false)
  else splitHalfTurn n exponent

private theorem fastSplitHalfTurn_eq (n : Int) (exponent : Nat) :
    fastSplitHalfTurn n exponent = splitHalfTurn n exponent := by
  unfold fastSplitHalfTurn
  split
  · rename_i within
    have ep : exponent ≠ 0 := by omega
    have magnitude : n.natAbs ≠ 0 := by omega
    have upper := (Nat.log2_lt magnitude).mp within.2
    have castAbs : (n.natAbs : Int) = n := Int.natAbs_of_nonneg (Int.le_of_lt within.1)
    have bound : n < (2 : Int) ^ (exponent - 1) := by
      exact castAbs ▸ (Int.natCast_pow 2 (exponent - 1)) ▸ (Int.ofNat_lt.mpr upper)
    have nonzero : n.toNat ≠ 0 := by omega
    have quotient : n / ((2 ^ (exponent - 1) : Nat) : Int) = 0 :=
      Int.ediv_eq_zero_of_lt (Int.le_of_lt within.1) bound
    simp only [splitHalfTurn, ep, ite_false, Int.emod_eq_of_lt (Int.le_of_lt within.1) bound,
      Int.shiftRight_eq_div_pow, quotient, nonzero]
    rfl
  · rfl

/-- Restore the whole-turn numerator from the half-turn key and its sign at the reduced exponent. -/
def turnNumerator (result : Phase × Bool) (exponent : Nat) : Int :=
  (result.1.numerator : Int) + (if result.2 then (2 : Int) ^ (exponent - 1) else 0)

/-- Express a phase key and its half-turn sign over the given dyadic denominator. -/
def turnNumeratorAt (result : Phase × Bool) (exponent : Nat) : Int :=
  (result.1.numerator : Int) * (2 : Int) ^ (exponent - result.1.exponent) +
    (if result.2 then (2 : Int) ^ (exponent - 1) else 0)

private theorem wholeTurn_eq (n half : Int) (positive : 0 < half) :
    n % (half * 2) = n % half + half * ((n / half) % 2) := by
  have q := congrArg (fun x : Int => half * x) (Int.emod_add_mul_ediv (n / half) 2)
  change half * ((n / half) % 2 + 2 * ((n / half) / 2)) = half * (n / half) at q
  rw [Int.mul_add, ← Int.mul_assoc] at q
  have h₁ := Int.emod_add_mul_ediv n half
  have h₂ := Int.emod_add_mul_ediv n (half * 2)
  rw [← Int.ediv_ediv_of_nonneg (Int.le_of_lt positive)] at h₂
  omega

private theorem splitHalfTurn_value (n : Int) (exponent : Nat) :
    turnNumerator (splitHalfTurn n exponent) exponent = n % (2 : Int) ^ exponent := by
  by_cases integral : exponent = 0
  · simp [integral, splitHalfTurn, turnNumerator, zeroPhase]
  · let half := (2 : Int) ^ (exponent - 1)
    have positive : 0 < half := Int.pow_pos (by decide)
    have full : (2 : Int) ^ exponent = half * 2 := by
      conv => lhs; rw [show exponent = exponent - 1 + 1 by omega, Int.pow_succ]
    have numerator : (splitHalfTurn n exponent).1.numerator = (n % half).toNat := by
      unfold splitHalfTurn
      simp only [integral, ite_false, half]
      split
      · rename_i zero
        exact zero.symm
      · rfl
    have sign : (splitHalfTurn n exponent).2 = decide ((n / half) % 2 = 1) := by
      simp only [splitHalfTurn, integral, ite_false, Int.shiftRight_eq_div_pow]
      rfl
    rw [turnNumerator, full, wholeTurn_eq n half positive, numerator, sign,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt positive))]
    rcases (n / half).emod_two_eq with parity | parity <;> simp [parity, half]

private theorem splitHalfTurn_valid (n : Int) (exponent : Nat) (canonical : (⟨n, exponent⟩ : Coefficient).Canonical) :
    (splitHalfTurn n exponent).1.valid = true := by
  unfold splitHalfTurn
  split
  · rfl
  · rename_i notIntegral
    dsimp only
    split
    · rfl
    · rename_i nonzero
      let half := (2 : Int) ^ (exponent - 1)
      have aboveHalf : 1 < exponent := by
        by_cases one : exponent = 1
        · exact False.elim (nonzero (by simp [one]))
        · omega
      have even : (2 : Int) ∣ half := ⟨(2 : Int) ^ (exponent - 2), by
        rw [show half = (2 : Int) ^ (exponent - 1) from rfl,
          show exponent - 1 = exponent - 2 + 1 by omega, Int.pow_succ']⟩
      have positive : 0 < half := Int.pow_pos (by decide)
      have odd : n % 2 = 1 := by
        rcases canonical with integer | odd
        · exact False.elim (notIntegral integer)
        · change n % 2 ≠ 0 at odd
          omega
      have parity : (n % half) % 2 = 1 := by rw [Int.emod_emod_of_dvd _ even, odd]
      have nonnegative : 0 ≤ n % half := Int.emod_nonneg _ (Int.ne_of_gt positive)
      have upper := Int.emod_lt_of_pos n positive
      have castHalf : ((2 : Nat) ^ (exponent - 1) : Int) = half := rfl
      apply (Phase.valid_iff _).mpr
      simp only [nonzero, ite_false]
      change (n % half).toNat % 2 = 1 ∧ (n % half).toNat < 2 ^ (exponent - 1)
      omega

-- Four bits per digit cover any signed decimal input within the byte limit.
private def maxNumeratorBits := 4 * (256 * 1024)

/-- Reduce a signed dyadic coordinate, bounding inputs and the reduced exponent before forming its half turn. -/
def reduceSigned (numerator : Int) (exponent : Nat) : Except Error (Phase × Bool) :=
  if maxNumeratorBits ≤ numerator.natAbs.log2 then .error .capacity
  else
    let reduced := normalize numerator exponent
    if reduced.exponent > maxExponent then .error .capacity
    else .ok (fastSplitHalfTurn reduced.numerator reduced.exponent)

/-- A successful construction returns a canonical key and the exact residue of the original dyadic. -/
theorem reduceSigned_sound (n : Int) (e : Nat) (result : Phase × Bool)
    (accepted : reduceSigned n e = .ok result) : result.1.valid = true ∧
      ∃ reduced : Coefficient, reduced.exponent ≤ maxExponent ∧
        (∃ shift : Nat, reduced.exponent + shift = e ∧ reduced.numerator * (2 : Int) ^ shift = n) ∧
        turnNumerator result reduced.exponent = reduced.numerator % (2 : Int) ^ reduced.exponent := by
  unfold reduceSigned at accepted
  split at accepted
  · cases accepted
  · dsimp only at accepted
    split at accepted
    · cases accepted
    · rename_i fits
      obtain ⟨shift, scale, exactValue, canonical⟩ := normalize_correct n e
      rw [fastSplitHalfTurn_eq] at accepted
      rw [← Except.ok.inj accepted]
      exact ⟨splitHalfTurn_valid _ _ canonical, normalize n e, Nat.le_of_not_gt fits,
        ⟨shift, scale, exactValue⟩, splitHalfTurn_value _ _⟩

private theorem splitHalfTurn_scaled (n : Int) (e extra : Nat) :
    turnNumeratorAt (splitHalfTurn n e) (e + extra) =
      turnNumerator (splitHalfTurn n e) e * (2 : Int) ^ extra := by
  by_cases zero : e = 0
  · simp [splitHalfTurn, zero, zeroPhase, turnNumeratorAt, turnNumerator]
  · unfold splitHalfTurn
    simp only [zero, ite_false]
    have scale : (2 : Int) ^ (e + extra - 1) = (2 : Int) ^ (e - 1) * (2 : Int) ^ extra := by
      rw [← Int.pow_add]
      congr 1
      omega
    by_cases remainder : (n % (2 : Int) ^ (e - 1)).toNat = 0 <;>
      simp [turnNumeratorAt, turnNumerator, remainder, zeroPhase, scale, Int.add_mul]
    all_goals split <;> simp

/-- The checked reduction represents the exact residue at the original exponent as well. -/
theorem reduceSigned_at_input_exponent (n : Int) (e : Nat) (result : Phase × Bool)
    (accepted : reduceSigned n e = .ok result) :
    turnNumeratorAt result e = n % (2 : Int) ^ e := by
  unfold reduceSigned at accepted
  split at accepted
  · cases accepted
  · dsimp only at accepted
    split at accepted
    · cases accepted
    · obtain ⟨shift, scale, value, _⟩ := normalize_correct n e
      let reduced := normalize n e
      rw [fastSplitHalfTurn_eq] at accepted
      rw [← Except.ok.inj accepted]
      calc
        turnNumeratorAt (splitHalfTurn reduced.numerator reduced.exponent) e =
            turnNumeratorAt (splitHalfTurn reduced.numerator reduced.exponent) (reduced.exponent + shift) :=
          congrArg _ scale.symm
        _ = (reduced.numerator % (2 : Int) ^ reduced.exponent) * (2 : Int) ^ shift := by
          rw [splitHalfTurn_scaled, splitHalfTurn_value]
        _ = (reduced.numerator * (2 : Int) ^ shift) % (2 : Int) ^ (reduced.exponent + shift) := by
          rw [Int.pow_add, Int.mul_comm reduced.numerator, Int.mul_comm ((2 : Int) ^ reduced.exponent),
            Int.mul_emod_mul_of_pos _ _ (Int.pow_pos (by decide)), Int.mul_comm]
        _ = n % (2 : Int) ^ e := by rw [scale, value]

private theorem splitHalfTurn_exponent_le (n : Int) (e : Nat) : (splitHalfTurn n e).1.exponent ≤ e := by
  unfold splitHalfTurn
  split
  · exact Nat.zero_le _
  · dsimp only
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

theorem reduceSigned_exponent_le (n : Int) (e : Nat) (result : Phase × Bool)
    (accepted : reduceSigned n e = .ok result) : result.1.exponent ≤ e := by
  unfold reduceSigned at accepted
  split at accepted
  · cases accepted
  · dsimp only at accepted
    split at accepted
    · cases accepted
    · rw [fastSplitHalfTurn_eq] at accepted
      obtain ⟨shift, scale, _, _⟩ := normalize_correct n e
      rw [← Except.ok.inj accepted]
      exact Nat.le_trans (splitHalfTurn_exponent_le _ _) (by omega)

private theorem wordRemainder (remainder exponent : Nat) (negative : Bool) (result : Phase × Bool)
    (accepted : phaseFromRemainder remainder exponent negative = .ok result) :
    remainder < 2 ^ 64 ∧ ((if remainder = 0 then zeroPhase else ⟨remainder, exponent⟩), negative) = result := by
  unfold phaseFromRemainder at accepted
  split at accepted
  · cases accepted
  · rename_i within
    exact ⟨Nat.lt_of_not_ge within, Except.ok.inj accepted⟩

private theorem splitHalfTurn_succ (n : Int) (exponent : Nat) (nonzero : exponent ≠ 0) :
    let half := (2 : Int) ^ (exponent - 1)
    let remainder := (n % half).toNat
    splitHalfTurn n exponent = ((if remainder = 0 then zeroPhase else ⟨remainder, exponent⟩),
      decide ((n / half) % 2 = 1)) := by
  simp only [splitHalfTurn, nonzero, ite_false, Int.shiftRight_eq_div_pow]
  rfl

private theorem splitHalfTurn_of_word (n : Int) (exponent : Nat) (result : Phase × Bool)
    (accepted : phaseReductionSpec n exponent = .ok result) : splitHalfTurn n exponent = result := by
  by_cases integer : exponent = 0
  · simp only [phaseReductionSpec, integer, ite_true] at accepted
    simp only [splitHalfTurn, integer, ite_true]
    exact Except.ok.inj accepted
  · simp only [phaseReductionSpec, integer, ite_false] at accepted
    split at accepted
    · cases accepted
    · let half := (2 : Int) ^ (exponent - 1)
      rw [splitHalfTurn_succ n exponent integer]
      by_cases short : exponent ≤ 128
      · simp only [short, ite_true] at accepted
        have sign : decide ((n / half) % 2 = 1) = ((n / half) % 2 != 0) := by
          rcases (n / half).emod_two_eq with parity | parity <;> simp [parity]
        rw [sign]
        exact (wordRemainder _ _ _ _ accepted).2
      · simp only [short, ite_false] at accepted
        split at accepted
        · cases accepted
        · rename_i nonnegative
          obtain ⟨bits, typed⟩ := wordRemainder _ _ _ _ accepted
          have natBound : n.toNat < 2 ^ (exponent - 1) :=
            Nat.lt_of_lt_of_le bits (Nat.pow_le_pow_right (by decide) (by omega))
          have hz : 0 ≤ n := Int.le_of_not_gt nonnegative
          have bound : n < half := by
            have lifted : (n.toNat : Int) < ((2 : Nat) ^ (exponent - 1) : Int) := Int.ofNat_lt.mpr natBound
            rw [Int.toNat_of_nonneg hz] at lifted
            exact lifted
          change ((if (n % half).toNat = 0 then zeroPhase else ⟨(n % half).toNat, exponent⟩),
            decide ((n / half) % 2 = 1)) = result
          rw [Int.emod_eq_of_lt hz bound, Int.ediv_eq_zero_of_lt hz bound]
          exact typed

/-- Every successful construction in the signed-128 word input range keeps the same coordinates. -/
theorem reduceSigned_of_word (n : Int) (exponent : Nat) (result : Phase × Bool)
    (word : -((2 : Int) ^ 127) ≤ n ∧ n < (2 : Int) ^ 127)
    (accepted : phaseReductionReference n exponent = .ok result) : reduceSigned n exponent = .ok result := by
  by_cases zero : n = 0
  · subst n
    rw [phaseReductionReference_zero] at accepted
    exact accepted
  · obtain ⟨shift, scale, value, canonical⟩ := normalize_correct n exponent
    have odd : (normalize n exponent).exponent = 0 ∨ ¬ (2 : Int) ∣ (normalize n exponent).numerator := by
      simpa [Coefficient.Canonical, Int.dvd_iff_emod_eq_zero] using canonical
    rw [phaseReductionReference_spec n exponent (normalize n exponent) word zero ⟨shift, scale, value⟩ odd] at accepted
    have fits : (normalize n exponent).exponent ≤ maxExponent := by
      by_cases wide : (normalize n exponent).exponent > maxExponent
      · have nonzero : (normalize n exponent).exponent ≠ 0 := by simp [maxExponent] at wide; omega
        simp [phaseReductionSpec, nonzero, wide] at accepted
      · exact Nat.le_of_not_gt wide
    have width : n.natAbs < 2 ^ 128 := by omega
    have nz : n.natAbs ≠ 0 := by omega
    have bounded : ¬ maxNumeratorBits ≤ n.natAbs.log2 :=
      Nat.not_le_of_gt (Nat.lt_of_lt_of_le ((Nat.log2_lt nz).mpr width) (by decide))
    simp only [reduceSigned, bounded, ite_false, Nat.not_lt_of_ge fits, fastSplitHalfTurn_eq,
      splitHalfTurn_of_word _ _ result accepted]

private def alignedSum (left right : Phase) (exponent : Nat) : Nat :=
  (left.numerator <<< (exponent - left.exponent)) + (right.numerator <<< (exponent - right.exponent))

/-- Multiply phase monomials by adding their arguments at a common exponent. -/
def phaseProduct (left right : Phase) : Except Error (Phase × Bool) :=
  let exponent := max left.exponent right.exponent
  if exponent > maxExponent then .error .capacity
  else reduceSigned (alignedSum left right exponent) exponent

/-- Every accepted phase product is a valid key for the exact sum modulo one turn. -/
theorem phaseProduct_sound (left right : Phase) (result : Phase × Bool)
    (accepted : phaseProduct left right = .ok result) :
    let exponent := max left.exponent right.exponent
    result.1.valid = true ∧ result.1.exponent ≤ exponent ∧
      turnNumeratorAt result exponent =
        ((left.numerator : Int) * (2 : Int) ^ (exponent - left.exponent) +
          (right.numerator : Int) * (2 : Int) ^ (exponent - right.exponent)) % (2 : Int) ^ exponent := by
  unfold phaseProduct at accepted
  dsimp only at accepted ⊢
  split at accepted
  · cases accepted
  · exact ⟨(reduceSigned_sound _ _ _ accepted).1, reduceSigned_exponent_le _ _ _ accepted,
      by simpa [alignedSum, Nat.shiftLeft_eq, Int.natCast_pow] using
        reduceSigned_at_input_exponent _ _ _ accepted⟩

theorem phaseProduct_comm (left right : Phase) : phaseProduct left right = phaseProduct right left := by
  simp only [phaseProduct, Nat.max_comm right.exponent left.exponent, alignedSum]
  rw [Nat.add_comm]

/-- Reflect the phase key in the half turn. Nonzero keys acquire a coefficient sign change. -/
def reflect (phase : Phase) : Phase :=
  if phase.numerator = 0 then phase
  else ⟨2 ^ (phase.exponent - 1) - phase.numerator, phase.exponent⟩

private theorem nonzero_phase_bounds (phase : Phase) (valid : phase.valid = true)
    (nonzero : phase.numerator ≠ 0) : phase.numerator % 2 = 1 ∧
      phase.numerator < 2 ^ (phase.exponent - 1) ∧ 1 < phase.exponent := by
  have bounds := (Phase.valid_iff phase).mp valid
  simp only [nonzero, ite_false] at bounds
  refine ⟨bounds.1, bounds.2, ?_⟩
  by_cases small : phase.exponent ≤ 1
  · have zero : phase.exponent - 1 = 0 := by omega
    simp only [zero, Nat.pow_zero] at bounds
    omega
  · omega

/-- The reflected nonzero key and its input add to one half turn at the same exponent. -/
theorem reflect_coordinates (phase : Phase) (valid : phase.valid = true) (nonzero : phase.numerator ≠ 0) :
    (reflect phase).exponent = phase.exponent ∧ (reflect phase).numerator ≠ 0 ∧
      (reflect phase).numerator + phase.numerator = 2 ^ (phase.exponent - 1) := by
  obtain ⟨_, upper, _⟩ := nonzero_phase_bounds phase valid nonzero
  simp only [reflect, nonzero, ite_false]
  exact ⟨True.intro, by omega, Nat.sub_add_cancel (Nat.le_of_lt upper)⟩

theorem reflect_valid (phase : Phase) (valid : phase.valid = true) : (reflect phase).valid = true := by
  by_cases zero : phase.numerator = 0
  · simpa [reflect, zero] using valid
  · obtain ⟨odd, upper, exponent⟩ := nonzero_phase_bounds phase valid zero
    have even : (2 ^ (phase.exponent - 1) : Nat) % 2 = 0 := by
      rw [show phase.exponent - 1 = phase.exponent - 2 + 1 by omega, Nat.pow_succ]
      simp
    apply (Phase.valid_iff _).mpr
    simp only [reflect, zero, ite_false]
    have positive : 2 ^ (phase.exponent - 1) - phase.numerator ≠ 0 := by omega
    simp only [positive, ite_false]
    omega

theorem reflect_involutive (phase : Phase) (valid : phase.valid = true) : reflect (reflect phase) = phase := by
  by_cases zero : phase.numerator = 0
  · simp [reflect, zero]
  · obtain ⟨sameExponent, nonzero, sum⟩ := reflect_coordinates phase valid zero
    have restored : 2 ^ ((reflect phase).exponent - 1) - (reflect phase).numerator = phase.numerator := by
      rw [sameExponent, ← sum]
      omega
    change (if (reflect phase).numerator = 0 then reflect phase else
      ⟨2 ^ ((reflect phase).exponent - 1) - (reflect phase).numerator, (reflect phase).exponent⟩) = phase
    simp only [nonzero, ite_false]
    rw [restored, sameExponent]

/-- Reflecting a nonzero key and flipping its sign represents the negated turn. -/
theorem reflect_negated_turn (phase : Phase) (valid : phase.valid = true) (nonzero : phase.numerator ≠ 0) :
    turnNumerator (reflect phase, true) phase.exponent = -(phase.numerator : Int) % (2 : Int) ^ phase.exponent := by
  obtain ⟨_, upper, exponent⟩ := nonzero_phase_bounds phase valid nonzero
  obtain ⟨_, _, sum⟩ := reflect_coordinates phase valid nonzero
  let half := (2 : Int) ^ (phase.exponent - 1)
  have full : (2 : Int) ^ phase.exponent = half * 2 := by
    conv => lhs; rw [show phase.exponent = phase.exponent - 1 + 1 by omega, Int.pow_succ]
  have positive : 0 < half := Int.pow_pos (by decide)
  have castSum := congrArg (fun n : Nat => (n : Int)) sum
  simp only [Int.natCast_add] at castSum
  change ((reflect phase).numerator : Int) + (phase.numerator : Int) = half at castSum
  have nFits : (phase.numerator : Int) < half := Int.ofNat_lt.mpr upper
  rw [Int.neg_emod_eq_sub_emod, full, Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [turnNumerator, ite_true]
  change ((reflect phase).numerator : Int) + half = half * 2 - phase.numerator
  omega

/-- Construct the unit exponential of a signed dyadic coordinate in the wide profile. -/
def checkedPhase (n : Int) (exponent : Nat) : Except Error Scalar := do
  let (phase, negative) ← reduceSigned n exponent
  checkedTerms [⟨phase, ⟨if negative then -1 else 1, 0⟩⟩]

/-- Reflect a nonzero phase and absorb the half turn in the coefficient sign. -/
def conjugateTerm (term : Term) : Term :=
  if term.phase.numerator = 0 then term else
    ⟨reflect term.phase, { term.coefficient with numerator := -term.coefficient.numerator }⟩

/-- Preserve the zero-phase coefficient and reverse the order of the reflected nonzero keys. -/
def conjugateTerms : List Term → List Term
  | [] => []
  | first :: rest =>
    if first.phase.numerator = 0 then first :: rest.reverse.map conjugateTerm
    else (first :: rest).reverse.map conjugateTerm

private theorem conjugateTerm_involutive (term : Term) (valid : term.phase.valid = true) :
    conjugateTerm (conjugateTerm term) = term := by
  by_cases zero : term.phase.numerator = 0
  · simp [conjugateTerm, zero]
  · have reflectedNonzero := (reflect_coordinates term.phase valid zero).2.1
    have first : conjugateTerm term =
        ⟨reflect term.phase, { term.coefficient with numerator := -term.coefficient.numerator }⟩ := by
      simp only [conjugateTerm, zero, ite_false]
    change (if (conjugateTerm term).phase.numerator = 0 then conjugateTerm term else
      ⟨reflect (conjugateTerm term).phase, { (conjugateTerm term).coefficient with
        numerator := -(conjugateTerm term).coefficient.numerator }⟩) = term
    rw [first]
    simp only [reflectedNonzero, ite_false, reflect_involutive term.phase valid, Int.neg_neg]

private theorem reverseConjugate_involutive (terms : List Term)
    (valid : ∀ term ∈ terms, term.phase.valid = true) :
    (terms.reverse.map conjugateTerm).reverse.map conjugateTerm = terms := by
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    have head := conjugateTerm_involutive term (valid term (by simp))
    have tail := ih (fun other member => valid other (List.mem_cons_of_mem term member))
    simp only [List.map_cons, Function.comp_apply, head, tail]

private theorem conjugateTerms_nonzero (terms : List Term)
    (nonzero : ∀ term ∈ terms, term.phase.numerator ≠ 0) :
    conjugateTerms terms = terms.reverse.map conjugateTerm := by
  cases terms with
  | nil => rfl
  | cons first rest => simp only [conjugateTerms, nonzero first (by simp), ite_false]

/-- Conjugation twice restores the entire canonical list, including its real term and coefficients. -/
theorem conjugateTerms_involutive (terms : List Term)
    (valid : ∀ term ∈ terms, term.phase.valid = true)
    (ordered : terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt)) :
    conjugateTerms (conjugateTerms terms) = terms := by
  cases terms with
  | nil => rfl
  | cons first rest =>
    by_cases zero : first.phase.numerator = 0
    · simp only [conjugateTerms, zero, ite_true]
      rw [reverseConjugate_involutive rest (fun term member => valid term (List.mem_cons_of_mem first member))]
    · have nonzero (term : Term) (member : term ∈ first :: rest) : term.phase.numerator ≠ 0 := by
        rcases List.mem_cons.mp member with rfl | tail
        · exact zero
        · intro lastZero
          have order := List.rel_of_pairwise_cons ordered tail
          have impossible : compare first.phase.numerator term.phase.numerator = .lt := by
            simpa only [phaseOrder, lastZero, beq_self_eq_true, Bool.or_true, ite_true] using order
          exact (Nat.not_lt_zero _ (lastZero ▸ Nat.compare_eq_lt.mp impossible))
      have reflected (term : Term) (member : term ∈ (first :: rest).reverse.map conjugateTerm) :
          term.phase.numerator ≠ 0 := by
        obtain ⟨prior, found, rfl⟩ := List.mem_map.mp member
        have original := List.mem_reverse.mp found
        have priorNonzero := nonzero prior original
        have reflectedNonzero := (reflect_coordinates prior.phase (valid prior original) priorNonzero).2.1
        simpa only [conjugateTerm, priorNonzero, ite_false] using reflectedNonzero
      rw [conjugateTerms_nonzero _ nonzero, conjugateTerms_nonzero _ reflected]
      exact reverseConjugate_involutive _ valid

/-- Provisional wide work limit, equal to Rust `MAX_WIDE_BITS`; sealing is D4. -/
def maxWideWorkBits := (256 * 1024) * 128

/-- The work charged for conjugation: `exponent - 1` bits for every key whose exponent
    exceeds 65, so that its numerator may need more than 64 bits. -/
def reflectionWork (terms : List Term) : Nat :=
  terms.foldl (fun used term => used + if term.phase.exponent > 65 then term.phase.exponent - 1 else 0) 0

/-- Check the wide work bound before allocating any reflected phase keys. -/
def checkedConj (scalar : Scalar) : Except Error Scalar :=
  if reflectionWork scalar.terms > maxWideWorkBits then .error .capacity
  else checkedTerms (conjugateTerms scalar.terms)

theorem checkedConj_terms (scalar result : Scalar) (accepted : checkedConj scalar = .ok result) :
    result.terms = conjugateTerms scalar.terms := by
  unfold checkedConj at accepted
  split at accepted
  · cases accepted
  · exact checkedTerms_terms _ _ accepted

/-- A successful sparse conjugation is canonical. -/
theorem checkedConj_canonical (scalar result : Scalar)
    (accepted : checkedConj scalar = .ok result) : result.Canonical := by
  unfold checkedConj at accepted
  split at accepted
  · cases accepted
  · exact checkedTerms_canonical _ _ accepted

/-- Two successful sparse conjugations preserve every term of a canonical input. -/
theorem checkedConj_involutive (input intermediate result : Scalar)
    (valid : ∀ term ∈ input.terms, term.phase.valid = true)
    (ordered : input.terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt))
    (first : checkedConj input = .ok intermediate) (second : checkedConj intermediate = .ok result) :
    result.terms = input.terms := by
  rw [checkedConj_terms _ _ second, checkedConj_terms _ _ first]
  exact conjugateTerms_involutive _ valid ordered

/-- The work charged for one phase product: zero when both keys fit 64 bits and their aligned
    sum is below 2^128, otherwise a bit bound for the wide operand or the aligned sum. -/
def phaseProductWork (left right : Phase) : Nat :=
  let leftBits := left.numerator.log2 + 1
  let rightBits := right.numerator.log2 + 1
  if left.numerator = 0 then (if rightBits > 64 then rightBits else 0)
  else if right.numerator = 0 then (if leftBits > 64 then leftBits else 0)
  else
    let exponent := max left.exponent right.exponent
    let width := max (leftBits + (exponent - left.exponent)) (rightBits + (exponent - right.exponent))
    if leftBits ≤ 64 ∧ rightBits ≤ 64 ∧ width ≤ 128 then
      if alignedSum left right exponent < 2 ^ 128 then 0 else width + 1
    else width + 1

private def signedProduct (left right : Coefficient) (negative : Bool) : Int :=
  let product := left.numerator * right.numerator
  if negative then -product else product

/-- Multiply a term pair and narrow the coefficient only after applying the half-turn sign. -/
def termProduct (left right : Term) : Except Error (Option Term) := do
  let (phase, negative) ← phaseProduct left.phase right.phase
  let coefficient ← normalizedCoefficientReference (signedProduct left.coefficient right.coefficient negative)
    (left.coefficient.exponent + right.coefficient.exponent)
  termFromProductCoefficient phase coefficient

theorem termProduct_coordinates (left right product : Term) (accepted : termProduct left right = .ok (some product)) :
    ∃ negative, phaseProduct left.phase right.phase = .ok (product.phase, negative) ∧
      ∃ shift, product.coefficient.exponent + shift = left.coefficient.exponent + right.coefficient.exponent ∧
        product.coefficient.numerator * (2 : Int) ^ shift =
          if negative then -(left.coefficient.numerator * right.coefficient.numerator)
          else left.coefficient.numerator * right.coefficient.numerator := by
  unfold termProduct at accepted
  cases keys : phaseProduct left.phase right.phase with
  | error error => simp [keys, bind, Except.bind] at accepted
  | ok key =>
    obtain ⟨phase, negative⟩ := key
    simp only [keys, bind, Except.bind] at accepted
    cases coefficient : normalizedCoefficientReference (signedProduct left.coefficient right.coefficient negative)
        (left.coefficient.exponent + right.coefficient.exponent) with
    | error error => simp [coefficient] at accepted
    | ok value =>
      have exactValue := normalizedCoefficientReference_value _ _ _ coefficient
      cases value with
      | none => simp [coefficient, termFromProductCoefficient] at accepted
      | some canonical =>
        simp only [coefficient, termFromProductCoefficient] at accepted
        split at accepted
        · cases accepted
        · cases accepted
          exact ⟨negative, rfl, exactValue⟩

/-- Charge the phase work and add the pair's contribution to the sparse accumulator. -/
def accumulatePair (left : Term) (state : Array Term × Nat) (right : Term) :
    Except Error (Array Term × Nat) := do
  let work := phaseProductWork left.phase right.phase
  if work > state.2 then throw .capacity
  let remaining := state.2 - work
  match ← termProduct left right with
  | none => return (state.1, remaining)
  | some product => return (← accumulateProduct state.1 product, remaining)

/-- Traverse the operand supports in their stored order with a single work budget. -/
def multiplySupports (left right : List Term) : Except Error (Array Term × Nat) :=
  left.foldlM (fun state a => right.foldlM (accumulatePair a) state) (#[], maxWideWorkBits)

/-- Multiply in canonical operand order within the existing pair and provisional wide work budgets. -/
def checkedMul (left right : Scalar) : Except Error Scalar := do
  if left.terms.length * right.terms.length > maxProductPairs then throw .capacity
  let (terms, _) ← multiplySupports left.terms right.terms
  checkedTerms terms.toList

/-- Successful sparse products have valid coordinates and strictly increasing phase keys. -/
theorem checkedMul_canonical (left right result : Scalar) (accepted : checkedMul left right = .ok result) :
    result.Canonical := by
  unfold checkedMul at accepted
  simp only [bind, Except.bind] at accepted
  split at accepted
  · contradiction
  · cases computed : multiplySupports left.terms right.terms with
    | error error => simp [computed] at accepted
    | ok state => exact checkedTerms_canonical state.1.toList result (by simpa [computed] using accepted)

/-- A constructed phase has at most `maxTerms` terms, canonical order and wide-valid terms. -/
theorem checkedPhase_profile (n : Int) (exponent : Nat) (scalar : Scalar)
    (computed : checkedPhase n exponent = .ok scalar) :
    scalar.terms.length ≤ maxTerms ∧ scalar.Canonical ∧ ∀ term ∈ scalar.terms, TermValid term := by
  unfold checkedPhase at computed
  cases reduced : reduceSigned n exponent with
  | error error => simp [reduced, bind, Except.bind] at computed
  | ok pair =>
    simp only [reduced, bind, Except.bind] at computed
    have valid := checkedTerms_valid _ _ computed
    exact ⟨valid.1, checkedTerms_canonical _ _ computed, valid.2⟩

#print axioms order_compare_shifted
#print axioms order_compare_shifted_reversed
#print axioms comparison_shift_fits
#print axioms cancelledBits_eq
#print axioms reduceSigned_sound
#print axioms reduceSigned_at_input_exponent
#print axioms reduceSigned_of_word
#print axioms phaseProduct_sound
#print axioms phaseProduct_comm
#print axioms termProduct_coordinates
#print axioms reflect_coordinates
#print axioms reflect_valid
#print axioms reflect_involutive
#print axioms reflect_negated_turn
#print axioms checkedConj_terms
#print axioms checkedConj_canonical
#print axioms checkedConj_involutive
#print axioms checkedMul_canonical
#print axioms checkedPhase_profile

end QleisliKernel.RInfScalar.Wide
