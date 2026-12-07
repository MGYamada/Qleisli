import Init.Data.Nat.Coprime
import Init.Data.List.Nat.Basic

/-! Executable part extracted unchanged from Order and Reduction. -/
namespace Shor

def powMod (N a : Nat) : Nat → Nat
  | 0 => 1 % N
  | r+1 => (a * powMod N a r) % N

/-- Euclid's continued-fraction denominator recurrence. No Real or
continued-fraction library, and no silent search for the order. -/
def cfDenominators : Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _, _ => []
  | fuel+1, n, d, prevprev, prev =>
    if d=0 then [] else
      let next := (n/d)*prev + prevprev
      next :: cfDenominators fuel d (n%d) prev next

def measuredCandidates (y Q bound : Nat) : List Nat :=
  if y=0 ∨ Q≤y then []
  else (cfDenominators (Q+1) y Q 1 0).filter fun r => decide (r≤bound)

def periodCandidates (N a : Nat) (candidates : List Nat) : List Nat :=
  candidates.filter (fun q => decide (0 < q ∧ powMod N a q = 1))

def pickPeriod (N a : Nat) (candidates : List Nat) : Option Nat :=
  (periodCandidates N a candidates).min?

def ProperFactor (N d : Nat) : Prop := 1 < d ∧ d < N ∧ d ∣ N

def recoverFactor (N a r : Nat) : Option Nat :=
  if 0 < r ∧ r%2=0 ∧ powMod N a r = 1 then
    let d := Nat.gcd (powMod N a (r/2)-1) N
    if 1 < d ∧ d < N then some d else none
  else none

theorem recoverFactor_sound (N a r d : Nat) (h : recoverFactor N a r = some d) :
    ProperFactor N d := by
  unfold recoverFactor at h
  split at h
  · dsimp at h
    split at h
    · rename_i hb
      injection h with eq
      rw [← eq]
      exact ⟨hb.1, hb.2, Nat.gcd_dvd_right _ _⟩
    · contradiction
  · contradiction

def factorFromMeasurement (N a y Q bound : Nat) : Option (Nat × Nat) := do
  let r ← pickPeriod N a (measuredCandidates y Q bound)
  let d ← recoverFactor N a r
  return (d,N/d)

theorem factorFromMeasurement_sound (N a y Q bound d e : Nat)
    (h : factorFromMeasurement N a y Q bound = some (d,e)) :
    ProperFactor N d ∧ 1 < e ∧ d*e=N := by
  unfold factorFromMeasurement at h
  cases hp : pickPeriod N a (measuredCandidates y Q bound) with
  | none => simp [hp, bind, Option.bind] at h
  | some r =>
    cases hr : recoverFactor N a r with
    | none => simp [hp, hr, bind, Option.bind] at h
    | some dd =>
      have hd := recoverFactor_sound N a r dd hr
      simp [hp, hr, bind, Option.bind, pure, Pure.pure] at h
      obtain ⟨rfl,rfl⟩ := h
      have hm := Nat.mul_div_cancel' hd.2.2
      refine ⟨hd, ?_, hm⟩
      by_cases hl : 1 < N/dd
      · exact hl
      · have hle : N/dd ≤ 1 := by omega
        have hh := Nat.mul_le_mul_left dd hle
        rw [Nat.mul_one, hm] at hh
        have := hd.2.1
        omega

#print axioms recoverFactor_sound
#print axioms factorFromMeasurement_sound

end Shor
