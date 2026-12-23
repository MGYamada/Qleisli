import SurfaceLogical

/-! Three exact state witnesses. Each mutation acts after an ideal round
and stays on the code space, so a further syndrome check cannot detect it.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface.Tests

def encodedZero : Logical Unit Rat :=
  fun x y => if x.1 || y.1 then 0 else 1

def encodedPlus : Logical Unit Rat := fun _ _ => 1/2

def bell : Logical Bool Rat :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then 1/2 else 0

def ideal {E : Type} (m : Logical E Rat) := Phi (zeros 8) (encode m)

theorem ideal_eq {E : Type} (m : Logical E Rat) : ideal m = encode m :=
  code_projection (encoded_on_code m)

def expectZ (m : Logical Unit Rat) := m (false,()) (false,()) - m (true,()) (true,())

def expectX (m : Logical Unit Rat) := m (false,()) (true,()) + m (true,()) (false,())

def expectXX (m : Logical Bool Rat) :=
  m (false,false) (true,true) + m (false,true) (true,false) +
  m (true,false) (false,true) + m (true,true) (false,false)

def marginal (m : Logical Bool Rat) (b c : Bool) :=
  m (b,false) (c,false) + m (b,true) (c,true)

def mixed (b c : Bool) : Rat := if b = c then 1/2 else 0

private theorem distinguish {E : Type} (test : Logical E Rat → Rat)
    (ρ σ : Matrix E Rat) {a b : Rat} (before : test (restrict ρ) = a)
    (after : test (restrict σ) = b) (different : a ≠ b) : ρ ≠ σ := by
  intro same
  subst σ
  exact different (before.symm.trans after)

theorem reject_X :
    let ρ := ideal encodedZero
    let σ := sandwich logicalX.act ρ
    OnCode σ ∧ expectZ (restrict ρ) = 1 ∧ expectZ (restrict σ) = -1 ∧ ρ ≠ σ := by
  intro ρ σ
  have on : σ = encode (exchange encodedZero) := by unfold σ ρ; rw [ideal_eq, encoded_X]
  have start : expectZ (restrict ρ) = 1 := by
    unfold ρ
    rw [ideal_eq, restrict_encode]
    simp [expectZ, encodedZero]
    grind
  have finish : expectZ (restrict σ) = -1 := by
    rw [on, restrict_encode]
    simp [expectZ, exchange, encodedZero]
    grind
  exact ⟨on.symm ▸ encoded_on_code _, start, finish, distinguish expectZ ρ σ start finish (by decide)⟩

theorem reject_Z :
    let ρ := ideal encodedPlus
    let σ := sandwich logicalZ.act ρ
    OnCode σ ∧ expectX (restrict ρ) = 1 ∧ expectX (restrict σ) = -1 ∧ ρ ≠ σ := by
  intro ρ σ
  have on : σ = encode (reversePhase encodedPlus) := by unfold σ ρ; rw [ideal_eq, encoded_Z]
  have start : expectX (restrict ρ) = 1 := by
    unfold ρ
    rw [ideal_eq, restrict_encode]
    simp only [expectX, encodedPlus]
    grind
  have finish : expectX (restrict σ) = -1 := by
    rw [on, restrict_encode]
    simp [expectX, reversePhase, encodedPlus, sign]
    grind
  exact ⟨on.symm ▸ encoded_on_code _, start, finish, distinguish expectX ρ σ start finish (by decide)⟩

theorem reject_forget_Z :
    let ρ := ideal bell
    let σ := forgetZ ρ
    OnCode σ ∧ marginal (restrict ρ) = mixed ∧ marginal (restrict σ) = mixed ∧
    expectXX (restrict ρ) = 1 ∧ expectXX (restrict σ) = 0 ∧ ρ ≠ σ := by
  intro ρ σ
  have on : σ = encode (dephase bell) := by unfold σ ρ; rw [ideal_eq, encoded_forget]
  have start : expectXX (restrict ρ) = 1 := by
    unfold ρ
    rw [ideal_eq, restrict_encode]
    simp [expectXX, bell]
    grind
  have finish : expectXX (restrict σ) = 0 := by
    rw [on, restrict_encode]
    simp [expectXX, dephase]
    grind
  refine ⟨on.symm ▸ encoded_on_code _, ?_, ?_, start, finish,
    distinguish expectXX ρ σ start finish (by decide)⟩
  · unfold ρ
    rw [ideal_eq, restrict_encode]
    funext b c
    cases b <;> cases c <;> simp [marginal, bell, mixed] <;> grind
  · rw [on, restrict_encode]
    funext b c
    cases b <;> cases c <;> simp [marginal, dephase, bell, mixed] <;> grind

end FamilyInduction.Surface.Tests
