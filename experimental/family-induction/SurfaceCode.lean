import SurfacePublic

/-! Preservation for the simultaneous +1 eigenspace, including arbitrary
coherences across the two independent reference indices.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction.Surface
open Lean.Grind

variable {E K : Type} [Field K]

/-- Both sides of the joint matrix are supported on the code space.
There is no assumption that the logical subsystem factors from E. -/
def OnCode (ρ : Matrix E K) : Prop :=
  ∀ i : Index, left (generator i).act ρ = ρ ∧ right (generator i).act ρ = ρ

variable [IsCharP K 0]

theorem fixed_Q (i : Index) (v : Ket E K) (fixed : (generator i).act v = v) :
    Q i false v = v := by
  funext x
  simp [Q, projector, sign, fixed]
  grind

private theorem fixed_patch (is : List Index) (v : Ket E K)
    (fixed : ∀ i : Index, (generator i).act v = v) :
    patch is (zeros is.length) v = v := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change patch is (zeros is.length) (Q i false v) = v
    rw [fixed_Q i v (fixed i), ih]

theorem code_projection {ρ : Matrix E K} (code : OnCode ρ) :
    Phi (zeros 8) ρ = ρ := by
  have columns : right (P (zeros 8)) ρ = ρ := by
    funext x
    exact fixed_patch order (ρ x) (fun i => congrFun (code i).2 x)
  unfold Phi sandwich
  rw [columns]
  funext x y
  have fixed : ∀ i : Index, (generator i).act (fun z => ρ z y) = fun z => ρ z y := by
    intro i
    funext z
    exact congrFun (congrFun (code i).1 z) y
  exact congrFun (fixed_patch order _ fixed) x

theorem code_syndrome {ρ : Matrix E K} (code : OnCode ρ) (s : Syndrome) :
    Phi s ρ = if s = zeros 8 then ρ else zeroMatrix := by
  have projected := Phi_mul s (zeros 8) ρ
  rw [code_projection code] at projected
  exact projected

theorem code_space {ρ : Matrix E K} (code : OnCode ρ) (r : Nat) :
    interpret (surface_code_d3 r) ρ = some
      (fun s flag => if s = zeros 8 ∧ flag = true then ρ else zeroMatrix) := by
  rw [public_instrument]
  congr 1
  funext s flag
  cases r with
  | zero => rfl
  | succ k =>
    cases flag <;> simp [expected, code_syndrome code]

end FamilyInduction.Surface
