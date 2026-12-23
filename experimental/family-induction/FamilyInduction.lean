import Init

/-! Proof rules for static recursion and finite folds. This experiment has no
production entry point.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace FamilyInduction

theorem recursion (P : Nat → Prop) (base : P 0)
    (step : ∀ n, P n → P (n + 1)) : ∀ n, P n :=
  Nat.rec base step

/-- The upper bound is fixed throughout. In particular a vacuous step on an
inverted interval cannot transport the initialization to the endpoint. -/
theorem fold {a b : Nat} (I : Nat → Prop) {Post : Prop} (bounds : a ≤ b)
    (init : I a) (step : ∀ k, a ≤ k → k < b → I k → I (k + 1))
    (finish : I b → Post) : Post := by
  have atIndex : ∀ k, a ≤ k → k ≤ b → I k := by
    intro k lower
    induction lower with
    | refl => exact fun _ => init
    | @step k lower ih =>
      intro upper
      exact step k lower upper (ih (Nat.le_of_lt upper))
  exact finish (atIndex b bounds (Nat.le_refl _))

variable {α : Type}

/-- Count completed iterations. The body receives the actual source index.
Use the total recursor directly to avoid compiler-generated recursive helpers. -/
def runSteps (a : Nat) (body : Nat → α → α) (initial : α) (n : Nat) : α :=
  Nat.rec initial (fun k carry => body (a + k) carry) n

@[simp] theorem runSteps_zero (a : Nat) (body : Nat → α → α) (initial : α) :
    runSteps a body initial 0 = initial := rfl

@[simp] theorem runSteps_succ (a : Nat) (body : Nat → α → α) (initial : α) (n : Nat) :
    runSteps a body initial (n+1) = body (a+n) (runSteps a body initial n) := rfl

/-- The option records applicability of this rule only. -/
def runFold (a b : Nat) (initial : α) (body : Nat → α → α) : Option α :=
  if a ≤ b then some (runSteps a body initial (b - a)) else none

theorem empty (a : Nat) (initial : α) (body : Nat → α → α) :
    runFold a a initial body = some initial := by
  simp [runFold]

theorem inverted {a b : Nat} (h : b < a) (initial : α) (body : Nat → α → α) :
    runFold a b initial body = none := by
  simp [runFold, Nat.not_le_of_gt h]

theorem runFold_spec {a b : Nat} {initial : α} {body : Nat → α → α}
    (I : Nat → α → Prop) (bounds : a ≤ b) (init : I a initial)
    (step : ∀ k, a ≤ k → k < b → ∀ x, I k x → I (k + 1) (body k x)) :
    ∃ x, runFold a b initial body = some x ∧ I b x := by
  refine ⟨_, ite_eq_left bounds, ?_⟩
  apply fold (fun k => I k (runSteps a body initial (k - a))) bounds
  · simpa using init
  · intro k lower upper ih
    rw [show k + 1 - a = (k - a) + 1 by omega, runSteps_succ, Nat.add_sub_of_le lower]
    exact step k lower upper _ ih
  · exact id

/-- Literal substitution, including every artifact field. -/
def IsInstance (artifact : α) (family : Nat → α) (n : Nat) : Prop :=
  artifact = family n

instance [DecidableEq α] (artifact : α) (family : Nat → α) (n : Nat) :
    Decidable (IsInstance artifact family n) :=
  inferInstanceAs (Decidable (artifact = family n))

theorem IsInstance.transfer {artifact : α} {family : Nat → α} {n : Nat}
    (bound : IsInstance artifact family n) (P : Nat → α → Prop)
    (checked : ∀ k, P k (family k)) : P n artifact := by
  rw [show artifact = family n from bound]
  exact checked n

/-- A provider-relative example. The argument is the operation's meaning,
not a name from which inverse or controlled access could be inferred. -/
def iterate (u : α → α) (n : Nat) : α → α :=
  Nat.rec (motive := fun _ => α → α) id (fun _ v => u ∘ v) n

def squarePower (u : α → α) (e : Nat) : α → α :=
  Nat.rec u (fun _ v => v ∘ v) e

theorem squarePower_meaning (u : α → α) (e : Nat) :
    squarePower u e = iterate u (2^e) := by
  have add (a b : Nat) : iterate u (a+b) = iterate u a ∘ iterate u b := by
    induction a with
    | zero => rw [Nat.zero_add]; rfl
    | succ a ih =>
      rw [Nat.succ_add]
      exact congrArg (u ∘ ·) ih
  apply recursion (fun k => squarePower u k = iterate u (2^k)) _ _ e
  · rfl
  · intro k ih
    change squarePower u k ∘ squarePower u k = _
    rw [ih, Nat.pow_succ, Nat.mul_two, add]

end FamilyInduction
