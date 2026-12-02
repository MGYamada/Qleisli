import ExtractedScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar

private theorem u32_sub_ok (a b : U32) (h : b.val ≤ a.val) :
    (a - b : Result U32) = Result.ok ⟨BitVec.ofNat 32 (a.val - b.val)⟩ := by
  change UScalar.sub a b = _
  simp [UScalar.sub, Nat.not_lt.mpr h]

private theorem u32_difference (a b : U32) :
    (UScalar.mk (ty := .U32) (BitVec.ofNat 32 (a.val - b.val))).val = a.val - b.val := by
  change (a.val - b.val) % (2 ^ 32) = a.val - b.val
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.hBounds)

/-- An exponent gap of 64 bits or more returns the Rust capacity variant. -/
theorem extracted_add_refuses_exponent_gap (left right : Coefficient)
    (gap : 63 < left.exponent.val - right.exponent.val ∨
      63 < right.exponent.val - left.exponent.val) :
    add_coefficients left right = .ok (.Err .Capacity) := by
  let e := core.cmp.impls.OrdU32.max left.exponent right.exponent
  have he : e.val = max left.exponent.val right.exponent.val :=
    core.cmp.impls.OrdU32.max_val _ _
  have hleft : left.exponent.val ≤ e.val := by
    rw [he]
    omega
  have hright : right.exponent.val ≤ e.val := by
    rw [he]
    omega
  have overflow : 63 < e.val - left.exponent.val ∨ 63 < e.val - right.exponent.val := by
    rw [he]
    omega
  have hexponent : core.cmp.impls.OrdU32.max left.exponent right.exponent = e := rfl
  by_cases h : 63 < e.val - left.exponent.val
  · simp [add_coefficients, lift, hexponent, u32_sub_ok _ _ hleft,
      u32_sub_ok _ _ hright, u32_difference, h]
  · have h' := overflow.resolve_left h
    simp [add_coefficients, lift, hexponent, u32_sub_ok _ _ hleft,
      u32_sub_ok _ _ hright, u32_difference, h']

#print axioms extracted_add_refuses_exponent_gap
