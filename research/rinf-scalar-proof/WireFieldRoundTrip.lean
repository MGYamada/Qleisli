import WireDecode

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

private theorem find_delimiter_after_field (field rest : List U8) (separator : U8)
    (separated : separator ∉ field) :
    (field ++ separator :: rest).findIdx (· == separator) = field.length := by
  apply (List.findIdx_eq (by simp : field.length < (field ++ separator :: rest).length)).mpr
  constructor
  · rw [List.getElem_append_right (Nat.le_refl field.length)]
    simp
  · intro index before
    rw [List.getElem_append_left before]
    have unlike : field[index] ≠ separator := by
      intro equal
      exact separated (equal ▸ List.getElem_mem before)
    simp [unlike]

theorem take_wire_delimited_field (consumed field rest : List U8) (separator : U8)
    (separated : separator ∉ field) :
    takeWireFieldModel (consumed ++ (field ++ separator :: rest)) consumed.length separator =
      (some field, consumed.length + field.length + 1) := by
  unfold takeWireFieldModel
  have inside : consumed.length ≤ (consumed ++ (field ++ separator :: rest)).length := by simp
  rw [ite_eq_left inside]
  simp only [List.drop_append_length, find_delimiter_after_field field rest separator separated,
    List.slice, Nat.add_sub_cancel_left]
  rw [List.take_append_of_le_length (Nat.le_refl field.length), List.take_length]

theorem take_wire_last_field (consumed field : List U8) (separator : U8)
    (separated : separator ∉ field) :
    takeWireFieldModel (consumed ++ field) consumed.length separator =
      (some field, consumed.length + field.length + 1) := by
  unfold takeWireFieldModel
  have inside : consumed.length ≤ (consumed ++ field).length := by simp
  have noDelimiter : field.findIdx (· == separator) = field.length := by
    apply List.findIdx_eq_length.mpr
    intro byte found
    have unlike : byte ≠ separator := fun same => separated (same ▸ found)
    simp [unlike]
  rw [ite_eq_left inside]
  simp only [List.drop_append_length, noDelimiter, List.slice, Nat.add_sub_cancel_left, List.take_length]

/-- A successful take consumes either one delimiter or the end of the body.
The field itself is free of the delimiter in either case. -/
theorem taken_wire_field_shape (wire field : List U8) (cursor next : Nat) (separator : U8)
    (taken : takeWireFieldModel wire cursor separator = (some field, next)) :
    cursor ≤ wire.length ∧ separator ∉ field ∧ next = cursor + field.length + 1 ∧
      ((∃ rest, wire.drop cursor = field ++ separator :: rest) ∨ wire.drop cursor = field) := by
  unfold takeWireFieldModel at taken
  by_cases inside : cursor ≤ wire.length
  · rw [ite_eq_left inside] at taken
    let suffix := wire.drop cursor
    let stop := suffix.findIdx (· == separator)
    have capture : ((some (suffix.take stop), cursor + stop + 1) : Option (List U8) × Nat) =
        (some field, next) := by simpa only [List.slice, Nat.add_sub_cancel_left] using taken
    have captured : suffix.take stop = field := Option.some.inj (congrArg Prod.fst capture)
    have advanced : cursor + stop + 1 = next := congrArg Prod.snd capture
    have within : stop ≤ suffix.length := List.findIdx_le_length
    have size : field.length = stop := by
      rw [← captured, List.length_take, Nat.min_eq_left within]
    have excludes : separator ∉ field := by
      rw [← captured]
      intro found
      obtain ⟨index, atIndex, equal⟩ := List.getElem_of_mem found
      have earlier : index < stop := by
        rw [List.length_take, Nat.min_eq_left within] at atIndex
        exact atIndex
      have notSeparator := List.not_of_lt_findIdx earlier
      rw [List.getElem_take] at equal
      rw [equal, beq_self_eq_true] at notSeparator
      contradiction
    refine ⟨inside, excludes, by omega, ?_⟩
    by_cases terminal : stop = suffix.length
    · right
      rw [← captured, terminal, List.take_length]
    · left
      have atSeparator : stop < suffix.length := by omega
      have actual := List.findIdx_getElem (p := (· == separator)) (w := atSeparator)
      have suffixAt : suffix[stop] = separator := beq_iff_eq.mp actual
      refine ⟨suffix.drop (stop + 1), ?_⟩
      change suffix = field ++ separator :: suffix.drop (stop + 1)
      rw [← captured, ← suffixAt, ← List.drop_eq_getElem_cons atSeparator, List.take_append_drop]
  · rw [ite_eq_right inside] at taken
    cases taken

#print axioms take_wire_delimited_field
#print axioms take_wire_last_field
#print axioms taken_wire_field_shape

end RInfScalarResearch
