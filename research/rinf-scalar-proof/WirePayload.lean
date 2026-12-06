import WireDecode

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP
open alloc.vec (Vec)

namespace RInfScalarResearch

abbrev WireRowModel := Option (List U8) → Option Phase → Except ScalarError Term

def mappedWireRow : core.result.Result Term ScalarError → Except ScalarError Term
  | .Ok term => .ok term
  | .Err error => .error error

def wireRowModelCorrect (readRow : WireRowModel) : Prop :=
  ∀ (field : Option (Slice U8)) (previous : Option Phase),
    (field.map Slice.length).getD 0 < Usize.max →
    parse_wire_term field previous ⦃ result =>
      mappedWireRow result = readRow (field.map Slice.val) previous ⦄

def wireTermListModel (readRow : WireRowModel) (wire : List U8) :
    Nat → Nat → Option Phase → Except ScalarError (Nat × List Term)
  | 0, cursor, _ => .ok (cursor, [])
  | remaining + 1, cursor, previous =>
    let (field, next) := takeWireFieldModel wire cursor 10#u8
    (readRow field previous).bind fun term =>
      (wireTermListModel readRow wire remaining next (some term.phase)).map
        (fun (final, rest) => (final, term :: rest))

def wirePayloadModel (readRow : WireRowModel) (wire : List U8) (cursor count : Nat) :
    Except ScalarError (List Term) :=
  (wireTermListModel readRow wire count cursor none).bind fun (final, terms) =>
    if final ≤ wire.length then .error .InvalidWire else .ok terms

def mappedRustScalar : core.result.Result SparseScalar ScalarError → Except ScalarError (List Term)
  | .Ok scalar => .ok scalar.val
  | .Err error => .error error

private def mappedTermRead (result : Usize × Vec Term × Option ScalarError) :
    Except ScalarError (Nat × List Term) :=
  let (cursor, terms, failure) := result
  match failure with
  | none => .ok (cursor.val, terms.val)
  | some error => .error error

private theorem field_length_le (wire : List U8) (cursor : Nat) (separator : U8) :
    ((takeWireFieldModel wire cursor separator).1.map List.length).getD 0 ≤ wire.length := by
  unfold takeWireFieldModel
  split
  · simp only [Option.map_some, Option.getD_some]
    exact List.slice_length_le _ _ _
  · simp

private theorem stopped_after_failure (wire : Slice U8) (cursor count index : Usize)
    (prefixTerms : Vec Term) (previous : Option Phase) (error : ScalarError) :
    decode_terms_loop wire cursor count prefixTerms (some error) previous index =
      .ok (cursor, prefixTerms, some error) := by
  unfold decode_terms_loop
  rw [loop.eq_def]
  by_cases more : index < count <;> simp [decode_terms_loop.body, more, core.option.Option.is_none]

private theorem extracted_read_term_list (wire : Slice U8) (room : wire.length < Usize.max)
    (readRow : WireRowModel)
    (rowCorrect : wireRowModelCorrect readRow)
    (remaining : Nat) (cursor count index : Usize) (prefixTerms : Vec Term) (previous : Option Phase)
    (counting : count.val = index.val + remaining)
    (vectorRoom : prefixTerms.val.length + remaining ≤ Usize.max) :
    decode_terms_loop wire cursor count prefixTerms none previous index ⦃ output =>
      mappedTermRead output =
        (wireTermListModel readRow wire.val remaining cursor.val previous).map
          (fun (final, terms) => (final, prefixTerms.val ++ terms)) ⦄ := by
  induction remaining generalizing cursor index prefixTerms previous with
  | zero =>
    unfold decode_terms_loop
    rw [loop.eq_def]
    have exhausted : ¬ index < count := by scalar_tac
    simp [decode_terms_loop.body, exhausted, spec_ok, mappedTermRead, wireTermListModel, Except.map]
  | succ remaining ih =>
    unfold decode_terms_loop
    rw [loop.eq_def]
    have more : index < count := by scalar_tac
    have noFailure : core.option.Option.is_none (none : Option ScalarError) = true := rfl
    simp only [decode_terms_loop.body, more, ite_true, noFailure]
    rw [Std.bind_assoc]
    apply spec_bind (extracted_take_wire_field wire cursor 10#u8 room)
    rintro ⟨field, next⟩ captured
    change (field.map Slice.val, next.val) = takeWireFieldModel wire.val cursor.val 10#u8 at captured
    have fieldFits : (field.map Slice.length).getD 0 < Usize.max := by
      have bound := field_length_le wire.val cursor.val 10#u8
      rw [← captured] at bound
      cases field with
      | none => exact Nat.lt_of_le_of_lt (Nat.zero_le _) room
      | some field => exact Nat.lt_of_le_of_lt bound room
    change Std.bind (Std.bind (parse_wire_term field previous) _) _ ⦃ _ ⦄
    rw [Std.bind_assoc]
    apply spec_bind (rowCorrect field previous fieldFits)
    intro row parsed
    have increment (nextIndex : Usize) (step : nextIndex.val = index.val + (1#usize : Usize).val) :
        count.val = nextIndex.val + remaining := by scalar_tac
    rw [wireTermListModel, ← captured]
    cases row with
    | Err error =>
      change Except.error error = readRow (field.map Slice.val) previous at parsed
      simp only [Std.bind_ok]
      change Std.bind (Std.bind (index + 1#usize : Result Usize) _) _ ⦃ _ ⦄
      rw [Std.bind_assoc]
      apply spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      intro nextIndex _
      rw [Std.bind_ok]
      change decode_terms_loop wire next count prefixTerms (some error) previous nextIndex ⦃ _ ⦄
      rw [stopped_after_failure]
      simp [spec_ok, mappedTermRead, ← parsed, Except.bind, Except.map]
    | Ok term =>
      change Except.ok term = readRow (field.map Slice.val) previous at parsed
      simp only [Std.bind_assoc]
      apply spec_bind (Vec.push_spec prefixTerms term (by omega))
      intro extended added
      simp only [Std.bind_ok]
      change Std.bind (Std.bind (index + 1#usize : Result Usize) _) _ ⦃ _ ⦄
      rw [Std.bind_assoc]
      apply spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      intro nextIndex advanced
      have extendedRoom : extended.val.length + remaining ≤ Usize.max := by
        simp only [added, List.length_append, List.length_singleton]
        omega
      rw [Std.bind_ok]
      change decode_terms_loop wire next count extended none (some term.phase) nextIndex ⦃ _ ⦄
      apply spec_mono (ih next nextIndex extended (some term.phase) (increment _ advanced) extendedRoom)
      intro output agrees
      rw [agrees, ← parsed]
      cases suffix : wireTermListModel readRow wire.val remaining next.val (some term.phase) <;>
        simp [suffix, Except.bind, Except.map, added, List.append_assoc]

/-- The extracted payload loop visits exactly the declared rows, propagates
the first row refusal, and refuses trailing bytes after the expected rows. -/
theorem extracted_decode_wire_payload (wire : Slice U8) (cursor count : Usize)
    (room : wire.length < Usize.max) (readRow : WireRowModel)
    (rowCorrect : wireRowModelCorrect readRow) :
    decode_terms wire cursor count ⦃ output =>
      mappedRustScalar output = wirePayloadModel readRow wire.val cursor.val count.val ⦄ := by
  unfold decode_terms wirePayloadModel
  apply spec_bind (extracted_read_term_list wire room readRow rowCorrect count.val cursor count
    0#usize (Vec.new Term) none (by scalar_tac) (by simp [Vec.new]; scalar_tac))
  rintro ⟨final, terms, failure⟩ agrees
  cases failure with
  | some error =>
    simp only [mappedTermRead] at agrees
    have failureMatch : Except.error error = wireTermListModel readRow wire.val count.val cursor.val none := by
      cases model : wireTermListModel readRow wire.val count.val cursor.val none <;>
        simp_all [Except.map]
    simp [spec_ok, mappedRustScalar, ← failureMatch, Except.bind]
  | none =>
    simp only [mappedTermRead] at agrees
    have successMatch : Except.ok (final.val, terms.val) = wireTermListModel readRow wire.val count.val cursor.val none := by
      cases model : wireTermListModel readRow wire.val count.val cursor.val none <;>
        simp_all [Except.map, Vec.new]
    rw [← successMatch]
    by_cases trailing : final.val ≤ wire.val.length <;>
      simp [trailing, spec_ok, mappedRustScalar, Except.bind]

def rustWireDecodeModel (readRow : WireRowModel) (wire : List U8) :
    Except ScalarError (List Term) :=
  (wirePrefixModel wire).bind fun (body, cursor, count) =>
    wirePayloadModel readRow body cursor count

/-- The extracted wire decoder follows the full message model whenever the
actual row parser agrees with the supplied row model. -/
theorem extracted_wire_decode_with_rows (wire : Slice U8) (readRow : WireRowModel)
    (rowCorrect : wireRowModelCorrect readRow) :
    decode_wire wire ⦃ output => mappedRustScalar output = rustWireDecodeModel readRow wire.val ⦄ := by
  apply extracted_decode_wire_prefix
  · intro error refused
    simp [mappedRustScalar, rustWireDecodeModel, refused, Except.bind]
  · intro body cursor count started room
    simpa [rustWireDecodeModel, started, Except.bind] using
      extracted_decode_wire_payload body cursor count room readRow rowCorrect

#print axioms extracted_decode_wire_payload
#print axioms extracted_wire_decode_with_rows

end RInfScalarResearch
