import ExtractedScalar

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

private theorem spec_to_ok {α : Type} {r : Result α} {expected : α} :
    r ⦃ actual => actual = expected ⦄ → r = .ok expected := by
  cases r <;> simp

-- The field cursor is one past the end of the stripped wire after a final field.
private theorem empty_count (wire : Slice U8) (offset : Usize)
    (exhausted : wire.length < offset.val) :
    decode_terms wire offset 0#usize =
      .ok (.Ok (alloc.vec.Vec.new Term)) := by
  have loop_result :
      decode_terms_loop wire offset 0#usize (alloc.vec.Vec.new Term) none none 0#usize =
        .ok (offset, alloc.vec.Vec.new Term, none) := by
    unfold decode_terms_loop
    rw [loop.eq_def]
    simp [decode_terms_loop.body]
  simpa [decode_terms, loop_result] using exhausted

private theorem same_bytes_loop_reflexive (wire : Slice U8) (index : Usize)
    (in_bounds : index.val ≤ wire.length) :
    same_bytes_loop wire wire index ⦃ stop => stop = Slice.len wire ⦄ := by
  unfold same_bytes_loop
  apply loop.spec_decr_nat (fun i => wire.length - i.val)
    (fun i => i.val ≤ wire.length)
  · intro i bounded
    unfold same_bytes_loop.body
    dsimp only
    split
    · rename_i continues
      have inside : i.val < wire.length := by scalar_tac
      apply spec_bind (Slice.index_usize_spec wire i inside)
      intro a eq_a
      apply spec_bind (Slice.index_usize_spec wire i inside)
      intro b eq_b
      have same : a = b := eq_a.trans eq_b.symm
      simp only [same, ↓reduceIte]
      apply spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro next increased
      simp only [spec_ok]
      constructor <;> scalar_tac
    · rename_i stops
      simp only [spec_ok]
      scalar_tac
  · exact in_bounds

private theorem same_bytes_reflexive (wire : Slice U8) :
    same_bytes wire wire = .ok true := by
  unfold same_bytes
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [spec_to_ok (same_bytes_loop_reflexive wire 0#usize (by scalar_tac))]
  simp

-- The scanner ends at the first delimiter, or at the length of the slice.
private theorem field_scan (wire : Slice U8) (delimiter : U8) (first last : Usize)
    (ordered : first.val ≤ last.val) (last_in_bounds : last.val ≤ wire.length)
    (before : ∀ j : Nat, first.val ≤ j → j < last.val → wire.val[j]? ≠ some delimiter)
    (at_last : last.val < wire.length → wire.val[last.val]? = some delimiter) :
    take_field_loop wire delimiter first ⦃ j => j = last ⦄ := by
  unfold take_field_loop
  apply loop.spec_decr_nat (fun j => last.val - j.val)
    (fun j => first.val ≤ j.val ∧ j.val ≤ last.val)
  · intro j bounds
    unfold take_field_loop.body
    dsimp only
    split
    · rename_i can_read
      have in_bounds : j.val < wire.length := by scalar_tac
      apply spec_bind (Slice.index_usize_spec wire j in_bounds)
      intro byte read
      by_cases precedes : j.val < last.val
      · have differs : byte ≠ delimiter := by
          intro eq
          apply before j.val bounds.1 precedes
          rw [List.getElem?_eq_getElem in_bounds, ← read, eq]
        have continue_test : (byte != delimiter) = true := by simpa using differs
        rw [ite_eq_left continue_test]
        apply spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
        intro next increased
        simp only [spec_ok]
        constructor
        · constructor <;> scalar_tac
        · scalar_tac
      · have at_stop : j = last := by scalar_tac
        subst j
        have eq : byte = delimiter := by
          simpa [List.getElem?_eq_getElem in_bounds, ← read] using at_last in_bounds
        simp [eq]
    · rename_i cannot_read
      simp only [spec_ok]
      scalar_tac
  · exact ⟨Nat.le_refl _, ordered⟩

private theorem field_at (wire : Slice U8) (delimiter : U8) (first last : Usize)
    (ordered : first.val ≤ last.val) (last_in_bounds : last.val ≤ wire.length)
    (room : wire.length < Usize.max)
    (before : ∀ j : Nat, first.val ≤ j → j < last.val → wire.val[j]? ≠ some delimiter)
    (at_last : last.val < wire.length → wire.val[last.val]? = some delimiter) :
    take_field wire first delimiter ⦃ r => r.2.val = last.val + 1 ∧
      ∃ part, r.1 = some part ∧ part.val = wire.val.slice first.val last.val ⦄ := by
  unfold take_field
  have first_in_bounds : ¬ first > Slice.len wire := by scalar_tac
  rw [ite_eq_right first_in_bounds, spec_to_ok (field_scan wire delimiter first last ordered
    last_in_bounds before at_last), Std.bind_ok]
  apply spec_bind (Usize.add_spec (x := last) (y := 1#usize) (by scalar_tac))
  intro next advanced
  apply spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := first, «end» := last } wire (by scalar_tac) last_in_bounds)
  intro part sliced
  simp only [spec_ok]
  exact ⟨advanced, part, rfl, sliced.1⟩

private def zeroDigit : Slice U8 := .from [48#u8] (by scalar_tac)

private theorem index_advance : (0#usize + 1#usize : Result Usize) = .ok 1#usize := by
  apply spec_to_ok
  apply spec_mono (Usize.add_spec (by scalar_tac))
  intro i advanced
  scalar_tac

private theorem zero_digit_index : zeroDigit.index_usize 0#usize = .ok 48#u8 := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  have zero : (0#usize).val = 0 := by scalar_tac
  rw [zero]
  rfl

private theorem zero_digit_length : Slice.len zeroDigit = 1#usize := by
  apply (UScalar.eq_equiv _ _).2
  rw [Slice.len_val]
  rfl

private theorem decimal_zero_digits : decimal_loop0 zeroDigit 0#usize = .ok 1#usize := by
  have first : decimal_loop0.body zeroDigit 0#usize = .ok (.cont 1#usize) := by
    have less : (0#usize) < 1#usize := by scalar_tac
    have digit : core.num.U8.wrapping_sub 48#u8 48#u8 < 10#u8 := by decide
    simp only [decimal_loop0.body, zero_digit_length, less, ↓reduceIte, zero_digit_index,
      Std.bind_ok, lift, digit, index_advance]
  have last : decimal_loop0.body zeroDigit 1#usize = .ok (.done 1#usize) := by
    simp [decimal_loop0.body, zero_digit_length]
  unfold decimal_loop0
  rw [loop.eq_def, first, Std.bind_ok]
  dsimp only
  rw [loop.eq_def, last, Std.bind_ok]

private def zeroMagnitudeBody : I128 × Usize → Result (ControlFlow (I128 × Usize) I128) :=
  fun (magnitude, index) => decimal_loop1.body zeroDigit magnitude index

private theorem decimal_zero_magnitude :
    decimal_loop1 zeroDigit 0#i128 0#usize = .ok 0#i128 := by
  have first : zeroMagnitudeBody (0#i128, 0#usize) = .ok (.cont (0#i128, 1#usize)) := by
    have less : (0#usize) < 1#usize := by scalar_tac
    have times : (0#i128 * 10#i128 : Result I128) = .ok 0#i128 := rfl
    have diff : (48#u8 - 48#u8 : Result U8) = .ok 0#u8 := rfl
    have cast : UScalar.hcast .I128 0#u8 = 0#i128 := rfl
    have plus : (0#i128 + 0#i128 : Result I128) = .ok 0#i128 := rfl
    simp [zeroMagnitudeBody, decimal_loop1.body, zero_digit_length, less, times,
      zero_digit_index, diff, lift, cast, plus, index_advance]
  have last : zeroMagnitudeBody (0#i128, 1#usize) = .ok (.done 0#i128) := by
    simp [zeroMagnitudeBody, decimal_loop1.body, zero_digit_length]
  change loop zeroMagnitudeBody (0#i128, 0#usize) = _
  rw [loop.eq_def, first, Std.bind_ok]
  dsimp only
  rw [loop.eq_def, last, Std.bind_ok]

private theorem decimal_reads_zero (max : I128) (nonnegative : 0#i128 ≤ max) :
    decimal (some zeroDigit) 0#i128 max = .ok (.Ok 0#i128) := by
  have value : 0 ≤ max.val := by scalar_tac
  have digit_list : zeroDigit.val = [48#u8] := rfl
  simp [decimal, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    zero_digit_index, digit_list, decimal_zero_digits, decimal_zero_magnitude, value]

private def zeroWireBody : Slice U8 :=
  .from (VERSION_BYTES.val ++ [10#u8, 48#u8]) (by
    have length : VERSION_BYTES.length = 16 := by unfold VERSION_BYTES; rfl
    simp [length]
    scalar_tac)

private theorem zero_body_length : zeroWireBody.length = 18 := by
  unfold zeroWireBody VERSION_BYTES
  rfl

private theorem read_version :
    take_field zeroWireBody 0#usize 10#u8 = .ok (some VERSION_BYTES, 17#usize) := by
  have version_size : VERSION_BYTES.length = 16 := by unfold VERSION_BYTES; rfl
  have no_newline : 10#u8 ∉ VERSION_BYTES.val := by
    unfold VERSION_BYTES
    decide
  have before (j : Nat) (_ : (0#usize).val ≤ j) (within : j < (16#usize).val) :
      zeroWireBody.val[j]? ≠ some 10#u8 := by
    have in_version : j < VERSION_BYTES.length := by scalar_tac
    intro found
    simp only [zeroWireBody, Slice.from_val] at found
    rw [List.getElem?_append_left in_version] at found
    exact no_newline (List.mem_of_getElem? found)
  have at_end (_ : (16#usize).val < zeroWireBody.length) :
      zeroWireBody.val[(16#usize).val]? = some 10#u8 := by
    have i : (16#usize).val = 16 := by scalar_tac
    rw [i]
    unfold zeroWireBody VERSION_BYTES
    rfl
  apply spec_to_ok
  apply spec_mono (field_at zeroWireBody 10#u8 0#usize 16#usize
    (by scalar_tac) (by rw [zero_body_length]; scalar_tac)
    (by rw [zero_body_length]; scalar_tac) before at_end)
  rintro ⟨optionPart, next⟩ ⟨advanced, part, found, bytes⟩
  dsimp only at advanced found
  have next_eq : next = 17#usize := by scalar_tac
  have part_eq : part = VERSION_BYTES := by
    apply (Slice.eq_iff _ _).2
    rw [bytes]
    have i : (16#usize).val = 16 := by scalar_tac
    have j : (0#usize).val = 0 := by scalar_tac
    rw [i, j]
    unfold zeroWireBody VERSION_BYTES
    rfl
  simp [found, next_eq, part_eq]

private theorem read_count :
    take_field zeroWireBody 17#usize 10#u8 = .ok (some zeroDigit, 19#usize) := by
  have before (j : Nat) (first : (17#usize).val ≤ j) (last : j < (18#usize).val) :
      zeroWireBody.val[j]? ≠ some 10#u8 := by
    have i : j = 17 := by scalar_tac
    subst j
    unfold zeroWireBody VERSION_BYTES
    change some 48#u8 ≠ _
    decide
  have end_of_input : ¬ (18#usize).val < zeroWireBody.length := by rw [zero_body_length]; scalar_tac
  apply spec_to_ok
  apply spec_mono (field_at zeroWireBody 10#u8 17#usize 18#usize
    (by scalar_tac) (by rw [zero_body_length]; scalar_tac)
    (by rw [zero_body_length]; scalar_tac) before (by omega))
  rintro ⟨optionPart, next⟩ ⟨advanced, part, found, bytes⟩
  dsimp only at advanced found
  have next_eq : next = 19#usize := by scalar_tac
  have part_eq : part = zeroDigit := by
    apply (Slice.eq_iff _ _).2
    rw [bytes]
    have i : (17#usize).val = 17 := by scalar_tac
    have j : (18#usize).val = 18 := by scalar_tac
    rw [i, j]
    unfold zeroWireBody VERSION_BYTES zeroDigit
    rfl
  simp [found, next_eq, part_eq]

private theorem parse_zero_header :
    parse_wire_header zeroWireBody = .ok (.Ok (19#usize, 0#usize)) := by
  have count_limit : 0#i128 ≤ UScalar.hcast .I128 MAX_TERMS := by
    have cast_eq : UScalar.hcast .I128 MAX_TERMS = 4096#i128 := by
      apply (IScalar.eq_equiv _ _).2
      simp [MAX_TERMS]
    rw [cast_eq]
    decide
  have count_cast : IScalar.hcast .Usize 0#i128 = 0#usize := by
    apply (UScalar.eq_equiv _ _).2
    simp [IScalar.hcast_val_eq]
  simp [parse_wire_header, read_version, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, same_bytes_reflexive, read_count,
    lift, decimal_reads_zero _ count_limit, count_cast]

/-- The canonical zero wire as the extracted Rust decoder receives it. -/
def zeroWireBytes : Slice U8 :=
  .from (zeroWireBody.val ++ [10#u8]) (by
    simp [zero_body_length]
    scalar_tac)

private theorem zero_wire_length : zeroWireBytes.length = 19 := by
  simp [zeroWireBytes, zero_body_length]

private theorem wire_limit : MAX_WIRE_BYTES = .ok 262144#usize := by
  unfold MAX_WIRE_BYTES
  apply spec_to_ok
  apply spec_mono (Usize.mul_spec (by scalar_tac))
  intro x product
  scalar_tac

private theorem wire_without_last : (Slice.len zeroWireBytes - 1#usize : Result Usize) =
    .ok 18#usize := by
  have size : (Slice.len zeroWireBytes).val = 19 := by simp [zero_wire_length]
  apply spec_to_ok
  apply spec_mono (Usize.sub_spec (by scalar_tac))
  intro x difference
  scalar_tac

private theorem wire_ending : zeroWireBytes.index_usize 18#usize = .ok 10#u8 := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  have i : (18#usize).val = 18 := by scalar_tac
  rw [i]
  unfold zeroWireBytes zeroWireBody VERSION_BYTES
  rfl

private theorem trim_wire :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 18#usize }
      zeroWireBytes = .ok zeroWireBody := by
  have fits : (18#usize).val ≤ zeroWireBytes.length := by rw [zero_wire_length]; scalar_tac
  apply spec_to_ok
  apply spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := 18#usize } zeroWireBytes fits)
  intro truncated shape
  apply (Slice.eq_iff _ _).2
  rw [shape.1]
  have i : (18#usize).val = 18 := by scalar_tac
  rw [i]
  unfold zeroWireBytes zeroWireBody VERSION_BYTES
  rfl

/-- The extracted production Rust decoder accepts the canonical zero wire. -/
theorem extracted_decodes_zero_wire :
    decode_wire zeroWireBytes = .ok (.Ok (alloc.vec.Vec.new Term)) := by
  have completed : zeroWireBody.length < (19#usize).val := by rw [zero_body_length]; scalar_tac
  simp [decode_wire, wire_limit, zero_wire_length, wire_without_last, wire_ending,
    trim_wire, parse_zero_header, core.result.Result.Insts.CoreOpsTry.branch,
    empty_count _ _ completed]

/-- The byte slice in the Rust decoder theorem is the canonical UTF-8 zero wire. -/
theorem zero_wire_bytes_agree :
    zeroWireBytes.val.map (fun byte => (byte : U8).val) =
      ("rinfty-sparse-v1\n0\n" : String).toUTF8.data.toList.map UInt8.toNat := by
  unfold zeroWireBytes zeroWireBody VERSION_BYTES
  rfl

#print axioms extracted_decodes_zero_wire
#print axioms zero_wire_bytes_agree
