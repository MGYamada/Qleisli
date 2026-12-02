import DecimalReader

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP RInfScalarResearch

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

private theorem same_bytes_loop_exact (left right : Slice U8) (index : Usize)
    (equalLength : left.length = right.length) (inBounds : index.val ≤ left.length)
    (prefixEqual : left.val.take index.val = right.val.take index.val) :
    same_bytes_loop left right index ⦃ stop =>
      stop = Slice.len left ↔ left.val = right.val ⦄ := by
  unfold same_bytes_loop
  apply loop.spec_decr_nat (fun current => left.length - current.val)
    (fun current => current.val ≤ left.length ∧
      left.val.take current.val = right.val.take current.val)
  · intro current ⟨bounded, matching⟩
    unfold same_bytes_loop.body
    dsimp only
    split
    · rename_i continues
      have leftInside : current.val < left.length := by scalar_tac
      have rightInside : current.val < right.length := equalLength ▸ leftInside
      apply spec_bind (Slice.index_usize_spec left current leftInside)
      intro a leftLookup
      apply spec_bind (Slice.index_usize_spec right current rightInside)
      intro b rightLookup
      by_cases equal : a = b
      · rw [ite_eq_left equal]
        apply spec_bind (Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac))
        intro next advanced
        simp only [spec_ok]
        refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
        change next.val = current.val + 1 at advanced
        rw [advanced, List.take_succ_eq_append_getElem leftInside,
          List.take_succ_eq_append_getElem rightInside, matching, ← leftLookup, ← rightLookup, equal]
      · rw [ite_eq_right equal, spec_ok]
        have mismatch : left.val ≠ right.val := by
          intro same
          have lookup := congrArg (fun bytes : List U8 => bytes[current.val]?) same
          rw [List.getElem?_eq_getElem leftInside, List.getElem?_eq_getElem rightInside,
            ← leftLookup, ← rightLookup] at lookup
          exact equal (Option.some.inj lookup)
        have short : current ≠ Slice.len left := by scalar_tac
        exact iff_of_false short mismatch
    · rename_i stops
      simp only [spec_ok]
      have atEnd : current = Slice.len left := by scalar_tac
      have endIndex : current.val = left.length := by scalar_tac
      have same : left.val = right.val := by
        rw [endIndex, List.take_length, equalLength] at matching
        simpa using matching
      exact iff_of_true atEnd same
  · exact ⟨inBounds, prefixEqual⟩

theorem extracted_same_bytes (left right : Slice U8) :
    same_bytes left right ⦃ equal => equal = decide (left.val = right.val) ⦄ := by
  unfold same_bytes
  dsimp only
  by_cases equalLength : left.length = right.length
  · have matchingLengths : Slice.len left = Slice.len right := by scalar_tac
    simp only [matchingLengths, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have zero : (0#usize : Usize).val = 0 := by scalar_tac
    apply spec_bind (same_bytes_loop_exact left right 0#usize equalLength
      (by scalar_tac) (by simp only [zero, List.take_zero]))
    intro index complete
    simp only [spec_ok]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq, ← matchingLengths] using complete
  · have lengthMismatch : Slice.len left ≠ Slice.len right := by scalar_tac
    rw [ite_eq_left (bne_iff_ne.mpr lengthMismatch), spec_ok]
    have unequal : left.val ≠ right.val := fun equal => equalLength (congrArg List.length equal)
    simp [unequal]

private theorem same_bytes_reflexive (wire : Slice U8) :
    same_bytes wire wire = .ok true := by
  apply spec_to_ok
  simpa using extracted_same_bytes wire wire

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

def takeWireFieldModel (wire : List U8) (cursor : Nat) (separator : U8) :
    Option (List U8) × Nat :=
  if cursor ≤ wire.length then
    let stop := cursor + (wire.drop cursor).findIdx (· == separator)
    (some (wire.slice cursor stop), stop + 1)
  else (none, cursor)

/-- The extracted Rust cursor scans exactly to the first delimiter, including
an empty final field when the cursor equals the length. -/
theorem extracted_take_wire_field (wire : Slice U8) (cursor : Usize) (separator : U8)
    (room : wire.length < Usize.max) :
    take_field wire cursor separator ⦃ result =>
      (result.1.map Slice.val, result.2.val) = takeWireFieldModel wire.val cursor.val separator ⦄ := by
  unfold takeWireFieldModel
  by_cases inside : cursor.val ≤ wire.length
  · rw [ite_eq_left inside]
    let remaining := wire.val.drop cursor.val
    let relative := remaining.findIdx (· == separator)
    let stopIndex := cursor.val + relative
    have relativeFits : relative ≤ wire.length - cursor.val := by
      simpa only [remaining, List.length_drop] using
        (List.findIdx_le_length (xs := remaining) (p := (· == separator)))
    have bounded : stopIndex ≤ wire.length := by
      change cursor.val + relative ≤ wire.val.length
      change relative ≤ wire.val.length - cursor.val at relativeFits
      change cursor.val ≤ wire.val.length at inside
      omega
    have space : stopIndex < 2 ^ UScalarTy.Usize.numBits := by
      apply Nat.lt_of_le_of_lt bounded
      simpa only [Slice.len_val] using (Slice.len wire).hmax
    let stop : Usize := UScalar.ofNatCore stopIndex space
    have exactStop : stop.val = stopIndex := rfl
    have ordered : cursor.val ≤ stop.val := by rw [exactStop]; exact Nat.le_add_right _ _
    have before (index : Nat) (starts : cursor.val ≤ index) (earlier : index < stop.val) :
        wire.val[index]? ≠ some separator := by
      have relativeEarlier : index - cursor.val < relative := by rw [exactStop] at earlier; dsimp [stopIndex] at earlier; omega
      have inTail : index - cursor.val < remaining.length :=
        Nat.lt_of_lt_of_le relativeEarlier List.findIdx_le_length
      have notDelimiter := List.not_of_lt_findIdx (p := (· == separator)) relativeEarlier
      intro found
      have inRemaining : remaining[index - cursor.val]? = some separator := by
        simpa only [remaining, List.getElem?_drop, Nat.add_sub_of_le starts] using found
      rw [List.getElem?_eq_getElem inTail] at inRemaining
      rw [Option.some.inj inRemaining, beq_self_eq_true] at notDelimiter
      contradiction
    have atStop (within : stop.val < wire.length) : wire.val[stop.val]? = some separator := by
      have inTail : relative < remaining.length := by
        have beforeEnd : cursor.val + relative < wire.val.length := within
        simp only [remaining, List.length_drop]
        omega
      have isDelimiter := List.findIdx_getElem (p := (· == separator)) (w := inTail)
      have found : remaining[relative]? = some separator := by
        rw [List.getElem?_eq_getElem inTail, beq_iff_eq.mp isDelimiter]
      rw [exactStop]
      change wire.val[cursor.val + relative]? = some separator
      simpa only [remaining, List.getElem?_drop] using found
    apply spec_mono (field_at wire separator cursor stop ordered bounded room before atStop)
    rintro ⟨field, next⟩ ⟨advanced, captured, found, sliced⟩
    change field = some captured at found
    change next.val = stop.val + 1 at advanced
    simp only [found, Option.map_some, advanced, sliced, exactStop, stopIndex, relative, remaining]
  · rw [ite_eq_right inside]
    unfold take_field
    dsimp only
    have outside : cursor > Slice.len wire := by scalar_tac
    rw [ite_eq_left outside, spec_ok]
    rfl

abbrev WireHeaderAnswer := core.result.Result (Usize × Usize) ScalarError

def mappedWireHeader : WireHeaderAnswer → Except ScalarError (Nat × Nat)
  | .Ok (cursor, count) => .ok (cursor.val, count.val)
  | .Err error => .error error

private def readWireCountModel (wire : List U8) (cursor : Nat) :
    Except ScalarError (Nat × Nat) :=
  let (field, next) := takeWireFieldModel wire cursor 10#u8
  (rustDecimalModel field 0 4096).map (fun count => (next, count.toNat))

def wireHeaderModel (wire : List U8) : Except ScalarError (Nat × Nat) :=
  let (version, next) := takeWireFieldModel wire 0 10#u8
  if version = some VERSION_BYTES.val then readWireCountModel wire next
  else .error .InvalidWire

private def readWireCount (wire : Slice U8) (cursor : Usize) : Result WireHeaderAnswer := do
  let (field, next) ← take_field wire cursor 10#u8
  let maximum ← lift (UScalar.hcast .I128 MAX_TERMS)
  let result ← decimal field 0#i128 maximum
  let branch ← core.result.Result.Insts.CoreOpsTry.branch result
  match branch with
  | core.ops.control_flow.ControlFlow.Continue value =>
    let count ← lift (IScalar.hcast .Usize value)
    .ok (.Ok (next, count))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Usize × Usize) (core.convert.FromSame ScalarError) residual

private theorem readWireCount_spec (wire : Slice U8) (cursor : Usize)
    (room : wire.length < Usize.max) :
    readWireCount wire cursor ⦃ result =>
      mappedWireHeader result = readWireCountModel wire.val cursor.val ⦄ := by
  unfold readWireCount readWireCountModel
  apply spec_bind (extracted_take_wire_field wire cursor 10#u8 room)
  rintro ⟨field, next⟩ captured
  change (field.map Slice.val, next.val) = takeWireFieldModel wire.val cursor.val 10#u8 at captured
  rw [← captured]
  dsimp only
  have termLimit : MAX_TERMS.val = 4096 := by unfold MAX_TERMS; rfl
  apply spec_bind (UScalar.hcast_inBounds_spec .I128 MAX_TERMS (by
    rw [termLimit, IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    decide))
  intro maximum castMaximum
  have maximumValue : maximum.val = 4096 := by rw [castMaximum, termLimit]; rfl
  apply spec_bind (extracted_decimal_matches_model field 0#i128 maximum)
  intro fieldResult parsed
  have zero : (0#i128 : I128).val = 0 := by scalar_tac
  rw [zero, maximumValue] at parsed
  cases fieldResult with
  | Err error =>
    have refused : rustDecimalModel (field.map Slice.val) 0 4096 = .error error := parsed.symm
    simp [refused, spec_ok, mappedWireHeader, Except.map, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    have accepted : rustDecimalModel (field.map Slice.val) 0 4096 = .ok value.val := parsed.symm
    obtain ⟨nonnegative, bounded⟩ := rustDecimalModel_inRange accepted
    apply spec_bind (IScalar.hcast_inBounds_spec .Usize value (by
      have fits : 4096 ≤ UScalar.max .Usize := by scalar_tac
      constructor <;> omega))
    intro count exactCount
    have countValue : count.val = value.val.toNat := by omega
    simp [accepted, spec_ok, mappedWireHeader, Except.map, countValue]

/-- Every header follows the version, decimal count and cursor model,
including malformed headers and counts outside the support limit. -/
theorem extracted_parse_wire_header (wire : Slice U8) (room : wire.length < Usize.max) :
    parse_wire_header wire ⦃ result => mappedWireHeader result = wireHeaderModel wire.val ⦄ := by
  unfold parse_wire_header wireHeaderModel
  apply spec_bind (extracted_take_wire_field wire 0#usize 10#u8 room)
  rintro ⟨version, next⟩ captured
  change (version.map Slice.val, next.val) = takeWireFieldModel wire.val (0#usize : Usize).val 10#u8 at captured
  have zero : (0#usize : Usize).val = 0 := by scalar_tac
  rw [zero] at captured
  rw [← captured]
  cases version with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok, mappedWireHeader]
  | some version =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    change (do
      let flag ← same_bytes version VERSION_BYTES
      if flag then readWireCount wire next else Result.ok (core.result.Result.Err ScalarError.InvalidWire)) ⦃ result =>
      mappedWireHeader result = if version.val = VERSION_BYTES.val
        then readWireCountModel wire.val next.val else .error .InvalidWire ⦄
    apply spec_bind (extracted_same_bytes version VERSION_BYTES)
    intro flag exactMatch
    rw [exactMatch]
    by_cases matchesVersion : version.val = VERSION_BYTES.val
    · simpa [matchesVersion] using readWireCount_spec wire next room
    · simp [matchesVersion, spec_ok, mappedWireHeader]

private def zeroDigit : Slice U8 := .from [48#u8] (by scalar_tac)

private theorem decimal_reads_zero (maximum : I128) (nonnegative : 0#i128 ≤ maximum) :
    decimal (some zeroDigit) 0#i128 maximum = .ok (.Ok 0#i128) :=
  extracted_decimal_zero zeroDigit rfl maximum (by scalar_tac)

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

private abbrev WireAnswer := core.result.Result SparseScalar ScalarError

def wireBodyModel (wire : List U8) : Except ScalarError (List U8) :=
  if 262144 < wire.length then .error .Capacity
  else if wire.getLast? = some 10#u8 then .ok wire.dropLast
  else .error .InvalidWire

def decodeRustBody (wire : Slice U8) : Result WireAnswer := do
  let header ← parse_wire_header wire
  let branch ← core.result.Result.Insts.CoreOpsTry.branch header
  match branch with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (cursor, count) := val
    decode_terms wire cursor count
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      SparseScalar (core.convert.FromSame ScalarError) residual

/-- Framing validates the wire capacity and exact final LF before any
header or term is read. A valid body is passed to the decoder unchanged. -/
theorem extracted_decode_wire_framing (wire : Slice U8) (post : WireAnswer → Prop)
    (refuse : ∀ error, wireBodyModel wire.val = .error error → post (.Err error))
    (read : ∀ body : Slice U8, wireBodyModel wire.val = .ok body.val → decodeRustBody body ⦃ post ⦄) :
    decode_wire wire ⦃ post ⦄ := by
  unfold decode_wire
  dsimp only
  rw [wire_limit, Std.bind_ok]
  by_cases large : 262144 < wire.val.length
  · have exceeds : (262144#usize : Usize) < Slice.len wire := by scalar_tac
    rw [ite_eq_left exceeds, spec_ok]
    exact refuse .Capacity (by simp [wireBodyModel, large])
  · have within : ¬ (262144#usize : Usize) < Slice.len wire := by scalar_tac
    rw [ite_eq_right within]
    simp only [core.slice.Slice.is_empty, Std.bind_ok, decide_eq_true_eq]
    by_cases empty : wire.val = []
    · have noBytes : wire.length = 0 := by simp [empty]
      rw [ite_eq_left noBytes, spec_ok]
      exact refuse .InvalidWire (by simp [wireBodyModel, empty])
    · have positive : 0 < wire.val.length := List.length_pos_iff.mpr empty
      have nonempty : wire.length ≠ 0 := by scalar_tac
      rw [ite_eq_right nonempty]
      have lastBound : wire.val.length - 1 < wire.val.length := by omega
      let last : Usize := UScalar.ofNatCore (wire.val.length - 1)
        (Nat.lt_trans lastBound (by simpa only [Slice.len_val] using (Slice.len wire).hmax))
      have lastVal : last.val = wire.val.length - 1 := rfl
      have inside : last.val < wire.length := lastBound
      have subtracts : (Slice.len wire - 1#usize : Result Usize) = .ok last := by
        apply spec_to_ok
        apply spec_mono (Usize.sub_spec (x := Slice.len wire) (y := 1#usize) (by scalar_tac))
        intro index exactIndex
        apply (UScalar.eq_equiv _ _).mpr
        rw [lastVal, exactIndex.1, Slice.len_val]
        rfl
      simp only [subtracts, Std.bind_ok]
      apply spec_bind (Slice.index_usize_spec wire last inside)
      intro byte lookup
      have finalByte : wire.val.getLast? = some byte := by
        rw [List.getLast?_eq_getElem?, ← lastVal, List.getElem?_eq_getElem inside, ← lookup]
      by_cases lf : byte = 10#u8
      · rw [ite_eq_right (fun test => (bne_iff_ne.mp test) lf)]
        simp only [core.slice.index.Slice.index]
        apply spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          { «end» := last } wire (by scalar_tac))
        intro body truncated
        change decodeRustBody body ⦃ post ⦄
        have cut : body.val = wire.val.dropLast := by
          rw [truncated.1, List.slice_zero_j, lastVal, List.dropLast_eq_take]
        exact read body (by simp [wireBodyModel, large, finalByte, lf, cut])
      · rw [ite_eq_left (bne_iff_ne.mpr lf), spec_ok]
        exact refuse .InvalidWire (by simp [wireBodyModel, large, finalByte, lf])

def wirePrefixModel (wire : List U8) : Except ScalarError (List U8 × Nat × Nat) :=
  (wireBodyModel wire).bind fun body => (wireHeaderModel body).map (Prod.mk body)

private theorem wire_body_room (wire body : Slice U8)
    (accepted : wireBodyModel wire.val = .ok body.val) : body.length < Usize.max := by
  have platformRoom : 262144 < Usize.max := by scalar_tac
  unfold wireBodyModel at accepted
  split at accepted
  · cases accepted
  · rename_i bounded
    split at accepted
    · have bytes := Except.ok.inj accepted
      change body.val.length < Usize.max
      rw [← bytes, List.length_dropLast]
      omega
    · cases accepted

/-- The extracted decoder reaches the payload with exactly the modeled
body, cursor and count, or returns the modeled framing/header refusal. -/
theorem extracted_decode_wire_prefix (wire : Slice U8) (post : WireAnswer → Prop)
    (onError : ∀ error, wirePrefixModel wire.val = .error error → post (.Err error))
    (onTerms : ∀ (body : Slice U8) (cursor count : Usize),
      wirePrefixModel wire.val = .ok (body.val, cursor.val, count.val) →
      body.length < Usize.max → decode_terms body cursor count ⦃ post ⦄) :
    decode_wire wire ⦃ post ⦄ := by
  apply extracted_decode_wire_framing wire post
  · intro error refused
    exact onError error (by simp [wirePrefixModel, refused, Except.bind])
  · intro body framed
    unfold decodeRustBody
    have room := wire_body_room wire body framed
    apply spec_bind (extracted_parse_wire_header body room)
    intro header parsed
    cases header with
    | Err error =>
      change Except.error error = wireHeaderModel body.val at parsed
      have refused : wirePrefixModel wire.val = .error error := by
        simp [wirePrefixModel, framed, ← parsed, Except.bind, Except.map]
      simpa [core.result.Result.Insts.CoreOpsTry.branch, spec_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using onError error refused
    | Ok header =>
      rcases header with ⟨cursor, count⟩
      change Except.ok (cursor.val, count.val) = wireHeaderModel body.val at parsed
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      exact onTerms body cursor count (by simp [wirePrefixModel, framed, ← parsed, Except.bind, Except.map]) room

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

#print axioms extracted_same_bytes
#print axioms extracted_take_wire_field
#print axioms extracted_parse_wire_header
#print axioms extracted_decode_wire_prefix
#print axioms extracted_decodes_zero_wire
#print axioms zero_wire_bytes_agree
