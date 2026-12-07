import QleisliKernel.RInfScalar

/-! Candidate wide phase transport built on the legacy scalar coordinate types.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.RInfScalar.WideWire

private def version := "rinfty-sparse-v1"
private def maxBytes := 256 * 1024

/-- Canonical sparse terms for transport with arbitrary-precision phase numerators. -/
structure WideScalar where
  private mk ::
  terms : List Term
  deriving BEq, Repr

def ofWord (scalar : Scalar) : WideScalar := ⟨scalar.terms⟩

-- Divide large numerators by 10^18 per step and retain the zeroes in each low block.
private def appendPadded : Nat → Nat → List Char → List Char
  | 0, _, tail => tail
  | width + 1, value, tail =>
    appendPadded width (value / 10) ((value % 10).digitChar :: tail)

private theorem appendPadded_eq (width front value : Nat) (tail : List Char)
    (positive : 0 < front) (within : value < 10 ^ width) :
    Nat.toDigits 10 (10 ^ width * front + value) ++ tail =
      Nat.toDigits 10 front ++ appendPadded width value tail := by
  induction width generalizing value tail with
  | zero =>
    have empty : value = 0 := by simpa using within
    simp [empty, appendPadded]
  | succ width ih =>
    let next := 10 ^ width * front + value / 10
    have euclidean : 10 * next + value % 10 = 10 ^ (width + 1) * front + value := by
      simp only [next, Nat.mul_add, Nat.pow_succ, Nat.add_assoc]
      rw [Nat.div_add_mod value 10]
      congr 1
      ac_rfl
    have np : 0 < next := Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (by decide)) positive) _
    have digit : value % 10 < 10 := Nat.mod_lt _ (by decide)
    have quotient : value / 10 < 10 ^ width :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using within)
    rw [← euclidean, ← Nat.toDigits_append_toDigits (by decide) np digit,
      Nat.toDigits_of_lt_base digit, List.append_assoc]
    exact ih _ _ quotient

private def chunkBase := 10 ^ 18

private def chunkDigits : Nat → Nat → List Char → List Char
  | 0, n, tail => Nat.toDigits 10 n ++ tail
  | fuel + 1, n, tail =>
    if n < chunkBase then Nat.toDigits 10 n ++ tail
    else chunkDigits fuel (n / chunkBase) (appendPadded 18 (n % chunkBase) tail)

private theorem chunkDigits_eq (fuel n : Nat) (tail : List Char) :
    chunkDigits fuel n tail = Nat.toDigits 10 n ++ tail := by
  induction fuel generalizing n tail with
  | zero => rfl
  | succ fuel ih =>
    unfold chunkDigits
    split
    · rfl
    · rename_i large
      have qpos : 0 < n / chunkBase := Nat.div_pos (Nat.le_of_not_gt large) (by decide)
      have rbound : n % chunkBase < chunkBase := Nat.mod_lt _ (by decide)
      rw [ih, ← appendPadded_eq 18 (n / chunkBase) (n % chunkBase) tail qpos rbound]
      change Nat.toDigits 10 (chunkBase * (n / chunkBase) + n % chunkBase) ++ tail = _
      rw [Nat.div_add_mod]

private def fastDecimal (n : Nat) : String :=
  if n < 2 ^ 64 then toString n else String.ofList (chunkDigits (n.log2 + 1) n [])

private theorem fastDecimal_eq (n : Nat) : fastDecimal n = toString n := by
  unfold fastDecimal
  split
  · rfl
  · rw [chunkDigits_eq, List.append_nil, Nat.toString_eq_ofList_toDigits]

private def rowFields (term : Term) : List String :=
  [fastDecimal term.phase.numerator, toString term.phase.exponent,
    toString term.coefficient.numerator, toString term.coefficient.exponent]

private def renderRow (term : Term) : String := String.intercalate " " (rowFields term)

private def encodeText (scalar : WideScalar) : String :=
  String.join ((version :: toString scalar.terms.length :: scalar.terms.map renderRow).map (· ++ "\n"))

def encodeWideBytes (scalar : WideScalar) : ByteArray := (encodeText scalar).toUTF8

/-- Widening storage preserves the exact canonical writer output for every word value. -/
theorem encodeWideBytes_of_word (scalar : Scalar) : encodeWideBytes (ofWord scalar) = encodeBytes scalar := by
  have printed : renderRow = fun term => String.intercalate " "
      [toString term.phase.numerator, toString term.phase.exponent,
        toString term.coefficient.numerator, toString term.coefficient.exponent] := by
    funext term
    simp only [renderRow, rowFields, fastDecimal_eq]
  rw [encodeWideBytes, encodeText, printed]
  rfl

private def fields (text : String) (separator : Char) : List String :=
  (text.split separator).toList.map String.Slice.copy

-- Fold each small block before multiplying the accumulated wide integer.
private def accumulateDigits : Nat → List Char → Nat → Nat
  | 0, digits, value => Nat.ofDigitChars 10 digits value
  | _ + 1, [], value => value
  | fuel + 1, first :: rest, value =>
    let digits := first :: rest
    let block := digits.take 18
    accumulateDigits fuel (digits.drop 18) (10 ^ block.length * value + Nat.ofDigitChars 10 block 0)

private theorem accumulateDigits_eq (fuel : Nat) (digits : List Char) (value : Nat) :
    accumulateDigits fuel digits value = Nat.ofDigitChars 10 digits value := by
  induction fuel generalizing digits value with
  | zero => rfl
  | succ fuel ih =>
    cases digits with
    | nil => rfl
    | cons first rest =>
      simp only [accumulateDigits, ih]
      rw [← Nat.ofDigitChars_eq_ofDigitChars_zero, ← Nat.ofDigitChars_append, List.take_append_drop]

private def readDigits (size : Nat) (digits : List Char) : Nat :=
  if size ≤ 20 then Nat.ofDigitChars 10 digits 0 else accumulateDigits ((size + 17) / 18) digits 0

private theorem readDigits_eq (size : Nat) (digits : List Char) : readDigits size digits = Nat.ofDigitChars 10 digits 0 := by
  simp [readDigits, accumulateDigits_eq]

private def readNatural (limit : Option Nat) (field : String) : Except Error Nat :=
  let digits := field.toList
  if field.isEmpty || !digits.all Char.isDigit || (field.startsWith "0" && field != "0") then .error .invalidWire
  else if limit.any (· < field.utf8ByteSize) then .error .capacity
  else .ok (readDigits field.utf8ByteSize digits)

private def readSigned (field : String) : Except Error Int := do
  if field.startsWith "-" then
    let magnitude ← readNatural (some 20) (field.drop 1).toString
    if magnitude = 0 then throw .invalidWire
    return -Int.ofNat magnitude
  return Int.ofNat (← readNatural (some 20) field)

private def readRow (line : String) : Except Error Term := do
  let [phaseNum, phaseExp, coeffNum, coeffExp] := fields line ' ' | throw .invalidWire
  return ⟨⟨← readNatural none phaseNum, ← readNatural (some 20) phaseExp⟩,
    ⟨← readSigned coeffNum, ← readNatural (some 20) coeffExp⟩⟩

private def readRows (text : String) : Except Error (List Term) := do
  if !text.endsWith '\n' then throw .invalidWire
  let header :: countField :: rows := fields (text.dropEnd 1).toString '\n' | throw .invalidWire
  if header != version then throw .invalidWire
  let count ← readNatural (some 20) countField
  if count > maxTerms then throw .capacity
  if count != rows.length then throw .invalidWire
  rows.mapM readRow

private def exceedsCapacity (term : Term) : Bool :=
  max term.phase.exponent term.coefficient.exponent > maxExponent ||
    term.coefficient.numerator < -((2 : Int) ^ 63) || (2 : Int) ^ 63 ≤ term.coefficient.numerator

private def strictlyIncreasing : List Term → Bool
  | [] | [_] => true
  | first :: second :: rest =>
    phaseOrder first.phase second.phase == .lt && strictlyIncreasing (second :: rest)

private def canonicalTerms (terms : List Term) : Bool :=
  terms.all (fun term => term.phase.valid && term.coefficient.valid) && strictlyIncreasing terms

private def accept (wire : ByteArray) (terms : List Term) : Except Error WideScalar :=
  if terms.any exceedsCapacity then .error .capacity
  else if !canonicalTerms terms then .error .invalidWire
  else
    let scalar : WideScalar := ⟨terms⟩
    if encodeWideBytes scalar = wire then .ok scalar else .error .invalidWire

/-- Read candidate wide phase bytes within the existing byte, term, exponent and coefficient bounds. -/
def decodeWideBytes (wire : ByteArray) : Except Error WideScalar :=
  if wire.size > maxBytes then .error .capacity
  else match String.fromUTF8? wire with
    | some text => (readRows text).bind (accept wire)
    | none => .error .invalidWire

private theorem phaseOrder_trans (first middle last : Phase)
    (left : phaseOrder first middle = .lt) (right : phaseOrder middle last = .lt) :
    phaseOrder first last = .lt := by
  let level := max first.exponent (max middle.exponent last.exponent)
  have firstFits : first.exponent ≤ level + 1 := by dsimp [level]; omega
  have middleFits : middle.exponent ≤ level + 1 := by dsimp [level]; omega
  have lastFits : last.exponent ≤ level + 1 := by dsimp [level]; omega
  rw [phaseOrder_numeratorAtLevel _ _ level firstFits middleFits] at left
  rw [phaseOrder_numeratorAtLevel _ _ level middleFits lastFits] at right
  rw [phaseOrder_numeratorAtLevel _ _ level firstFits lastFits]
  exact Nat.compare_eq_lt.mpr (Nat.lt_trans (Nat.compare_eq_lt.mp left) (Nat.compare_eq_lt.mp right))

private theorem strictlyIncreasing_iff (terms : List Term) :
    strictlyIncreasing terms = true ↔ terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt) := by
  induction terms with
  | nil => simp [strictlyIncreasing]
  | cons first remaining ih =>
    cases remaining with
    | nil => simp [strictlyIncreasing]
    | cons second rest =>
      simp only [strictlyIncreasing, Bool.and_eq_true, beq_iff_eq, ih]
      constructor
      · rintro ⟨adjacent, tail⟩
        refine List.pairwise_cons.mpr ⟨?_, tail⟩
        intro later found
        rcases List.mem_cons.mp found with rfl | member
        · exact adjacent
        · exact phaseOrder_trans first.phase second.phase later.phase adjacent
            (List.rel_of_pairwise_cons tail member)
      · intro ordered
        obtain ⟨before, tail⟩ := List.pairwise_cons.mp ordered
        exact ⟨before second (by simp), tail⟩

private theorem accept_sound (wire : ByteArray) (terms : List Term) (scalar : WideScalar)
    (accepted : accept wire terms = .ok scalar) :
    encodeWideBytes scalar = wire ∧ canonicalTerms scalar.terms = true := by
  unfold accept at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · rename_i canonical
      dsimp only at accepted
      split at accepted
      · rename_i same
        cases accepted
        exact ⟨same, by simpa using canonical⟩
      · cases accepted

/-- An accepted wide message is the exact byte rendering of a canonical sparse value. -/
theorem decodeWideBytes_sound (wire : ByteArray) (scalar : WideScalar)
    (decoded : decodeWideBytes wire = .ok scalar) : encodeWideBytes scalar = wire ∧
      (∀ term ∈ scalar.terms, term.phase.valid = true ∧ term.coefficient.valid = true) ∧
      scalar.terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt) := by
  unfold decodeWideBytes at decoded
  split at decoded
  · cases decoded
  · split at decoded
    · rename_i text _
      cases read : readRows text with
      | error failure => simp [read, Except.bind] at decoded
      | ok terms =>
        simp only [read, Except.bind] at decoded
        obtain ⟨bytes, canonical⟩ := accept_sound wire terms scalar decoded
        simp only [canonicalTerms, Bool.and_eq_true] at canonical
        refine ⟨bytes, ?_, (strictlyIncreasing_iff scalar.terms).mp canonical.2⟩
        intro term member
        simpa [Bool.and_eq_true] using List.all_eq_true.mp canonical.1 term member
    · cases decoded

private theorem readNatural_rendered (limit : Option Nat) (n : Nat)
    (fits : limit.any (· < (toString n).utf8ByteSize) = false) : readNatural limit (toString n) = .ok n := by
  have canonical := WireDecimal.print_is_canonical_decimal n
  have validDigits := (WireDecimal.field_is_canonical_decimal (toString n)).mpr canonical
  have digits : Nat.ofDigitChars 10 (toString n).toList 0 = n := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.ofDigitChars_ten_toDigits]
  simp only [readNatural, validDigits, fits, Bool.false_eq_true, ite_false, readDigits_eq, digits]

private theorem readWord_rendered (n : Nat) (fits : n < 2 ^ 64) :
    readNatural (some 20) (toString n) = .ok n := by
  apply readNatural_rendered
  change decide (20 < (toString n).utf8ByteSize) = false
  exact decide_eq_false_iff_not.mpr (Nat.not_lt_of_ge (WireDecimal.print_decimal_capacity n fits))

private theorem unsigned_excludes (n : Nat) (c : Char) (notDigit : c.isDigit = false) :
    c ∉ (toString n).toList := by
  intro member
  have bad := (WireDecimal.print_is_canonical_decimal n).valid c member
  rw [notDigit] at bad
  contradiction

private theorem signed_excludes (n : Int) (c : Char) (notDigit : c.isDigit = false) (notSign : c ≠ '-') :
    c ∉ (toString n).toList := by
  cases n with
  | ofNat magnitude => exact unsigned_excludes magnitude c notDigit
  | negSucc smaller =>
    change c ∉ ("-" ++ toString (smaller + 1)).toList
    simp only [String.toList_append, List.mem_append]
    exact fun found => found.elim (fun sign => notSign (List.mem_singleton.mp sign))
      (unsigned_excludes _ c notDigit)

private theorem signed_rendered (n : Int) (fits : n.natAbs < 2 ^ 64) : readSigned (toString n) = .ok n := by
  cases n with
  | ofNat magnitude =>
    have noSign : (toString magnitude).startsWith "-" = false := by
      apply Bool.eq_false_iff.mpr
      intro present
      obtain ⟨rest, shape⟩ := List.head?_eq_some_iff.mp
        ((WireDecimal.startsWith_singleton_iff_head (toString magnitude) '-').mp present)
      exact unsigned_excludes magnitude '-' (by decide) (by rw [shape]; simp)
    change readSigned (toString magnitude) = .ok (Int.ofNat magnitude)
    have read := readWord_rendered magnitude fits
    simp only [readSigned, noSign, Bool.false_eq_true, ite_false, read, bind, pure, Except.bind, Except.pure]
  | negSucc smaller =>
    let magnitude := smaller + 1
    let text := String.singleton '-' ++ toString magnitude
    have sign : text.startsWith "-" = true := by
      apply (WireDecimal.startsWith_singleton_iff_head text '-').mpr
      simp [text, String.toList_append]
    have suffix : (text.drop 1).toString = toString magnitude := by
      apply String.toList_inj.mp
      have dropped := String.toList_copy_drop (s := text) (n := 1)
      change (text.drop 1).toString.toList = text.toList.drop 1 at dropped
      rw [dropped]
      simp [text, String.toList_append]
    have read := readWord_rendered magnitude fits
    have nz : magnitude ≠ 0 := by simp [magnitude]
    change readSigned text = .ok (Int.negSucc smaller)
    simp only [readSigned, sign, ite_true, suffix, read, bind, Except.bind, nz, ite_false, pure, Except.pure] <;> rfl

private theorem split_joined (parts : List String) (separator : Char) (nonempty : parts ≠ [])
    (safe : ∀ part ∈ parts, separator ∉ part.toList) :
    fields (String.intercalate (String.singleton separator) parts) separator = parts := by
  simp only [fields, String.toList_split_intercalate safe, nonempty, ite_false]

private theorem rowFields_exclude (term : Term) (c : Char) (notDigit : c.isDigit = false) (notSign : c ≠ '-') :
    ∀ field ∈ rowFields term, c ∉ field.toList := by
  intro field member
  simp only [rowFields, fastDecimal_eq, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact unsigned_excludes _ c notDigit
  · exact unsigned_excludes _ c notDigit
  · exact signed_excludes _ c notDigit notSign
  · exact unsigned_excludes _ c notDigit

private theorem readRow_rendered (term : Term) (fits : exceedsCapacity term = false) :
    readRow (renderRow term) = .ok term := by
  have splitRow : fields (renderRow term) ' ' = rowFields term :=
    split_joined _ _ (by simp [rowFields]) (rowFields_exclude term ' ' (by decide) (by decide))
  have phaseNum := readNatural_rendered none term.phase.numerator rfl
  simp only [exceedsCapacity, Bool.or_eq_false_iff, decide_eq_false_iff_not] at fits
  have exponents : max term.phase.exponent term.coefficient.exponent ≤ 1000000 := Nat.le_of_not_gt fits.1.1
  have phaseBound := Nat.le_trans (Nat.le_max_left term.phase.exponent term.coefficient.exponent) exponents
  have coeffBound := Nat.le_trans (Nat.le_max_right term.phase.exponent term.coefficient.exponent) exponents
  have phaseExp := readWord_rendered term.phase.exponent (by omega)
  have coeffExp := readWord_rendered term.coefficient.exponent (by omega)
  have coeffNum := signed_rendered term.coefficient.numerator (by omega)
  cases term
  simp only [readRow, splitRow, rowFields, fastDecimal_eq, phaseNum, phaseExp, coeffExp, coeffNum, bind, Except.bind,
    pure, Except.pure]

private theorem row_excludes_newline (term : Term) : '\n' ∉ (renderRow term).toList := by
  simp only [renderRow, rowFields, fastDecimal_eq, String.intercalate_cons_cons, String.intercalate_singleton,
    String.toList_append, List.mem_append, not_or]
  have natural (n : Nat) := unsigned_excludes n '\n' (by decide)
  have signed := signed_excludes term.coefficient.numerator '\n' (by decide) (by decide)
  have space : '\n' ∉ (String.singleton ' ').toList := by decide
  exact ⟨⟨natural _, space⟩, ⟨⟨natural _, space⟩, ⟨⟨signed, space⟩, natural _⟩⟩⟩

private theorem joinedLines (first : String) (rest : List String) :
    String.join ((first :: rest).map (· ++ "\n")) =
      String.intercalate (String.singleton '\n') (first :: rest) ++ String.singleton '\n' := by
  induction rest generalizing first with
  | nil => simp
  | cons next rest ih =>
    rw [List.map_cons, String.join_cons, String.intercalate_cons_cons, ih]
    simp only [String.append_assoc]
    rfl

private theorem readRows_rendered (scalar : WideScalar) (count : scalar.terms.length ≤ maxTerms)
    (fits : ∀ term ∈ scalar.terms, exceedsCapacity term = false) : readRows (encodeText scalar) = .ok scalar.terms := by
  let lines := version :: toString scalar.terms.length :: scalar.terms.map renderRow
  let body := String.intercalate (String.singleton '\n') lines
  have encoded : encodeText scalar = body ++ String.singleton '\n' := joinedLines version _
  have ending : (encodeText scalar).endsWith '\n' = true := by
    rw [encoded]
    exact String.endsWith_char_iff_exists_append.mpr ⟨body, rfl⟩
  have dropEnd : ((body ++ String.singleton '\n').dropEnd 1).toString = body := by
    apply String.toList_inj.mp
    have dropped := String.toList_copy_dropEnd (s := body ++ String.singleton '\n') (n := 1)
    change ((body ++ String.singleton '\n').dropEnd 1).toString.toList =
      (body ++ String.singleton '\n').toList.take ((body ++ String.singleton '\n').toList.length - 1) at dropped
    rw [dropped]
    simp
  have splitBody : fields ((encodeText scalar).dropEnd 1).toString '\n' = lines := by
    rw [encoded, dropEnd]
    apply split_joined _ _ (by simp [lines])
    intro line member
    simp only [lines, List.mem_cons, List.mem_map] at member
    rcases member with rfl | rfl | ⟨term, _, rfl⟩
    · decide
    · exact unsigned_excludes scalar.terms.length '\n' (by decide)
    · exact row_excludes_newline term
  have countWord : scalar.terms.length < 2 ^ 64 := by
    have bound : scalar.terms.length ≤ 4096 := count
    omega
  have rows (terms : List Term) (within : ∀ term ∈ terms, exceedsCapacity term = false) :
      (terms.map renderRow).mapM readRow = .ok terms := by
    induction terms with
    | nil => rfl
    | cons term rest ih =>
      have head := readRow_rendered term (within term (by simp))
      have tail := ih (fun term member => within term (List.mem_cons_of_mem _ member))
      simp [List.mapM_cons, head, tail, bind, pure, Except.bind, Except.pure]
  simp only [readRows, ending, Bool.not_true, Bool.false_eq_true, ite_false, splitBody, lines,
    bne_self_eq_false, readWord_rendered scalar.terms.length countWord, Except.bind, bind,
    List.length_map, rows scalar.terms fits, Nat.not_lt_of_ge count]

/-- The exact canonical rendering in the wide profile decodes to the original terms. -/
theorem decodeWideBytes_encodeWideBytes (scalar : WideScalar) (bytes : (encodeWideBytes scalar).size ≤ 256 * 1024)
    (count : scalar.terms.length ≤ maxTerms)
    (bounds : ∀ term ∈ scalar.terms, max term.phase.exponent term.coefficient.exponent ≤ maxExponent ∧
      -((2 : Int) ^ 63) ≤ term.coefficient.numerator ∧ term.coefficient.numerator < (2 : Int) ^ 63)
    (valid : ∀ term ∈ scalar.terms, term.phase.valid = true ∧ term.coefficient.valid = true)
    (order : scalar.terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt)) :
    decodeWideBytes (encodeWideBytes scalar) = .ok scalar := by
  have fits (term : Term) (member : term ∈ scalar.terms) : exceedsCapacity term = false := by
    obtain ⟨exp, lower, upper⟩ := bounds term member
    simp only [exceedsCapacity, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨Nat.not_lt_of_ge exp, Int.not_lt_of_ge lower⟩, Int.not_le_of_gt upper⟩
  have within : scalar.terms.any exceedsCapacity = false :=
    List.any_eq_false.mpr (fun term member => by simp [fits term member])
  have canonical : canonicalTerms scalar.terms = true := by
    rw [canonicalTerms, Bool.and_eq_true, strictlyIncreasing_iff]
    exact ⟨List.all_eq_true.mpr (fun term member => by simpa [Bool.and_eq_true] using valid term member), order⟩
  have fromUTF8 (text : String) : String.fromUTF8? text.toUTF8 = some text := by
    simp only [String.toUTF8_eq_toByteArray, String.fromUTF8?]
    split
    · cases text
      rfl
    · exact False.elim (‹¬ _› text.isValidUTF8)
  have utf8 : String.fromUTF8? (encodeWideBytes scalar) = some (encodeText scalar) := fromUTF8 _
  have lim : ¬ (encodeWideBytes scalar).size > maxBytes := Nat.not_lt_of_ge bytes
  have rows := readRows_rendered scalar count fits
  cases scalar
  simp only [decodeWideBytes, lim, ite_false, utf8, rows, Except.bind, accept, within, canonical,
    Bool.not_true, Bool.false_eq_true, ite_true]

/-- Every word-profile byte message that decoded successfully preserves all terms in the wide profile. -/
theorem decodeWideBytes_of_decodeBytes (wire : ByteArray) (scalar : Scalar) (decoded : decodeBytes wire = .ok scalar) :
    decodeWideBytes wire = .ok (ofWord scalar) := by
  unfold decodeBytes at decoded
  split at decoded
  · cases decoded
  · rename_i within
    split at decoded
    · rename_i text utf8
      obtain ⟨rendered, count, canonical, valid⟩ := (decode_eq_ok_iff text scalar).mp decoded
      have exactBytes : text.toUTF8 = wire := by
        unfold String.fromUTF8? at utf8
        split at utf8
        · rw [← Option.some.inj utf8]
          rfl
        · cases utf8
      have same : encodeWideBytes (ofWord scalar) = wire := by
        rw [encodeWideBytes_of_word, encodeBytes, ← rendered, exactBytes]
      have size : (encodeWideBytes (ofWord scalar)).size ≤ 256 * 1024 := by
        rw [same]
        exact Nat.le_of_not_gt within
      rw [← same]
      refine decodeWideBytes_encodeWideBytes (ofWord scalar) size count ?_ canonical.validTerms canonical.increasing
      intro term member
      have row := valid term member
      exact ⟨row.exponents, row.coefficient⟩
    · cases decoded

#print axioms fastDecimal_eq
#print axioms readDigits_eq
#print axioms encodeWideBytes_of_word
#print axioms decodeWideBytes_sound
#print axioms decodeWideBytes_encodeWideBytes
#print axioms decodeWideBytes_of_decodeBytes

end QleisliKernel.RInfScalar.WideWire
