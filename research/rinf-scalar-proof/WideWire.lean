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

theorem WideScalar.eq_of_terms_eq {left right : WideScalar} (same : left.terms = right.terms) :
    left = right := by
  cases left
  cases right
  cases same
  rfl

-- Divide large numerators by 10^18 per step and retain the zeroes in each low block.
private def appendDigit (next : Nat → List Char → List Char) (value : Nat)
    (tail : List Char) : List Char :=
  next (value / 10) ((value % 10).digitChar :: tail)

private def appendPadded (width : Nat) : Nat → List Char → List Char :=
  Nat.repeat appendDigit width (fun _ tail => tail)

private theorem appendPadded_eq (width front value : Nat) (tail : List Char)
    (positive : 0 < front) (within : value < 10 ^ width) :
    Nat.toDigits 10 (10 ^ width * front + value) ++ tail =
      Nat.toDigits 10 front ++ appendPadded width value tail := by
  induction width generalizing value tail with
  | zero =>
    have empty : value = 0 := by simpa using within
    simp [empty, appendPadded, Nat.repeat]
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

private def chunkStep (state : Nat × List Char) : Nat × List Char :=
  let (n, tail) := state
  if n < chunkBase then state
  else (n / chunkBase, appendPadded 18 (n % chunkBase) tail)

private def finishChunks (state : Nat × List Char) : List Char :=
  Nat.toDigits 10 state.1 ++ state.2

private theorem chunkStep_eq (state : Nat × List Char) :
    finishChunks (chunkStep state) = finishChunks state := by
  obtain ⟨n, tail⟩ := state
  change finishChunks (if n < chunkBase then (n, tail)
    else (n / chunkBase, appendPadded 18 (n % chunkBase) tail)) = finishChunks (n, tail)
  split
  · rfl
  · rename_i large
    have qpos : 0 < n / chunkBase := Nat.div_pos (Nat.le_of_not_gt large) (by decide)
    have rbound : n % chunkBase < chunkBase := Nat.mod_lt _ (by decide)
    simp only [finishChunks]
    rw [← appendPadded_eq 18 (n / chunkBase) (n % chunkBase) tail qpos rbound]
    change Nat.toDigits 10 (chunkBase * (n / chunkBase) + n % chunkBase) ++ tail = _
    rw [Nat.div_add_mod]

private def chunkDigits (fuel n : Nat) (tail : List Char) : List Char :=
  finishChunks (Nat.repeat chunkStep fuel (n, tail))

private theorem chunkDigits_eq (fuel n : Nat) (tail : List Char) :
    chunkDigits fuel n tail = Nat.toDigits 10 n ++ tail := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change finishChunks (chunkStep (Nat.repeat chunkStep fuel (n, tail))) = _
    rw [chunkStep_eq]
    exact ih

private def fastDecimal (n : Nat) : String :=
  if n < 2 ^ 64 then toString n else String.ofList (chunkDigits (n.log2 / 59 + 1) n [])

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

private def rowLine (term : Term) : String := renderRow term ++ "\n"

private def boundedRow (term : Term) (next : Nat → Except Error (List String))
    (remaining : Nat) : Except Error (List String) :=
  let line := rowLine term
  if line.utf8ByteSize > remaining then .error .capacity
  else (next (remaining - line.utf8ByteSize)).map (line :: ·)

private def boundedRows (remaining : Nat) (terms : List Term) : Except Error (List String) :=
  terms.foldr boundedRow (fun _ => .ok []) remaining

private def header (scalar : WideScalar) : String := (version ++ "\n") ++ (toString scalar.terms.length ++ "\n")

/-- Encode an arithmetic result, checking the byte budget before joining the rendered lines. -/
def encodeWideBytesChecked (scalar : WideScalar) : Except Error ByteArray :=
  let start := header scalar
  if start.utf8ByteSize > maxBytes then .error .capacity
  else (boundedRows (maxBytes - start.utf8ByteSize) scalar.terms).map fun rows =>
    (start ++ String.join rows).toUTF8

private theorem boundedRows_spec (remaining : Nat) (terms : List Term) :
    boundedRows remaining terms =
      if (String.join (terms.map rowLine)).utf8ByteSize > remaining then .error .capacity
      else .ok (terms.map rowLine) := by
  induction terms generalizing remaining with
  | nil => simp [boundedRows]
  | cons term rest ih =>
    change boundedRow term (fun bytes => boundedRows bytes rest) remaining = _
    simp only [boundedRow, List.map_cons, String.join_cons, String.utf8ByteSize_append]
    by_cases head : (rowLine term).utf8ByteSize > remaining
    · have over : (rowLine term).utf8ByteSize + (String.join (rest.map rowLine)).utf8ByteSize > remaining := by omega
      simp only [head, over, ite_true]
    · simp only [head, ite_false, ih]
      by_cases tail : (String.join (rest.map rowLine)).utf8ByteSize > remaining - (rowLine term).utf8ByteSize
      · have over : (rowLine term).utf8ByteSize + (String.join (rest.map rowLine)).utf8ByteSize > remaining := by omega
        simp only [tail, over, ite_true, Except.map]
      · have fits : ¬ (rowLine term).utf8ByteSize + (String.join (rest.map rowLine)).utf8ByteSize > remaining := by omega
        simp only [tail, fits, ite_false, Except.map]

/-- The checked writer returns the ordinary canonical bytes exactly within the byte budget. -/
theorem encodeWideBytesChecked_spec (scalar : WideScalar) :
    encodeWideBytesChecked scalar = if (encodeWideBytes scalar).size > 256 * 1024 then .error .capacity
      else .ok (encodeWideBytes scalar) := by
  have framed : encodeText scalar = header scalar ++ String.join (scalar.terms.map rowLine) := by
    simp only [encodeText, header, List.map_cons, String.join_cons, String.append_assoc, List.map_map,
      Function.comp_def]
    rfl
  let start := header scalar
  let body := String.join (scalar.terms.map rowLine)
  have size : (encodeWideBytes scalar).size = start.utf8ByteSize + body.utf8ByteSize := by
    rw [encodeWideBytes, framed]
    exact String.utf8ByteSize_append
  unfold encodeWideBytesChecked
  change (if start.utf8ByteSize > maxBytes then .error .capacity else
    (boundedRows (maxBytes - start.utf8ByteSize) scalar.terms).map fun rows =>
      (start ++ String.join rows).toUTF8) = _
  rw [size]
  by_cases head : start.utf8ByteSize > maxBytes
  · have over : start.utf8ByteSize + body.utf8ByteSize > 256 * 1024 := by unfold maxBytes at head; omega
    simp only [head, over, ite_true]
  · simp only [head, ite_false, boundedRows_spec]
    by_cases tail : (String.join (scalar.terms.map rowLine)).utf8ByteSize > maxBytes - start.utf8ByteSize
    · have over : start.utf8ByteSize + body.utf8ByteSize > 256 * 1024 := by
        have bounded : body.utf8ByteSize > maxBytes - start.utf8ByteSize := tail
        unfold maxBytes at head bounded
        omega
      simp only [tail, over, ite_true, Except.map]
    · have fits : ¬ start.utf8ByteSize + body.utf8ByteSize > 256 * 1024 := by
        have bounded : ¬ body.utf8ByteSize > maxBytes - start.utf8ByteSize := tail
        unfold maxBytes at head bounded
        omega
      simp only [tail, fits, ite_false, Except.map, encodeWideBytes, framed]
      rfl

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
private def accumulateBlock (state : List Char × Nat) : List Char × Nat :=
  let (digits, value) := state
  let block := digits.take 18
  (digits.drop 18, 10 ^ block.length * value + Nat.ofDigitChars 10 block 0)

private def finishDigits (state : List Char × Nat) : Nat :=
  Nat.ofDigitChars 10 state.1 state.2

private theorem accumulateBlock_eq (state : List Char × Nat) :
    finishDigits (accumulateBlock state) = finishDigits state := by
  obtain ⟨digits, value⟩ := state
  change Nat.ofDigitChars 10 (digits.drop 18)
    (10 ^ (digits.take 18).length * value + Nat.ofDigitChars 10 (digits.take 18) 0) =
    Nat.ofDigitChars 10 digits value
  rw [← Nat.ofDigitChars_eq_ofDigitChars_zero, ← Nat.ofDigitChars_append, List.take_append_drop]

private def accumulateDigits (fuel : Nat) (digits : List Char) (value : Nat) : Nat :=
  finishDigits (Nat.repeat accumulateBlock fuel (digits, value))

private theorem accumulateDigits_eq (fuel : Nat) (digits : List Char) (value : Nat) :
    accumulateDigits fuel digits value = Nat.ofDigitChars 10 digits value := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change finishDigits (accumulateBlock (Nat.repeat accumulateBlock fuel (digits, value))) = _
    rw [accumulateBlock_eq]
    exact ih

private def readDigits (size : Nat) (digits : List Char) : Nat :=
  if size ≤ 20 then Nat.ofDigitChars 10 digits 0 else accumulateDigits ((size + 17) / 18) digits 0

private theorem readDigits_eq (size : Nat) (digits : List Char) : readDigits size digits = Nat.ofDigitChars 10 digits 0 := by
  simp [readDigits, accumulateDigits_eq]

private def readNatural (limit : Option Nat) (field : String) : Except Error Nat :=
  let digits := field.toList
  if field.isEmpty || !digits.all Char.isDigit || (field.startsWith "0" && field != "0") then .error .invalidWire
  else if limit.any (· < field.utf8ByteSize) then .error .capacity
  else .ok (readDigits field.utf8ByteSize digits)

private def readSignedWith (limit : Option Nat) (field : String) : Except Error Int := do
  if field.startsWith "-" then
    let magnitude ← readNatural limit (field.drop 1).toString
    if magnitude = 0 then throw .invalidWire
    return -Int.ofNat magnitude
  return Int.ofNat (← readNatural limit field)

private def readSigned := readSignedWith (some 20)

/-- Read the signed decimal construction input, bounding bytes before allocating the numerator. -/
def decodeSignedNumerator (text : String) : Except Error Int :=
  if text.utf8ByteSize > maxBytes then .error .capacity else readSignedWith none text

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

private def strictlyIncreasing (terms : List Term) : Bool :=
  (terms.zip terms.tail).all fun (first, second) => phaseOrder first.phase second.phase == .lt

private def canonicalTerms (terms : List Term) : Bool :=
  terms.all (fun term => term.phase.valid && term.coefficient.valid) && strictlyIncreasing terms

/-- Admit an ordered canonical term list constructed by wide scalar arithmetic. -/
def checkedTerms (terms : List Term) : Except Error WideScalar :=
  if terms.length > maxTerms ∨ terms.any exceedsCapacity = true then .error .capacity
  else if !canonicalTerms terms then .error .invalidWire
  else .ok ⟨terms⟩

private def accept (wire : ByteArray) (terms : List Term) : Except Error WideScalar :=
  (checkedTerms terms).bind fun scalar =>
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
      change (phaseOrder first.phase second.phase == .lt && strictlyIncreasing (second :: rest)) = true ↔ _
      simp only [Bool.and_eq_true, beq_iff_eq, ih]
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

private theorem checkedTerms_coordinates (terms : List Term) (scalar : WideScalar)
    (accepted : checkedTerms terms = .ok scalar) : scalar.terms = terms ∧ canonicalTerms scalar.terms = true := by
  unfold checkedTerms at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · rename_i canonical
      cases accepted
      exact ⟨rfl, by simpa using canonical⟩

theorem checkedTerms_terms (terms : List Term) (scalar : WideScalar)
    (accepted : checkedTerms terms = .ok scalar) : scalar.terms = terms :=
  (checkedTerms_coordinates terms scalar accepted).1

private theorem canonical_iff (terms : List Term) : canonicalTerms terms = true ↔
    (∀ term ∈ terms, term.phase.valid = true ∧ term.coefficient.valid = true) ∧
      terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt) := by
  simp [canonicalTerms, strictlyIncreasing_iff, Bool.and_eq_true, List.all_eq_true]

theorem checkedTerms_canonical (terms : List Term) (scalar : WideScalar)
    (accepted : checkedTerms terms = .ok scalar) :
    (∀ term ∈ scalar.terms, term.phase.valid = true ∧ term.coefficient.valid = true) ∧
      scalar.terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt) :=
  (canonical_iff scalar.terms).mp (checkedTerms_coordinates terms scalar accepted).2

private theorem accept_sound (wire : ByteArray) (terms : List Term) (scalar : WideScalar)
    (accepted : accept wire terms = .ok scalar) :
    encodeWideBytes scalar = wire ∧ canonicalTerms scalar.terms = true := by
  unfold accept at accepted
  cases built : checkedTerms terms with
  | error failure => simp [built, Except.bind] at accepted
  | ok result =>
    simp only [built, Except.bind] at accepted
    split at accepted
    · rename_i same
      have canonical := (checkedTerms_coordinates terms result built).2
      cases accepted
      exact ⟨same, canonical⟩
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
        exact ⟨bytes, (canonical_iff scalar.terms).mp canonical⟩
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
    simp only [readSigned, readSignedWith, noSign, Bool.false_eq_true, ite_false,
      read, bind, pure, Except.bind, Except.pure]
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
    simp only [readSigned, readSignedWith, sign, ite_true, suffix, read, bind, Except.bind, nz, ite_false,
      pure, Except.pure] <;> rfl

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
  have capacity : ¬ (scalar.terms.length > maxTerms ∨ scalar.terms.any exceedsCapacity = true) := by
    simp [Nat.not_lt_of_ge count, within]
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
  simp only [decodeWideBytes, lim, ite_false, utf8, rows, Except.bind, accept, checkedTerms,
    capacity, canonical, Bool.not_true, Bool.false_eq_true, ite_true]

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

private def needsWide (scalar : WideScalar) : Bool :=
  scalar.terms.any fun term => decide (2 ^ 64 ≤ term.phase.numerator)

inductive PeerProfile where
  | word
  | wide

inductive ProfileError where
  | unsupportedWideProfile
  | wire (error : Error)
  deriving Repr

/-- Check the selected peer profile before sending a canonical scalar message. -/
def checkPeerProfile (peer : PeerProfile) (wire : ByteArray) : Except ProfileError WideScalar := do
  let scalar ← (decodeWideBytes wire).mapError .wire
  match peer with
  | .wide => .ok scalar
  | .word => if needsWide scalar then .error .unsupportedWideProfile else .ok scalar

private theorem wordDecode_numerator (wire : ByteArray) (scalar : Scalar) (decoded : decodeBytes wire = .ok scalar)
    (term : Term) (member : term ∈ scalar.terms) : term.phase.numerator < 2 ^ 64 := by
  unfold decodeBytes at decoded
  split at decoded
  · cases decoded
  · split at decoded
    · exact ((decode_eq_ok_iff _ _).mp decoded).2.2.2 term member |>.phaseNumerator
    · cases decoded

/-- Every admitted message re-encodes to the exact bytes checked before dispatch. -/
theorem checkPeerProfile_bytes (peer : PeerProfile) (wire : ByteArray) (result : WideScalar)
    (accepted : checkPeerProfile peer wire = .ok result) : encodeWideBytes result = wire := by
  cases decoded : decodeWideBytes wire with
  | error error => simp [checkPeerProfile, decoded, Except.mapError, bind, Except.bind] at accepted
  | ok scalar =>
    have same : scalar = result := by
      cases peer with
      | wide =>
        simpa [checkPeerProfile, decoded, Except.mapError, bind, Except.bind] using accepted
      | word =>
        simp only [checkPeerProfile, decoded, Except.mapError, bind, Except.bind] at accepted
        split at accepted
        · cases accepted
        · exact Except.ok.inj accepted
    subst result
    exact (decodeWideBytes_sound wire scalar decoded).1

/-- A message admitted by the word decoder passes either peer profile and retains its exact terms. -/
theorem checkPeerProfile_of_wordDecode (peer : PeerProfile) (wire : ByteArray) (scalar : Scalar)
    (decoded : decodeBytes wire = .ok scalar) : checkPeerProfile peer wire = .ok (ofWord scalar) := by
  have noWide : needsWide (ofWord scalar) = false := by
    unfold needsWide
    apply List.any_eq_false.mpr
    intro term member found
    exact Nat.not_le_of_gt (wordDecode_numerator wire scalar decoded term member) (of_decide_eq_true found)
  cases peer <;>
    simp [checkPeerProfile, decodeWideBytes_of_decodeBytes _ _ decoded, noWide, Except.mapError, bind, Except.bind]

/-- A well-formed word-incompatible message is refused before dispatch, while a wide peer accepts the same bytes. -/
theorem checkPeerProfile_wide (wire : ByteArray) (scalar : WideScalar)
    (decoded : decodeWideBytes wire = .ok scalar) (term : Term) (member : term ∈ scalar.terms)
    (wide : 2 ^ 64 ≤ term.phase.numerator) :
    checkPeerProfile .word wire = .error .unsupportedWideProfile ∧
    checkPeerProfile .wide wire = .ok scalar := by
  have required : needsWide scalar = true :=
    List.any_eq_true.mpr ⟨term, member, decide_eq_true wide⟩
  simp [checkPeerProfile, decoded, required, Except.mapError, bind, Except.bind]

/-- The existing word decoder cannot accept any message the profile check rejected as wide. -/
theorem checkPeerProfile_rejected_by_wordDecoder (wire : ByteArray)
    (rejected : checkPeerProfile .word wire = .error .unsupportedWideProfile) :
    ∀ scalar, decodeBytes wire ≠ .ok scalar := by
  intro scalar decoded
  rw [checkPeerProfile_of_wordDecode _ _ _ decoded] at rejected
  cases rejected

/-- Invalid data and resource refusals have their original meaning on both peers. -/
theorem checkPeerProfile_of_wireError (peer : PeerProfile) (wire : ByteArray) (error : Error)
    (rejected : decodeWideBytes wire = .error error) : checkPeerProfile peer wire = .error (.wire error) := by
  simp [checkPeerProfile, rejected, Except.mapError, bind, Except.bind]

#print axioms checkPeerProfile_bytes
#print axioms checkPeerProfile_of_wordDecode
#print axioms checkPeerProfile_wide
#print axioms checkPeerProfile_rejected_by_wordDecoder
#print axioms checkPeerProfile_of_wireError

#print axioms fastDecimal_eq
#print axioms readDigits_eq
#print axioms encodeWideBytes_of_word
#print axioms encodeWideBytesChecked_spec
#print axioms decodeWideBytes_sound
#print axioms decodeWideBytes_encodeWideBytes
#print axioms decodeWideBytes_of_decodeBytes

end QleisliKernel.RInfScalar.WideWire
