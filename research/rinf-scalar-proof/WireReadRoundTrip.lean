import WireRowFields
import WireWriter

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP

namespace RInfScalarResearch

private def printedRows : List Term → List U8
  | [] => []
  | first :: rest => [10#u8] ++ printedRustRow first ++ printedRows rest

private def printedCount (terms : List Term) : List U8 := decimalWireBytes (terms.length : Int)

private def printedWire (terms : List Term) : List U8 :=
  VERSION_BYTES.val ++ [10#u8] ++ printedCount terms ++ printedRows terms ++ [10#u8]

private theorem version_excludes_newline : 10#u8 ∉ VERSION_BYTES.val := by
  unfold VERSION_BYTES
  decide

private theorem printed_row_excludes_newline (term : Term) : 10#u8 ∉ printedRustRow term := by
  have a := decimal_wire_excludes (term.phase.numerator.val : Int) 10#u8 (by decide)
  have b := decimal_wire_excludes (term.phase.exponent.val : Int) 10#u8 (by decide)
  have c := decimal_wire_excludes term.coefficient.numerator.val 10#u8 (by decide)
  have d := decimal_wire_excludes (term.coefficient.exponent.val : Int) 10#u8 (by decide)
  have different : (10#u8 : U8) ≠ 32#u8 := by decide
  simp [printedRustRow, a, b, c, d, different]

private abbrev WireOrder (left right : Term) : Prop :=
  QleisliKernel.RInfScalar.phaseOrder (toKernelPhase left.phase) (toKernelPhase right.phase) = .lt

private abbrev WireTermFits (term : Term) : Prop :=
  (toKernelPhase term.phase).valid = true ∧ (toKernelTerm term).coefficient.valid = true ∧
    max term.phase.exponent.val term.coefficient.exponent.val ≤ 1000000

private theorem checked_printed_row (term : Term) (previous : Option Phase)
    (fits : WireTermFits term)
    (ordered : ∀ prior ∈ previous.toList,
      QleisliKernel.RInfScalar.phaseOrder (toKernelPhase prior) (toKernelPhase term.phase) = .lt) :
    rustWireRowModel (some (printedRustRow term)) previous = .ok term :=
  rustWireRowModel_printed term previous (wireTermCheckModel_ok previous term fits.1 fits.2.1 fits.2.2 ordered)

private theorem read_printed_rows (consumedBytes : List U8) (first : Term) (rest : List Term) (previous : Option Phase)
    (fits : ∀ term ∈ first :: rest, WireTermFits term)
    (ordered : (first :: rest).Pairwise WireOrder)
    (after : ∀ prior ∈ previous.toList, ∀ term ∈ first :: rest,
      QleisliKernel.RInfScalar.phaseOrder (toKernelPhase prior) (toKernelPhase term.phase) = .lt) :
    let body := consumedBytes ++ printedRustRow first ++ printedRows rest
    wireTermListModel rustWireRowModel body (first :: rest).length consumedBytes.length previous =
      .ok (body.length + 1, first :: rest) := by
  induction rest generalizing consumedBytes first previous with
  | nil =>
    have found := take_wire_last_field consumedBytes (printedRustRow first) 10#u8
      (printed_row_excludes_newline first)
    have accepted := checked_printed_row first previous (fits _ (by simp)) (fun prior member =>
      after prior member first (by simp))
    simp only [printedRows, List.append_nil, List.length_cons, List.length_nil, wireTermListModel,
      found, accepted, Except.bind, Except.map, List.length_append, Nat.zero_add]
  | cons next rest ih =>
    let consumed := consumedBytes ++ printedRustRow first ++ [10#u8]
    let suffix := printedRustRow next ++ printedRows rest
    let body := consumedBytes ++ printedRustRow first ++ printedRows (next :: rest)
    have bodyEq : body = consumed ++ printedRustRow next ++ printedRows rest := by
      simp only [body, consumed, printedRows, List.append_assoc]
    have found : takeWireFieldModel body consumedBytes.length 10#u8 =
        (some (printedRustRow first), consumed.length) := by
      simpa only [body, printedRows, consumed, suffix, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append, List.length_append, List.length_singleton, Nat.add_assoc] using
        take_wire_delimited_field consumedBytes (printedRustRow first) suffix 10#u8
          (printed_row_excludes_newline first)
    have accepted := checked_printed_row first previous (fits _ (by simp)) (fun prior member =>
      after prior member first (by simp))
    have tailOrder := List.pairwise_cons.mp ordered
    have tail := ih consumed next (some first.phase)
      (fun term member => fits term (List.mem_cons_of_mem _ member)) tailOrder.2
      (by simpa using tailOrder.1)
    change wireTermListModel rustWireRowModel body ((next :: rest).length + 1) consumedBytes.length previous = _
    simp only [wireTermListModel, found, accepted, Except.bind]
    rw [← bodyEq] at tail
    rw [tail]
    rfl

private theorem printed_count_reads (terms : List Term) (bounded : terms.length ≤ 4096) :
    rustDecimalModel (some (printedCount terms)) 0 4096 = .ok (terms.length : Int) :=
  rust_decimal_reads_printed _ _ _ (by omega) (by simp only [Int.natAbs_natCast]; omega)

private theorem read_printed_header (terms : List Term) (bounded : terms.length ≤ 4096) :
    let stem := VERSION_BYTES.val ++ [10#u8] ++ printedCount terms
    wireHeaderModel (stem ++ printedRows terms) = .ok (stem.length + 1, terms.length) := by
  let consumedBytes := VERSION_BYTES.val ++ [10#u8]
  let body := consumedBytes ++ printedCount terms ++ printedRows terms
  have version : takeWireFieldModel body 0 10#u8 = (some VERSION_BYTES.val, consumedBytes.length) := by
    simpa only [body, consumedBytes, List.nil_append, List.length_nil, Nat.zero_add, List.append_assoc,
      List.singleton_append, List.length_append, List.length_singleton] using
      take_wire_delimited_field [] VERSION_BYTES.val (printedCount terms ++ printedRows terms) 10#u8
        version_excludes_newline
  have excludes : 10#u8 ∉ printedCount terms := decimal_wire_excludes _ _ (by decide)
  have count : takeWireFieldModel body consumedBytes.length 10#u8 =
      (some (printedCount terms), (consumedBytes ++ printedCount terms).length + 1) := by
    cases terms with
    | nil =>
      simpa only [body, printedRows, List.append_nil, List.length_append] using
        take_wire_last_field consumedBytes (printedCount []) 10#u8 excludes
    | cons first rest =>
      simpa only [body, printedRows, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.length_append] using
        take_wire_delimited_field consumedBytes (printedCount (first :: rest))
          (printedRustRow first ++ printedRows rest) 10#u8 excludes
  change wireHeaderModel body = _
  unfold wireHeaderModel
  simp only [version, ↓reduceIte]
  change ((rustDecimalModel (takeWireFieldModel body consumedBytes.length 10#u8).1 0 4096).map
    (fun value => ((takeWireFieldModel body consumedBytes.length 10#u8).2, value.toNat))) = _
  rw [count, printed_count_reads terms bounded]
  rfl

private theorem rustWireDecodeModel_printed (terms : List Term) (bounded : terms.length ≤ 4096)
    (byteBound : (printedWire terms).length ≤ 262144) (fits : ∀ term ∈ terms, WireTermFits term)
    (ordered : terms.Pairwise WireOrder) :
    rustWireDecodeModel rustWireRowModel (printedWire terms) = .ok terms := by
  let stem := VERSION_BYTES.val ++ [10#u8] ++ printedCount terms
  let body := stem ++ printedRows terms
  have framed : wireBodyModel (printedWire terms) = .ok body := by
    rw [wireBodyModel, ite_eq_right (Nat.not_lt.mpr byteBound)]
    simp only [printedWire, stem, body,
      List.getLast?_append, List.getLast?_singleton, Option.some_or, ↓reduceIte,
      List.dropLast_append_of_ne_nil (by simp : [10#u8] ≠ []), List.dropLast_singleton, List.append_nil]
  have header : wireHeaderModel body = .ok (stem.length + 1, terms.length) := read_printed_header terms bounded
  simp only [rustWireDecodeModel, wirePrefixModel, framed, Except.bind, header, Except.map, wirePayloadModel]
  cases terms with
  | nil =>
    simp [body, printedRows, wireTermListModel]
  | cons first rest =>
    let consumedBytes := stem ++ [10#u8]
    have prefixLength : consumedBytes.length = stem.length + 1 := by simp [consumedBytes]
    have bodyEq : body = consumedBytes ++ printedRustRow first ++ printedRows rest := by
      simp only [body, consumedBytes, printedRows, List.append_assoc]
    have rows := read_printed_rows consumedBytes first rest none fits ordered (by simp)
    rw [← bodyEq, prefixLength] at rows
    simp only [rows, Nat.not_succ_le_self, ite_false]

private theorem printed_row_values (term : Term) :
    (printedRustRow term).map (fun byte => byte.val) ++ [10] = termWireBytes term := by
  have minus : ¬ (term.phase.numerator.val : Int) < 0 := by omega
  have phaseExp : ¬ (term.phase.exponent.val : Int) < 0 := by omega
  have coefficientExp : ¬ (term.coefficient.exponent.val : Int) < 0 := by omega
  let digits (value : Nat) := (Nat.toDigits 10 value).map Char.toNat
  change (printedRustRow term).map (fun byte => byte.val) ++ [10] =
    (digits term.phase.numerator.val ++ [32]) ++ (digits term.phase.exponent.val ++ [32]) ++
      (if term.coefficient.numerator.val < 0 then [45] else []) ++
      (digits term.coefficient.numerator.val.natAbs ++ [32]) ++
      (digits term.coefficient.exponent.val ++ [10])
  have space : (32#u8 : U8).val = 32 := by decide
  simp only [printedRustRow, List.map_append, List.map_cons, decimal_wire_values, List.append_assoc,
    List.cons_append, digits, minus, phaseExp, coefficientExp, ite_false, List.nil_append,
    Int.natAbs_natCast, space]

private theorem printed_rows_values (terms : List Term) :
    (printedRows terms ++ [10#u8]).map (fun byte => byte.val) =
      [10] ++ terms.flatMap termWireBytes := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    rw [printedRows, List.flatMap_cons]
    simp only [List.append_assoc, List.map_append] at ih ⊢
    rw [ih]
    rw [← printed_row_values]
    simp only [List.append_assoc]
    rfl

private theorem printed_wire_values (terms : List Term) :
    (printedWire terms).map (fun byte => byte.val) = wireBytes terms := by
  have nonnegative : ¬ (terms.length : Int) < 0 := by omega
  unfold printedWire wireBytes
  conv => lhs; simp only [List.append_assoc]; rw [List.map_append, List.map_append, List.map_append]
  rw [printed_rows_values]
  simp only [printedCount, decimal_wire_values, nonnegative, ite_false, List.nil_append, Int.natAbs_natCast]
  change _ = VERSION_BYTES.val.map (fun byte => byte.val) ++ [10] ++
    ((Nat.toDigits 10 terms.length).map Char.toNat ++ [10]) ++ terms.flatMap termWireBytes
  have newline : (10#u8 : U8).val = 10 := by decide
  simp only [List.append_assoc, List.map_singleton, newline]

/-- For the full common executable profile, the extracted Rust decoder reads exactly the
terms represented by the bytes of the actual Lean encoder. -/
theorem extracted_lean_encode_rust_decode (terms : List Term) (scalar : QleisliKernel.RInfScalar.Scalar)
    (sameTerms : scalar.terms = terms.map toKernelTerm) (canonical : scalar.Canonical)
    (bounded : terms.length ≤ 4096)
    (exponents : ∀ term ∈ terms, max term.phase.exponent.val term.coefficient.exponent.val ≤ 1000000) :
    ∃ wire : Slice U8, wire.val.map (fun byte => byte.val) =
        utf8Values (QleisliKernel.RInfScalar.encode scalar) ∧
      decode_wire wire ⦃ answer => mappedRustScalar answer = .ok terms ⦄ := by
  have byteBound : (printedWire terms).length ≤ 262144 := by
    have lengthEq := congrArg List.length (printed_wire_values terms)
    rw [List.length_map] at lengthEq
    rw [lengthEq]
    exact wireBytes_length terms bounded exponents
  let wire : Slice U8 := .from (printedWire terms) (by scalar_tac)
  have exactBytes : wire.val = printedWire terms := Slice.from_val _ _
  refine ⟨wire, ?_, ?_⟩
  · rw [exactBytes, printed_wire_values, rust_wire_bytes_eq_lean terms scalar sameTerms]
  · have order := canonical.increasing
    rw [sameTerms, List.pairwise_map] at order
    have fits : ∀ term ∈ terms, WireTermFits term := by
      intro term member
      have mapped : toKernelTerm term ∈ scalar.terms := by
        rw [sameTerms]
        exact List.mem_map.mpr ⟨term, member, rfl⟩
      obtain ⟨phase, coefficient⟩ := canonical.validTerms _ mapped
      exact ⟨phase, coefficient, exponents _ member⟩
    apply spec_mono (extracted_rust_wire_decode wire)
    intro answer model
    rw [exactBytes] at model
    rw [model, rustWireDecodeModel_printed terms bounded byteBound fits order]

/-- The decoder recovers the same terms from any slice with the Lean encoder's exact bytes. -/
theorem extracted_lean_bytes_rust_decode (wire : Slice U8) (terms : List Term)
    (scalar : QleisliKernel.RInfScalar.Scalar) (sameTerms : scalar.terms = terms.map toKernelTerm)
    (canonical : scalar.Canonical) (bounded : terms.length ≤ 4096)
    (exponents : ∀ term ∈ terms, max term.phase.exponent.val term.coefficient.exponent.val ≤ 1000000)
    (exactBytes : wire.val.map (fun byte => byte.val) = (QleisliKernel.RInfScalar.encodeBytes scalar).data.toList.map UInt8.toNat) :
    SparseScalar.decode_bytes wire ⦃ answer => mappedRustScalar answer = .ok terms ⦄ := by
  obtain ⟨encoded, encodedBytes, decoded⟩ :=
    extracted_lean_encode_rust_decode terms scalar sameTerms canonical bounded exponents
  have sameValues : wire.val = encoded.val := by
    apply (List.map_injective_iff (f := fun byte : U8 => byte.val)).2
    · intro left right equal
      exact (UScalar.eq_equiv _ _).mpr equal
    · exact exactBytes.trans encodedBytes.symm
  rw [Slice.eq_iff _ _ |>.2 sameValues]
  exact decoded

#print axioms extracted_lean_encode_rust_decode
#print axioms extracted_lean_bytes_rust_decode

end RInfScalarResearch
