import LegacyArithmetic
import SingletonAddition

/-! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

set_option autoImplicit false

open Aeneas Aeneas.Std RustScalar.exact_scalar WP QleisliKernel

namespace RInfScalarResearch

private abbrev LegacyPair := I128 × U32

private def legacyCoefficient (coordinate : LegacyPair) : RInfScalar.Coefficient :=
  ⟨coordinate.1.val, coordinate.2.val⟩

private def narrowLegacyTerm (term : RInfScalar.Term) : Except RInfScalar.Error (Option RInfScalar.Term) :=
  (RInfScalar.normalizedCoefficientReference term.coefficient.numerator term.coefficient.exponent).map
    (Option.map (RInfScalar.Term.mk term.phase))

private def appendKernelLegacyTerm (terms : List RInfScalar.Term)
    (term : RInfScalar.Term) : Except RInfScalar.Error (List RInfScalar.Term) :=
  (narrowLegacyTerm term).map (fun value => terms ++ value.toList)

private def kernelLegacyTerms (result : core.result.Result (alloc.vec.Vec Term) ScalarError) :
    Except RInfScalar.Error (List RInfScalar.Term) :=
  match result with
  | .Ok terms => .ok (terms.val.map toKernelTerm)
  | .Err error => .error (toKernelError error)

/-- The extracted appender uses the same normalization, drops zero, and appends the exact term. -/
private theorem extracted_append_legacy_term (terms : alloc.vec.Vec Term)
    (phase : Phase) (coordinate : LegacyPair) (room : terms.val.length < Usize.max) :
    append_legacy_term terms phase coordinate ⦃ result =>
      appendKernelLegacyTerm (terms.val.map toKernelTerm) ⟨toKernelPhase phase, legacyCoefficient coordinate⟩ =
        kernelLegacyTerms result ∧
      match result with
      | .Ok output => output.val.length ≤ terms.val.length + 1
      | .Err _ => True ⦄ := by
  obtain ⟨numerator, exponent⟩ := coordinate
  have width : -((2 : Int) ^ 127) ≤ numerator.val ∧ numerator.val < (2 : Int) ^ 127 := numerator.hBounds
  have within : numerator.val.natAbs < 2 ^ 128 := by omega
  unfold append_legacy_term
  apply spec_bind (extracted_normalize_coefficient numerator exponent)
  intro answer reduced
  have same := normalized_coefficients_agree numerator.val exponent.val reduced
    (RInfScalar.normalizedCoefficientReference_spec numerator.val exponent.val within)
  simp only [appendKernelLegacyTerm, narrowLegacyTerm, legacyCoefficient]
  rw [same]
  cases answer with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, toKernelCoefficientResult, kernelLegacyTerms, Except.map, spec_ok]
  | Ok value =>
    cases value with
    | none =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, toKernelCoefficientResult,
        kernelLegacyTerms, Except.map, spec_ok]
    | some coefficient =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      apply spec_bind (alloc.vec.Vec.push_spec terms ⟨phase, coefficient⟩ room)
      intro output contents
      simp [kernelLegacyTerms, contents, toKernelCoefficientResult, toKernelTerm, Except.map, spec_ok]

private def packKernelLegacyTerms (terms : List RInfScalar.Term) :
    List RInfScalar.Term → Except RInfScalar.Error (List RInfScalar.Term)
  | [] => .ok terms
  | term :: tail => (appendKernelLegacyTerm terms term).bind (fun next => packKernelLegacyTerms next tail)

private theorem packKernelLegacyTerms_eq (initial terms : List RInfScalar.Term) :
    packKernelLegacyTerms initial terms =
      (terms.mapM narrowLegacyTerm).map (fun narrowed => initial ++ narrowed.filterMap id) := by
  induction terms generalizing initial with
  | nil => simp [packKernelLegacyTerms, Except.map, pure, Except.pure]
  | cons term tail ih =>
    cases head : narrowLegacyTerm term with
    | error error =>
      simp [packKernelLegacyTerms, appendKernelLegacyTerm, head, List.mapM_cons, Bind.bind, Except.bind, Except.map]
    | ok narrowed =>
      cases narrowed <;>
        simp [packKernelLegacyTerms, appendKernelLegacyTerm, head, List.mapM_cons, Bind.bind, Except.bind, Except.map,
          ih, List.append_assoc] <;>
        cases tail.mapM narrowLegacyTerm <;> rfl

private def wideLegacyTerm (coordinate : Phase × LegacyPair) : RInfScalar.Term :=
  ⟨toKernelPhase coordinate.1, legacyCoefficient coordinate.2⟩

private def packRustLegacyTerms (terms : alloc.vec.Vec Term) :
    List (Phase × LegacyPair) → Result (core.result.Result (alloc.vec.Vec Term) ScalarError)
  | [] => .ok (.Ok terms)
  | (phase, coordinate) :: tail => do
    let result ← append_legacy_term terms phase coordinate
    let branch ← core.result.Result.Insts.CoreOpsTry.branch result
    match branch with
    | .Continue next => packRustLegacyTerms next tail
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec Term) (core.convert.FromSame ScalarError) residual

private theorem packRustLegacyTerms_agrees (initial : alloc.vec.Vec Term)
    (coordinates : List (Phase × LegacyPair)) (room : initial.val.length + coordinates.length ≤ Usize.max) :
    packRustLegacyTerms initial coordinates ⦃ result =>
      packKernelLegacyTerms (initial.val.map toKernelTerm) (coordinates.map wideLegacyTerm) =
        kernelLegacyTerms result ⦄ := by
  induction coordinates generalizing initial with
  | nil => simp [packRustLegacyTerms, packKernelLegacyTerms, kernelLegacyTerms, spec_ok]
  | cons head tail ih =>
    obtain ⟨phase, raw⟩ := head
    have available : initial.val.length < Usize.max := by simp only [List.length_cons] at room; omega
    simp only [packRustLegacyTerms, List.map_cons, packKernelLegacyTerms, wideLegacyTerm]
    apply spec_bind (extracted_append_legacy_term initial phase raw available)
    intro outcome ⟨same, length⟩
    rw [same]
    cases outcome with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, kernelLegacyTerms, Except.bind, spec_ok]
    | Ok next =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, kernelLegacyTerms, Except.bind]
      exact ih next (by simp only [List.length_cons] at room; omega)

private def phaseEighth : Phase := ⟨1#u64, 3#u32⟩
private def phaseQuarter : Phase := ⟨1#u64, 2#u32⟩
private def phaseThreeEighths : Phase := ⟨3#u64, 3#u32⟩

private theorem legacy_basis_keys :
    Array.index_usize LEGACY_PHASES 0#usize = .ok Phase.ZERO ∧
    Array.index_usize LEGACY_PHASES 1#usize = .ok phaseEighth ∧
    Array.index_usize LEGACY_PHASES 2#usize = .ok phaseQuarter ∧
    Array.index_usize LEGACY_PHASES 3#usize = .ok phaseThreeEighths := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

/-- The extracted fixed four-coordinate appender agrees exactly with the Lean sparse list. -/
theorem extracted_legacy_basis_pack (a u c v : LegacyPair) :
    SparseScalar.from_legacy_basis a u c v ⦃ result =>
      ([⟨⟨0, 0⟩, legacyCoefficient a⟩, ⟨⟨1, 3⟩, legacyCoefficient u⟩,
        ⟨⟨1, 2⟩, legacyCoefficient c⟩, ⟨⟨3, 3⟩, legacyCoefficient v⟩].mapM narrowLegacyTerm).map
        (List.filterMap id) = toKernelResult result ⦄ := by
  obtain ⟨zero, first, second, third⟩ := legacy_basis_keys
  unfold SparseScalar.from_legacy_basis
  simp only [zero, first, second, third, Std.bind_ok]
  let coordinates := [(Phase.ZERO, a), (phaseEighth, u), (phaseQuarter, c), (phaseThreeEighths, v)]
  change packRustLegacyTerms (alloc.vec.Vec.new Term) coordinates ⦃ _ ⦄
  have room : (alloc.vec.Vec.new Term).val.length + coordinates.length ≤ Usize.max := by
    have word : 4 ≤ Usize.max := by scalar_tac
    simpa [coordinates, alloc.vec.Vec.new] using word
  apply spec_mono (packRustLegacyTerms_agrees (alloc.vec.Vec.new Term) coordinates room)
  intro result same
  rw [packKernelLegacyTerms_eq] at same
  have zeroKey : toKernelPhase Phase.ZERO = ⟨0, 0⟩ := by cbv
  have eighthKey : toKernelPhase phaseEighth = ⟨1, 3⟩ := by cbv
  have quarterKey : toKernelPhase phaseQuarter = ⟨1, 2⟩ := by cbv
  have threeEighthKey : toKernelPhase phaseThreeEighths = ⟨3, 3⟩ := by cbv
  have keys : coordinates.map wideLegacyTerm =
      [⟨⟨0, 0⟩, legacyCoefficient a⟩, ⟨⟨1, 3⟩, legacyCoefficient u⟩,
        ⟨⟨1, 2⟩, legacyCoefficient c⟩, ⟨⟨3, 3⟩, legacyCoefficient v⟩] := by
    simp only [coordinates, List.map_cons, List.map_nil, wideLegacyTerm, zeroKey, eighthKey, quarterKey,
      threeEighthKey]
  rw [keys] at same
  have empty : (alloc.vec.Vec.new Term).val = [] := by simp [alloc.vec.Vec.new]
  cases result <;> simpa only [empty, List.map_nil, List.nil_append, kernelLegacyTerms, toKernelResult] using same

private theorem pack_changed_legacy_basis (legacy : RInfScalar.LegacyCoordinates) (valid : legacy.Valid)
    (a c : LegacyPair) (aMapped : legacyCoefficient a = legacy.a) (cMapped : legacyCoefficient c = legacy.c)
    (sum difference : I128) (exponent : U32)
    (changed : KernelLegacyBasisValue legacy (.Ok (sum, difference, exponent))) :
    SparseScalar.from_legacy_basis a (sum, exponent) c (difference, exponent) ⦃ result =>
      (RInfScalar.checkedFromLegacy legacy).map RInfScalar.Scalar.terms = toKernelResult result ⦄ := by
  let common := max legacy.b.exponent legacy.d.exponent
  let b := legacy.b.numerator * (2 : Int) ^ (common - legacy.b.exponent)
  let d := legacy.d.numerator * (2 : Int) ^ (common - legacy.d.exponent)
  let first : RInfScalar.Term := ⟨⟨1, 3⟩, ⟨b + d, common⟩⟩
  let third : RInfScalar.Term := ⟨⟨3, 3⟩, ⟨d - b, common⟩⟩
  have basis : RInfScalar.legacyBasisTerms legacy =
      [⟨⟨0, 0⟩, legacy.a⟩, first, ⟨⟨1, 2⟩, legacy.c⟩, third] := rfl
  obtain ⟨within, u, v, atU, atV, sameU, sameV⟩ := changed
  rw [basis] at atU atV
  have firstEq : first = u := Option.some.inj atU
  have thirdEq : third = v := Option.some.inj atV
  subst u v
  have leftBound := valid.b.2.2.1
  have rightBound := valid.d.2.2.1
  have commonBound : common ≤ 128 := max_le (by omega) (by omega)
  have exponentBound : exponent.val ≤ 128 := by
    change exponent.val ≤ common at within
    omega
  have firstNarrow : narrowLegacyTerm ⟨⟨1, 3⟩, legacyCoefficient (sum, exponent)⟩ = narrowLegacyTerm first := by
    unfold narrowLegacyTerm
    change (RInfScalar.normalizedCoefficientReference sum.val exponent.val).map
      (Option.map (RInfScalar.Term.mk ⟨1, 3⟩)) =
      (RInfScalar.normalizedCoefficientReference (b + d) common).map (Option.map (RInfScalar.Term.mk ⟨1, 3⟩))
    rw [RInfScalar.normalizedCoefficientReference_sameValue _ _ exponentBound commonBound sameU]
  have thirdNarrow : narrowLegacyTerm ⟨⟨3, 3⟩, legacyCoefficient (difference, exponent)⟩ =
      narrowLegacyTerm third := by
    unfold narrowLegacyTerm
    change (RInfScalar.normalizedCoefficientReference difference.val exponent.val).map
      (Option.map (RInfScalar.Term.mk ⟨3, 3⟩)) =
      (RInfScalar.normalizedCoefficientReference (d - b) common).map (Option.map (RInfScalar.Term.mk ⟨3, 3⟩))
    rw [RInfScalar.normalizedCoefficientReference_sameValue _ _ exponentBound commonBound sameV]
  apply spec_mono (extracted_legacy_basis_pack a (sum, exponent) c (difference, exponent))
  intro result same
  rw [RInfScalar.checkedFromLegacy_valid_terms legacy valid, basis]
  change (List.mapM narrowLegacyTerm [⟨⟨0, 0⟩, legacy.a⟩, first, ⟨⟨1, 2⟩, legacy.c⟩, third]).map
    (List.filterMap id) = _
  simpa only [aMapped, cMapped, List.mapM_cons, firstNarrow, thirdNarrow] using same

private abbrev RustLegacy := RustScalar.contract.exact.Exact

private def legacyPairAt (legacy : RustLegacy) (index : Fin 4) : LegacyPair :=
  let dyadic := legacy.coefficients.val[index.val]'(by
    have size : legacy.coefficients.val.length = 4 := legacy.coefficients.property
    rw [size]
    exact index.isLt)
  (dyadic.numerator, dyadic.denominator_bits)

/-- Interpret the four stored Rust dyadics as the independent Lean legacy coordinates. -/
def toKernelLegacy (legacy : RustLegacy) : RInfScalar.LegacyCoordinates :=
  ⟨legacyCoefficient (legacyPairAt legacy 0), legacyCoefficient (legacyPairAt legacy 1),
    legacyCoefficient (legacyPairAt legacy 2), legacyCoefficient (legacyPairAt legacy 3)⟩

private theorem extracted_legacy_dyadics (legacy : RustLegacy) :
    RustScalar.contract.exact.Exact.dyadics legacy ⦃ result =>
      result = Array.make 4#usize
        [legacyPairAt legacy 0, legacyPairAt legacy 1, legacyPairAt legacy 2, legacyPairAt legacy 3] ⦄ := by
  unfold RustScalar.contract.exact.Exact.dyadics
  have size : legacy.coefficients.val.length = 4 := legacy.coefficients.property
  apply spec_bind (Array.index_usize_spec legacy.coefficients 0#usize (by change 0 < legacy.coefficients.val.length; omega))
  intro a aValue
  apply spec_bind (Array.index_usize_spec legacy.coefficients 1#usize (by change 1 < legacy.coefficients.val.length; omega))
  intro b bValue
  apply spec_bind (Array.index_usize_spec legacy.coefficients 2#usize (by change 2 < legacy.coefficients.val.length; omega))
  intro c cValue
  apply spec_bind (Array.index_usize_spec legacy.coefficients 3#usize (by change 3 < legacy.coefficients.val.length; omega))
  intro d dValue
  simp only [RustScalar.contract.exact.Dyadic.coordinates, Std.bind_ok, spec_ok]
  rw [aValue, bValue, cValue, dValue]
  rfl

private theorem narrowLegacyTerm_error (term : RInfScalar.Term) (error : RInfScalar.Error)
    (rejected : narrowLegacyTerm term = .error error) : error = .capacity := by
  unfold narrowLegacyTerm at rejected
  cases narrowed : RInfScalar.normalizedCoefficientReference term.coefficient.numerator
      term.coefficient.exponent with
  | ok coefficient => simp [narrowed, Except.map] at rejected
  | error refusal =>
    rw [narrowed] at rejected
    have same : refusal = error := Except.error.inj rejected
    rw [← same]
    exact RInfScalar.normalizedCoefficientReference_error _ _ _ narrowed

private theorem narrowLegacyTerms_capacity (terms : List RInfScalar.Term)
    (bad : ∃ term ∈ terms, narrowLegacyTerm term = .error .capacity) :
    terms.mapM narrowLegacyTerm = .error .capacity := by
  induction terms with
  | nil => simp at bad
  | cons head tail ih =>
    rw [List.mapM_cons]
    cases narrowed : narrowLegacyTerm head with
    | error error =>
      have capacity := narrowLegacyTerm_error head error narrowed
      simp [capacity, Bind.bind, Except.bind]
    | ok coefficient =>
      obtain ⟨term, member, refused⟩ := bad
      rcases List.mem_cons.mp member with same | inTail
      · rw [same, narrowed] at refused
        cases refused
      · simp [Bind.bind, Except.bind, ih ⟨term, inTail, refused⟩]

private theorem scaled_legacy_even (numerator : Int) (shift : Nat) (positive : 0 < shift) :
    (numerator * (2 : Int) ^ shift) % 2 = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : shift ≠ 0)
  rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_emod_left]

/-- Aligned sums and differences are canonical for unequal scales or two integer inputs. -/
theorem aligned_legacy_basis_canonical (left right : RInfScalar.Coefficient)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical)
    (separate : ¬ (left.exponent = right.exponent ∧ left.exponent ≠ 0)) :
    let common := max left.exponent right.exponent
    let b := left.numerator * (2 : Int) ^ (common - left.exponent)
    let d := right.numerator * (2 : Int) ^ (common - right.exponent)
    (⟨b + d, common⟩ : RInfScalar.Coefficient).Canonical ∧
      (⟨d - b, common⟩ : RInfScalar.Coefficient).Canonical := by
  dsimp only
  by_cases equal : left.exponent = right.exponent
  · have integral : left.exponent = 0 := by
      by_contra nonzero
      exact separate ⟨equal, nonzero⟩
    simp [RInfScalar.Coefficient.Canonical, ← equal, integral]
  · by_cases order : left.exponent < right.exponent
    · rw [max_eq_right (Nat.le_of_lt order), Nat.sub_self, pow_zero, mul_one]
      have bEven := scaled_legacy_even left.numerator (right.exponent - left.exponent) (by omega)
      have dOdd : right.numerator % 2 = 1 := by
        change right.exponent = 0 ∨ right.numerator % 2 ≠ 0 at rightCanonical
        omega
      constructor <;> apply Or.inr
      · rw [Int.add_emod, bEven, dOdd]
        decide
      · rw [Int.sub_emod, dOdd, bEven]
        decide
    · have order' : right.exponent < left.exponent := by omega
      rw [max_eq_left (Nat.le_of_lt order'), Nat.sub_self, pow_zero, mul_one]
      have dEven := scaled_legacy_even right.numerator (left.exponent - right.exponent) (by omega)
      have bOdd : left.numerator % 2 = 1 := by
        change left.exponent = 0 ∨ left.numerator % 2 ≠ 0 at leftCanonical
        omega
      constructor <;> apply Or.inr
      · rw [Int.add_emod, bOdd, dEven]
        decide
      · rw [Int.sub_emod, dEven, bOdd]
        decide

private theorem lean_legacy_basis_capacity (legacy : RInfScalar.LegacyCoordinates) (valid : legacy.Valid)
    (separate : ¬ (legacy.b.exponent = legacy.d.exponent ∧ legacy.b.exponent ≠ 0))
    (cannotAlign : ¬ LegacyAlignmentFits legacy.b.numerator legacy.b.exponent legacy.d.numerator legacy.d.exponent) :
    (RInfScalar.checkedFromLegacy legacy).map RInfScalar.Scalar.terms = .error .capacity := by
  let common := max legacy.b.exponent legacy.d.exponent
  let b := legacy.b.numerator * (2 : Int) ^ (common - legacy.b.exponent)
  let d := legacy.d.numerator * (2 : Int) ^ (common - legacy.d.exponent)
  let first : RInfScalar.Term := ⟨⟨1, 3⟩, ⟨b + d, common⟩⟩
  let third : RInfScalar.Term := ⟨⟨3, 3⟩, ⟨d - b, common⟩⟩
  have basis : RInfScalar.legacyBasisTerms legacy =
      [⟨⟨0, 0⟩, legacy.a⟩, first, ⟨⟨1, 2⟩, legacy.c⟩, third] := rfl
  have bBound := valid.b.2.2.1
  have dBound := valid.d.2.2.1
  have commonBound : common ≤ 126 := max_le bBound dBound
  have tooWide : ¬ (FitsCoefficient (b + d) ∧ FitsCoefficient (d - b)) := by
    intro ⟨⟨sumLow, sumHigh⟩, ⟨differenceLow, differenceHigh⟩⟩
    apply cannotAlign
    change (common - legacy.b.exponent < 127 ∧ FitsLegacyNumerator b) ∧
      (common - legacy.d.exponent < 127 ∧ FitsLegacyNumerator d) ∧
      (FitsLegacyNumerator (b + d) ∧ FitsLegacyNumerator (d - b))
    simp only [FitsLegacyNumerator, I128.min_eq, I128.max_eq]
    exact ⟨⟨by omega, by constructor <;> omega⟩, ⟨by omega, by constructor <;> omega⟩,
      ⟨by constructor <;> omega, by constructor <;> omega⟩⟩
  have canonical := aligned_legacy_basis_canonical legacy.b legacy.d valid.b.2.2.2 valid.d.2.2.2 separate
  have reject (term : RInfScalar.Term) (normal : term.coefficient.Canonical)
      (wide : ¬ FitsCoefficient term.coefficient.numerator) :
      narrowLegacyTerm term = .error .capacity := by
    have nonzero : term.coefficient.numerator ≠ 0 := by
      intro zero
      apply wide
      rw [zero]
      decide
    unfold narrowLegacyTerm
    rw [RInfScalar.normalizedCoefficientReference_of_canonical _ normal, ite_eq_right nonzero, ite_eq_right wide]
    rfl
  have refused : ∃ term ∈ RInfScalar.legacyBasisTerms legacy, narrowLegacyTerm term = .error .capacity := by
    by_cases sumFits : FitsCoefficient (b + d)
    · exact ⟨third, by simp [basis], reject third canonical.2 (fun fits => tooWide ⟨sumFits, fits⟩)⟩
    · exact ⟨first, by simp [basis], reject first canonical.1 sumFits⟩
  rw [RInfScalar.checkedFromLegacy_valid_terms legacy valid]
  change ((RInfScalar.legacyBasisTerms legacy).mapM narrowLegacyTerm).map (List.filterMap id) = _
  rw [narrowLegacyTerms_capacity _ refused]
  rfl

/-- The public Rust and Lean forward conversions return the same terms or the same capacity error. -/
theorem extracted_checked_from_legacy_agrees (legacy : RustLegacy)
    (valid : (toKernelLegacy legacy).Valid) :
    SparseScalar.checked_from_legacy legacy ⦃ result =>
      (RInfScalar.checkedFromLegacy (toKernelLegacy legacy)).map RInfScalar.Scalar.terms =
        toKernelResult result ⦄ := by
  unfold SparseScalar.checked_from_legacy
  apply spec_bind (extracted_legacy_dyadics legacy)
  intro coordinates parts
  rw [parts]
  let a := legacyPairAt legacy 0
  let b := legacyPairAt legacy 1
  let c := legacyPairAt legacy 2
  let d := legacyPairAt legacy 3
  let pairs := Array.make 4#usize [a, b, c, d]
  have atA : pairs.index_usize 0#usize = .ok a := rfl
  have atB : pairs.index_usize 1#usize = .ok b := rfl
  have atC : pairs.index_usize 2#usize = .ok c := rfl
  have atD : pairs.index_usize 3#usize = .ok d := rfl
  rw [atA, atB, atC, atD]
  simp only [Std.bind_ok]
  have bCanonical : b.2.val = 0 ∨ b.1.val % 2 = 1 := by
    have canonical := valid.b.2.2.2
    change b.2.val = 0 ∨ b.1.val % 2 ≠ 0 at canonical
    omega
  have dCanonical : d.2.val = 0 ∨ d.1.val % 2 = 1 := by
    have canonical := valid.d.2.2.2
    change d.2.val = 0 ∨ d.1.val % 2 ≠ 0 at canonical
    omega
  apply spec_bind (extracted_legacy_basis_agrees_with_kernel
    (legacyCoefficient a) (legacyCoefficient c) b.1 b.2 d.1 d.2 bCanonical dCanonical)
  intro basis changed
  cases basis with
  | Err error =>
    obtain ⟨rfl, separate, cannotAlign⟩ := changed
    have expected := lean_legacy_basis_capacity (toKernelLegacy legacy) valid separate cannotAlign
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, spec_ok, toKernelResult, toKernelError, expected]
  | Ok result =>
    obtain ⟨sum, difference, exponent⟩ := result
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    exact pack_changed_legacy_basis (toKernelLegacy legacy) valid a c rfl rfl _ _ _ changed

#print axioms extracted_append_legacy_term
#print axioms packKernelLegacyTerms_eq
#print axioms extracted_legacy_basis_pack
#print axioms extracted_checked_from_legacy_agrees

end RInfScalarResearch
