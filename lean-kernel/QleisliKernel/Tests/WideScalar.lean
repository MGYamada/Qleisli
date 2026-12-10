import QleisliKernel.RInfScalar
import QleisliKernel.RInfScalar.WidePhase
import QleisliKernel.RInfScalar.PhaseComputation
import QleisliKernel.CoefficientParadigm
import QleisliKernel.Hierarchical.SparseControlAccess

/-! Wide scalar regressions (#823): the `RInfScalar.Wide` theorems restated with their exact
statements, and small accepted and refused values of the checked constructor, the decoders,
the wide phase arithmetic and the phase-computation check. The reader identities
`parseTermWith_unsigned` and `decodeWith_unsigned` are not restated: they name the private word
readers `unsigned` and `parseTerm`, which only `RInfScalar.lean` can name.
The R∞ admission and the sparse control arithmetic are restated too. `check_bound` (C1) is
restated through its public projection, because its statement names the private `readLeaf`.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Tests.WideScalar
open QleisliKernel.RInfScalar

private def termsOf (result : Except Error Scalar) : Option (List Term) :=
  match result with
  | .ok scalar => some scalar.terms
  | .error _ => none

private def errorOf {ε α : Type} (result : Except ε α) : Option ε :=
  match result with
  | .ok _ => none
  | .error error => some error

example (terms : List Term) (scalar : Scalar) (accepted : Wide.checkedTerms terms = .ok scalar) :
    scalar.terms = terms :=
  Wide.checkedTerms_terms terms scalar accepted
example (terms : List Term) (scalar : Scalar) (accepted : Wide.checkedTerms terms = .ok scalar) :
    scalar.Canonical :=
  Wide.checkedTerms_canonical terms scalar accepted
example (terms : List Term) (scalar : Scalar) (accepted : Wide.checkedTerms terms = .ok scalar) :
    scalar.terms.length ≤ maxTerms ∧ ∀ term ∈ scalar.terms, Wide.TermValid term :=
  Wide.checkedTerms_valid terms scalar accepted
example (term : Term) : WireTermValid term ↔ Wide.TermValid term ∧ term.phase.numerator < 2 ^ 64 :=
  Wide.wireTermValid_iff term

example (field : String) (value : Nat) : Wide.wideUnsigned field = .ok value ↔ field = toString value :=
  Wide.wideUnsigned_eq_ok_iff field value
example (field : String) : Wide.wideUnsigned field ≠ .error .capacity :=
  Wide.wideUnsigned_ne_capacity field
example (wire : String) (word : decode wire ≠ .error .capacity) :
    Wide.decodeWith Wide.wideUnsigned wire = decode wire :=
  Wide.decodeWith_wide_of_word wire word
example (wire : ByteArray) (word : decodeBytes wire ≠ .error .capacity) :
    Wide.decodeWideBytes wire = decodeBytes wire :=
  Wide.decodeWideBytes_eq_decodeBytes wire word
example (wire : ByteArray) (scalar : Scalar) (decoded : decodeBytes wire = .ok scalar) :
    Wide.decodeWideBytes wire = .ok scalar :=
  Wide.decodeWideBytes_of_decodeBytes wire scalar decoded
example (wire : ByteArray) (scalar : Scalar) (decoded : Wide.decodeWideBytes wire = .ok scalar)
    (wide : ∃ term ∈ scalar.terms, 2 ^ 64 ≤ term.phase.numerator) :
    decodeBytes wire = .error .capacity :=
  Wide.decodeBytes_capacity_of_wide wire scalar decoded wide

example (wire : ByteArray) (scalar : Scalar) (decoded : Wide.decodeWideBytes wire = .ok scalar) :
    encodeBytes scalar = wire :=
  Wide.encodeBytes_of_decodeWideBytes wire scalar decoded
example (wire : String) (scalar : Scalar) :
    Wide.decodeWith Wide.wideUnsigned wire = .ok scalar ↔
      wire = encode scalar ∧ (encode scalar).utf8ByteSize ≤ 256 * 1024 ∧ scalar.terms.length ≤ maxTerms ∧
        scalar.Canonical ∧ ∀ term ∈ scalar.terms, Wide.TermValid term :=
  Wide.decodeWith_wideUnsigned_eq_ok_iff wire scalar
example (wire : ByteArray) (scalar : Scalar) :
    Wide.decodeWideBytes wire = .ok scalar ↔
      wire = encodeBytes scalar ∧ (encodeBytes scalar).size ≤ 256 * 1024 ∧ scalar.terms.length ≤ maxTerms ∧
        scalar.Canonical ∧ ∀ term ∈ scalar.terms, Wide.TermValid term :=
  Wide.decodeWideBytes_eq_ok_iff wire scalar
example (wire : ByteArray) (scalar : Scalar) (decoded : Wide.decodeWideBytes wire = .ok scalar) :
    encodeBytes scalar = wire ∧ scalar.terms.length ≤ maxTerms ∧ scalar.Canonical ∧
      ∀ term ∈ scalar.terms, Wide.TermValid term :=
  Wide.decodeWideBytes_sound wire scalar decoded
example (scalar : Scalar) (bytes : (encodeBytes scalar).size ≤ 256 * 1024)
    (capacity : scalar.terms.length ≤ maxTerms) (valid : ∀ term ∈ scalar.terms, Wide.TermValid term)
    (canonical : scalar.Canonical) : Wide.decodeWideBytes (encodeBytes scalar) = .ok scalar :=
  Wide.decodeWideBytes_encodeBytes scalar bytes capacity valid canonical
example (readPhase : String → Except Error Nat) (wire : String) (oversized : 256 * 1024 < wire.utf8ByteSize) :
    Wide.decodeWith readPhase wire = .error .capacity :=
  Wide.decodeWith_refuses_oversized readPhase wire oversized
example (wire : ByteArray) (oversized : 256 * 1024 < wire.size) : Wide.decodeWideBytes wire = .error .capacity :=
  Wide.decodeWideBytes_refuses_oversized wire oversized

-- The checked constructor: wide keys, an even key, a wide exponent and the phase order.
#guard termsOf (Wide.checkedTerms [⟨⟨2 ^ 65 + 1, 67⟩, ⟨1, 0⟩⟩]) == some [⟨⟨2 ^ 65 + 1, 67⟩, ⟨1, 0⟩⟩]
#guard errorOf (Wide.checkedTerms [⟨⟨2, 66⟩, ⟨1, 0⟩⟩]) == some .invalidWire
#guard errorOf (Wide.checkedTerms [⟨⟨1, 1000001⟩, ⟨1, 0⟩⟩]) == some .capacity
#guard termsOf (Wide.checkedTerms [⟨⟨1, 2⟩, ⟨1, 0⟩⟩, ⟨⟨3, 3⟩, ⟨1, 0⟩⟩]) ==
  some [⟨⟨1, 2⟩, ⟨1, 0⟩⟩, ⟨⟨3, 3⟩, ⟨1, 0⟩⟩]
#guard errorOf (Wide.checkedTerms [⟨⟨3, 3⟩, ⟨1, 0⟩⟩, ⟨⟨1, 2⟩, ⟨1, 0⟩⟩]) == some .invalidWire

-- The wide field reader.
#guard (Wide.wideUnsigned "36893488147419103231").toOption == some (2 ^ 65 - 1)
#guard (Wide.wideUnsigned (toString (2 ^ 129 + 1))).toOption == some (2 ^ 129 + 1)
#guard errorOf (Wide.wideUnsigned "036893488147419103231") == some .invalidWire
#guard errorOf (Wide.wideUnsigned "") == some .invalidWire

private def oneRow (line : String) : ByteArray := ("rinfty-sparse-v1\n1\n" ++ line).toUTF8
private def twoRows (first second : String) : ByteArray :=
  ("rinfty-sparse-v1\n2\n" ++ first ++ second).toUTF8

-- A key of 2^64 + 1 is wide; 2^64 - 1 is a word key that both decoders read alike.
#guard errorOf (decodeBytes (oneRow "18446744073709551617 66 1 0\n")) == some .capacity
#guard termsOf (Wide.decodeWideBytes (oneRow "18446744073709551617 66 1 0\n")) ==
  some [⟨⟨2 ^ 64 + 1, 66⟩, ⟨1, 0⟩⟩]
#guard termsOf (decodeBytes (oneRow "18446744073709551615 66 1 0\n")) == some [⟨⟨2 ^ 64 - 1, 66⟩, ⟨1, 0⟩⟩]
#guard termsOf (Wide.decodeWideBytes (oneRow "18446744073709551615 66 1 0\n")) ==
  termsOf (decodeBytes (oneRow "18446744073709551615 66 1 0\n"))
-- The even key 2^64 is beyond the word range but not canonical.
#guard errorOf (decodeBytes (oneRow "18446744073709551616 66 1 0\n")) == some .capacity
#guard errorOf (Wide.decodeWideBytes (oneRow "18446744073709551616 66 1 0\n")) == some .invalidWire
-- Rows are read in order, so the first row's refusal wins in both decoders.
#guard errorOf (decodeBytes (twoRows "2 66 1 0\n" "1 1000001 1 0\n")) == some .invalidWire
#guard errorOf (Wide.decodeWideBytes (twoRows "2 66 1 0\n" "1 1000001 1 0\n")) == some .invalidWire
#guard errorOf (decodeBytes (twoRows "1 2 9223372036854775808 0\n" "garbage\n")) == some .capacity
#guard errorOf (Wide.decodeWideBytes (twoRows "1 2 9223372036854775808 0\n" "garbage\n")) ==
  some .capacity

-- Accepted wide bytes are re-encoded exactly.
private def reencodes (wire : ByteArray) : Bool :=
  match Wide.decodeWideBytes wire with
  | .ok scalar => (encodeBytes scalar).data == wire.data
  | .error _ => false

#guard reencodes (oneRow (toString (2 ^ 65 - 1) ++ " 66 -1 0\n"))
#guard reencodes (oneRow (toString (2 ^ 2047 - 1) ++ " 2048 -1 0\n"))

-- Checked wide scalars decode from their own encoding.
private def roundTrips (terms : List Term) : Bool :=
  match Wide.checkedTerms terms with
  | .ok scalar => termsOf (Wide.decodeWideBytes (encodeBytes scalar)) == some scalar.terms
  | .error _ => false

#guard roundTrips [⟨⟨1, 2⟩, ⟨1, 0⟩⟩, ⟨⟨2 ^ 65 + 1, 67⟩, ⟨-3, 1⟩⟩]
#guard roundTrips [⟨⟨2 ^ 2047 - 1, 2048⟩, ⟨-1, 0⟩⟩]
#guard (Wide.decodeWideBytes (encodeBytes one)).toOption == some one

-- The wide phase arithmetic (`RInfScalar/WidePhase.lean`), restated with its exact statements.
example (left right : Phase) (aligned : left.exponent ≤ right.exponent) :
    phaseOrder left right =
      compare (left.numerator <<< (right.exponent - left.exponent)) right.numerator :=
  Wide.order_compare_shifted left right aligned
example (left right : Phase) (aligned : right.exponent ≤ left.exponent) :
    phaseOrder left right =
      (compare (right.numerator <<< (left.exponent - right.exponent)) left.numerator).swap :=
  Wide.order_compare_shifted_reversed left right aligned
example (left right : Phase) (leftNonzero : left.numerator ≠ 0)
    (aligned : left.exponent ≤ right.exponent)
    (leading : (left.numerator.log2 : Int) + 1 - left.exponent =
      (right.numerator.log2 : Int) + 1 - right.exponent) :
    right.exponent - left.exponent < right.numerator.log2 + 1 ∧
      left.numerator <<< (right.exponent - left.exponent) < 2 ^ (right.numerator.log2 + 1) :=
  Wide.comparison_shift_fits left right leftNonzero aligned leading
example (n : Int) (e : Nat) (result : Phase × Bool) (accepted : Wide.reduceSigned n e = .ok result) :
    result.1.valid = true ∧
      ∃ reduced : Coefficient, reduced.exponent ≤ maxExponent ∧
        (∃ shift : Nat, reduced.exponent + shift = e ∧ reduced.numerator * (2 : Int) ^ shift = n) ∧
        Wide.turnNumerator result reduced.exponent = reduced.numerator % (2 : Int) ^ reduced.exponent :=
  Wide.reduceSigned_sound n e result accepted
example (n : Int) (e : Nat) (result : Phase × Bool) (accepted : Wide.reduceSigned n e = .ok result) :
    Wide.turnNumeratorAt result e = n % (2 : Int) ^ e :=
  Wide.reduceSigned_at_input_exponent n e result accepted
example (n : Int) (e : Nat) (result : Phase × Bool) (accepted : Wide.reduceSigned n e = .ok result) :
    result.1.exponent ≤ e :=
  Wide.reduceSigned_exponent_le n e result accepted
example (n : Int) (exponent : Nat) (result : Phase × Bool)
    (word : -((2 : Int) ^ 127) ≤ n ∧ n < (2 : Int) ^ 127)
    (accepted : phaseReductionReference n exponent = .ok result) :
    Wide.reduceSigned n exponent = .ok result :=
  Wide.reduceSigned_of_word n exponent result word accepted
example (left right : Phase) (result : Phase × Bool) (accepted : Wide.phaseProduct left right = .ok result) :
    let exponent := max left.exponent right.exponent
    result.1.valid = true ∧ result.1.exponent ≤ exponent ∧
      Wide.turnNumeratorAt result exponent =
        ((left.numerator : Int) * (2 : Int) ^ (exponent - left.exponent) +
          (right.numerator : Int) * (2 : Int) ^ (exponent - right.exponent)) % (2 : Int) ^ exponent :=
  Wide.phaseProduct_sound left right result accepted
example (left right : Phase) : Wide.phaseProduct left right = Wide.phaseProduct right left :=
  Wide.phaseProduct_comm left right
example (phase : Phase) (valid : phase.valid = true) (nonzero : phase.numerator ≠ 0) :
    (Wide.reflect phase).exponent = phase.exponent ∧ (Wide.reflect phase).numerator ≠ 0 ∧
      (Wide.reflect phase).numerator + phase.numerator = 2 ^ (phase.exponent - 1) :=
  Wide.reflect_coordinates phase valid nonzero
example (phase : Phase) (valid : phase.valid = true) : (Wide.reflect phase).valid = true :=
  Wide.reflect_valid phase valid
example (phase : Phase) (valid : phase.valid = true) : Wide.reflect (Wide.reflect phase) = phase :=
  Wide.reflect_involutive phase valid
example (phase : Phase) (valid : phase.valid = true) (nonzero : phase.numerator ≠ 0) :
    Wide.turnNumerator (Wide.reflect phase, true) phase.exponent =
      -(phase.numerator : Int) % (2 : Int) ^ phase.exponent :=
  Wide.reflect_negated_turn phase valid nonzero
example (terms : List Term) (valid : ∀ term ∈ terms, term.phase.valid = true)
    (ordered : terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt)) :
    Wide.conjugateTerms (Wide.conjugateTerms terms) = terms :=
  Wide.conjugateTerms_involutive terms valid ordered
example (scalar result : Scalar) (accepted : Wide.checkedConj scalar = .ok result) :
    result.terms = Wide.conjugateTerms scalar.terms :=
  Wide.checkedConj_terms scalar result accepted
example (scalar result : Scalar) (accepted : Wide.checkedConj scalar = .ok result) :
    result.Canonical :=
  Wide.checkedConj_canonical scalar result accepted
example (input intermediate result : Scalar)
    (valid : ∀ term ∈ input.terms, term.phase.valid = true)
    (ordered : input.terms.Pairwise (fun a b => phaseOrder a.phase b.phase = .lt))
    (first : Wide.checkedConj input = .ok intermediate)
    (second : Wide.checkedConj intermediate = .ok result) :
    result.terms = input.terms :=
  Wide.checkedConj_involutive input intermediate result valid ordered first second
example (left right product : Term) (accepted : Wide.termProduct left right = .ok (some product)) :
    ∃ negative, Wide.phaseProduct left.phase right.phase = .ok (product.phase, negative) ∧
      ∃ shift, product.coefficient.exponent + shift = left.coefficient.exponent + right.coefficient.exponent ∧
        product.coefficient.numerator * (2 : Int) ^ shift =
          if negative then -(left.coefficient.numerator * right.coefficient.numerator)
          else left.coefficient.numerator * right.coefficient.numerator :=
  Wide.termProduct_coordinates left right product accepted
example (left right result : Scalar) (accepted : Wide.checkedMul left right = .ok result) :
    result.Canonical :=
  Wide.checkedMul_canonical left right result accepted
example (n : Int) (exponent : Nat) (scalar : Scalar) (computed : Wide.checkedPhase n exponent = .ok scalar) :
    scalar.terms.length ≤ maxTerms ∧ scalar.Canonical ∧ ∀ term ∈ scalar.terms, Wide.TermValid term :=
  Wide.checkedPhase_profile n exponent scalar computed

-- The phase-computation check (`RInfScalar/PhaseComputation.lean`). The `rfl` pin fails if
-- `Request.exact` ever binds the word `checkedPhase` instead of the wide one.
example (r : Wide.PhaseComputation.Request) :
    r.exact = Wide.checkedPhase (if r.inverse then -Int.ofNat r.numerator else Int.ofNat r.numerator)
      r.exponent :=
  rfl
example (request : Wide.PhaseComputation.Request) (result : Wide.PhaseComputation.Verified request) :
    request.exact = .ok result.scalar ∧ request.proposed = encodeBytes result.scalar :=
  Wide.PhaseComputation.verify_ok request result
example (request : Wide.PhaseComputation.Request) (error : Error)
    (refused : Wide.PhaseComputation.verify request = .error error) :
    request.exact = .error error ∨ ∃ reference, request.exact = .ok reference ∧
      (Wide.decodeWideBytes request.proposed = .error error ∨ (error = .invalidWire ∧
        ∃ observed, Wide.decodeWideBytes request.proposed = .ok observed ∧
          observed.terms ≠ reference.terms)) :=
  Wide.PhaseComputation.verify_error request error refused
example (request : Wide.PhaseComputation.Request) (scalar : Scalar) (computed : request.exact = .ok scalar)
    (proposal : request.proposed = encodeBytes scalar) (bytes : (encodeBytes scalar).size ≤ 256 * 1024) :
    ∃ result, Wide.PhaseComputation.verify request = .ok result ∧ result.scalar = scalar :=
  Wide.PhaseComputation.verify_complete request scalar computed proposal bytes

-- z = `Wide.checkedPhase 1 66` and its conjugate, whose key 2^65 - 1 is wide.
private def z : Except Error Scalar := Wide.checkedPhase 1 66

private def zbar : Option Scalar :=
  match z.bind Wide.checkedConj with
  | .ok scalar => some scalar
  | .error _ => none

#guard termsOf z == some [⟨⟨1, 66⟩, ⟨1, 0⟩⟩]
#guard termsOf (z.bind Wide.checkedConj) == some [⟨⟨2 ^ 65 - 1, 66⟩, ⟨-1, 0⟩⟩]
#guard termsOf ((z.bind Wide.checkedConj).bind Wide.checkedConj) == termsOf z
-- A key of more than 128 bits after the half-turn reduction.
#guard termsOf (Wide.checkedPhase (-(2 ^ 131 + 1)) 134) == some [⟨⟨2 ^ 133 - 2 ^ 131 - 1, 134⟩, ⟨-1, 0⟩⟩]
#guard Wide.maxWideWorkBits == 33554432
-- Both constructors refuse an exponent beyond `maxExponent`.
#guard errorOf (Wide.checkedPhase 1 (maxExponent + 1)) == some .capacity
#guard errorOf (checkedPhase 1 (maxExponent + 1)) == some .capacity
-- z times its conjugate is one.
#guard (zbar.map fun conjugate => termsOf (z.bind fun phase => Wide.checkedMul phase conjugate)) ==
  some (some one.terms)

-- On word inputs, including even numerators that the reduction cancels, the wide constructor agrees
-- with the word constructor.
private def agreesOnWord (n : Int) (exponent : Nat) : Bool :=
  match termsOf (Wide.checkedPhase n exponent) with
  | some terms => termsOf (checkedPhase n exponent) == some terms
  | none => false

#guard agreesOnWord 1 66
#guard agreesOnWord (-1) 1
#guard agreesOnWord 3 0
#guard agreesOnWord 12 5
#guard agreesOnWord (-(2 ^ 100)) 120
#guard agreesOnWord (2 ^ 64 - 1) 66

-- The exact conjugate proposal is accepted; z proposed for the same inverse request is refused.
private def acceptsConjugate : Bool :=
  match zbar with
  | some conjugate =>
    (Wide.PhaseComputation.verify ⟨true, 1, 66, encodeBytes conjugate⟩).toOption.map (·.scalar.terms) ==
      some conjugate.terms
  | none => false

private def refusesPhaseForConjugate : Bool :=
  match z with
  | .ok phase => errorOf (Wide.PhaseComputation.verify ⟨true, 1, 66, encodeBytes phase⟩) == some .invalidWire
  | .error _ => false

#guard acceptsConjugate
#guard refusesPhaseForConjugate
-- Recomputation is checked first: the empty proposal alone would be refused with `invalidWire`.
#guard errorOf (Wide.decodeWideBytes ByteArray.empty) == some .invalidWire
#guard errorOf (Wide.PhaseComputation.verify ⟨false, 1, maxExponent + 1, ByteArray.empty⟩) == some .capacity
-- Then the proposal is decoded, which checks its length before UTF-8: these bytes are not UTF-8.
#guard errorOf (Wide.PhaseComputation.verify ⟨false, 1, 66, ⟨Array.replicate (256 * 1024 + 1) 255⟩⟩) ==
  some .capacity

-- R∞ admission (`CoefficientParadigm`): the word check first, the wide reader only after its
-- capacity refusal.
open QleisliKernel.CoefficientParadigm (RInfinityAdmission admitRInfinity)

example (wire : ByteArray) (member : CoefficientParadigm.Member .rInfinity wire)
    (word : CoefficientParadigm.check .rInfinity wire = .ok member) :
    admitRInfinity wire = .ok (.word member) :=
  CoefficientParadigm.admitRInfinity_retained wire member word
example (wire : ByteArray) (error : CoefficientParadigm.Error)
    (word : CoefficientParadigm.check .rInfinity wire = .error error)
    (retained : error ≠ .capacity) : admitRInfinity wire = .error error :=
  CoefficientParadigm.admitRInfinity_refusal wire error word retained
example (wire : ByteArray) (admitted : RInfinityAdmission wire) :
    Wide.decodeWideBytes wire = .ok admitted.scalar :=
  CoefficientParadigm.admitRInfinity_scalar wire admitted
example (wire : ByteArray) (scalar : Scalar) (decoded : Wide.decodeWideBytes wire = .ok scalar) :
    ∃ admitted, admitRInfinity wire = .ok admitted ∧ admitted.scalar = scalar :=
  CoefficientParadigm.admitRInfinity_complete wire scalar decoded

/-- Whether an admission is wide, and its terms; `none` for a refusal. -/
private def admissionKind {wire : ByteArray}
    (result : Except CoefficientParadigm.Error (RInfinityAdmission wire)) :
    Option (Bool × List Term) :=
  match result with
  | .ok (.word member) => some (false, member.scalar.terms)
  | .ok (.wide member) => some (true, member.scalar.terms)
  | .error _ => none

-- 2^64 + 1 is admitted wide; 2^64 - 1 stays a word member.
#guard admissionKind (admitRInfinity (oneRow "18446744073709551617 66 1 0\n")) ==
  some (true, [⟨⟨2 ^ 64 + 1, 66⟩, ⟨1, 0⟩⟩])
#guard admissionKind (admitRInfinity (oneRow "18446744073709551615 66 1 0\n")) ==
  some (false, [⟨⟨2 ^ 64 - 1, 66⟩, ⟨1, 0⟩⟩])
-- The even key 2^64 is malformed after the word capacity refusal. The counterexample's even
-- first row is malformed for the word check already. A wide exponent keeps capacity.
#guard errorOf (admitRInfinity (oneRow "18446744073709551616 66 1 0\n")) == some .malformed
#guard errorOf (admitRInfinity (twoRows "2 66 1 0\n" "1 1000001 1 0\n")) == some .malformed
#guard errorOf (admitRInfinity (oneRow "18446744073709551617 1000001 1 0\n")) == some .capacity

-- The sparse control arithmetic (`Hierarchical.SparseControlAccess`, #823 C1 and C2).
section
open QleisliKernel.Hierarchical QleisliKernel.Hierarchical.Artifact
open QleisliKernel.Hierarchical.ControlAccess (LeafReader Request controlledAxes)

-- C1, restated through its public projection at an arbitrary arithmetic.
example {arithmetic : SparseControlAccess.Arithmetic} (leaf : LeafReader) (artifact : Artifact)
    (request : Request) (actual : SparseControlAccess.Matrix) (work left : Nat)
    (ok : (SparseControlAccess.check leaf arithmetic artifact request).run work =
      (.ok actual,left)) :
    ∃ root middle, artifact.definitions[request.root]? = some root ∧
      request.matches root.interface = true ∧
      (SparseControlAccess.checkMatrix (Ports.wireCount root.interface.inputs) actual
        (controlledAxes request.controls root.interface.inputs)).run middle = (.ok (),left) ∧
      SparseControlAccess.PreservesSectors actual
        (controlledAxes request.controls root.interface.inputs) := by
  obtain ⟨root,_,middle,present,matched,_,sector,preserved⟩ :=
    SparseControlAccess.check_bound leaf artifact request actual work left ok
  exact ⟨root,middle,present,matched,sector,preserved⟩
-- C2.
example (leaf : LeafReader) (artifact : Artifact) (request : Request) (work : Nat)
    (word : ((SparseControlAccess.check leaf .word artifact request).run work).1 ≠
      .error .limit) :
    (SparseControlAccess.check leaf .wideFallback artifact request).run work =
      (SparseControlAccess.check leaf .word artifact request).run work :=
  SparseControlAccess.wideFallback_retains_word leaf artifact request work word

private def ph (j : Int) (k : Nat) : Scalar :=
  match checkedPhase j k with | .ok s => s | .error _ => zero
private def wph (j : Int) (k : Nat) : Scalar :=
  match Wide.checkedPhase j k with | .ok s => s | .error _ => zero

-- Word arithmetic refuses i times the 2^-100 turn; the fallback computes it exactly and keeps
-- every word result.
#guard errorOf (SparseControlAccess.Arithmetic.multiply .word (ph 1 2) (ph 1 100)) ==
  some .capacity
#guard termsOf (SparseControlAccess.Arithmetic.multiply .wideFallback (ph 1 2) (ph 1 100)) ==
  termsOf (Wide.checkedMul (ph 1 2) (ph 1 100))
#guard termsOf (SparseControlAccess.Arithmetic.multiply .wideFallback (ph 1 2) (ph 1 100)) ==
  some [⟨⟨2 ^ 98 + 1, 100⟩, ⟨1, 0⟩⟩]
#guard termsOf (SparseControlAccess.Arithmetic.multiply .wideFallback (ph 1 2) (ph 1 3)) ==
  termsOf (checkedMul (ph 1 2) (ph 1 3))
-- The declared surcharges are `WidePhase`'s metered work.
#guard SparseControlAccess.conjugateSurcharge (ph 1 66).terms == 65
#guard SparseControlAccess.productSurcharge (wph (-1) 66).terms (ph 1 2).terms ==
  Wide.phaseProductWork ⟨2 ^ 65 - 1, 66⟩ ⟨1, 2⟩
#guard SparseControlAccess.productSurcharge (wph (-1) 66).terms (ph 1 2).terms == 66

end

end QleisliKernel.Tests.WideScalar
