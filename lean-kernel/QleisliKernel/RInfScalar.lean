import Init.Omega

/-! Bounded sparse exact scalar arithmetic and transport.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.RInfScalar

inductive Error where
  | invalidWire | capacity
  deriving BEq, Repr

private def wireVersion := "rinfty-sparse-v1"
private def maxExponent := 1000000
private def maxTerms := 4096
private def maxWireBytes := 256 * 1024
private def signedLimit : Int := 2 ^ 63
private def unsignedLimit : Nat := 2 ^ 64

structure Phase where
  numerator : Nat
  exponent : Nat
  deriving BEq, Repr

structure Coefficient where
  numerator : Int
  exponent : Nat
  deriving BEq, Repr

structure Term where
  phase : Phase
  coefficient : Coefficient
  deriving BEq, Repr

private def coefficientFits (n : Int) : Bool := -signedLimit ≤ n && n < signedLimit

private def phaseOrder (a b : Phase) : Ordering :=
  if a.numerator == 0 || b.numerator == 0 then compare a.numerator b.numerator
  else
    let left := (Int.ofNat a.numerator.log2) - a.exponent
    let right := (Int.ofNat b.numerator.log2) - b.exponent
    match compare left right with
    | .eq =>
      let exponent := max a.exponent b.exponent
      compare (a.numerator <<< (exponent - a.exponent)) (b.numerator <<< (exponent - b.exponent))
    | order => order

private def Phase.valid (phase : Phase) : Bool :=
  if phase.numerator == 0 then phase.exponent == 0
  else phase.numerator % 2 == 1 && phase.numerator.log2 + 1 < phase.exponent

private def Coefficient.valid (coefficient : Coefficient) : Bool :=
  coefficient.numerator != 0 && (coefficient.exponent == 0 || coefficient.numerator % 2 != 0)

private def normalize (fuel : Nat) (numerator : Int) (exponent : Nat) : Coefficient :=
  Nat.rec (motive := fun _ => Int → Nat → Coefficient) (fun n e => ⟨n, e⟩)
    (fun _ next n e =>
      if n = 0 then ⟨0, 0⟩
      else if e = 0 then ⟨n, 0⟩
      else if n % 2 = 0 then next (n / 2) (e - 1)
      else ⟨n, e⟩) fuel numerator exponent

private theorem normalize_zero (n : Int) (e : Nat) : normalize 0 n e = ⟨n, e⟩ := rfl

private theorem normalize_succ (fuel : Nat) (n : Int) (e : Nat) :
    normalize (fuel + 1) n e =
      (if n = 0 then ⟨0, 0⟩
       else if e = 0 then ⟨n, 0⟩
       else if n % 2 = 0 then normalize fuel (n / 2) (e - 1)
       else ⟨n, e⟩) := rfl

/-- Scaling the normalized numerator to the original dyadic denominator recovers the input. -/
private theorem normalize_value (fuel : Nat) (numerator : Int) (exponent : Nat) :
    ∃ shift : Nat, (normalize fuel numerator exponent).exponent + shift = exponent ∧
      (normalize fuel numerator exponent).numerator * (2 : Int) ^ shift = numerator := by
  induction fuel generalizing numerator exponent with
  | zero => exact ⟨0, rfl, by simp [normalize_zero]⟩
  | succ fuel ih =>
    by_cases zero : numerator = 0
    · subst numerator
      exact ⟨exponent, by simp [normalize_succ], by simp [normalize_succ]⟩
    by_cases integer : exponent = 0
    · exact ⟨0, by simp [normalize_succ, zero, integer], by simp [normalize_succ, zero, integer]⟩
    by_cases even : numerator % 2 = 0
    · obtain ⟨shift, hexponent, hvalue⟩ := ih (numerator / 2) (exponent - 1)
      refine ⟨shift + 1, ?_, ?_⟩
      · simp only [normalize_succ, zero, integer, even, ite_false, ite_true]
        omega
      · simp only [normalize_succ, zero, integer, even, ite_false, ite_true, Int.pow_succ,
          ← Int.mul_assoc, hvalue]
        omega
    · exact ⟨0, by simp [normalize_succ, zero, integer, even],
        by simp [normalize_succ, zero, integer, even]⟩

private def Coefficient.add (a b : Coefficient) : Except Error (Option Coefficient) := do
  let exponent := max a.exponent b.exponent
  let sa := exponent - a.exponent
  let sb := exponent - b.exponent
  if sa > 63 || sb > 63 then throw .capacity
  -- Signed 64-bit numerators shifted by at most 63 bits fit the 128-step budget.
  let sum := normalize 128 (a.numerator * 2 ^ sa + b.numerator * 2 ^ sb) exponent
  if sum.numerator == 0 then return none
  if !coefficientFits sum.numerator || !sum.valid then throw .capacity
  return some sum

private theorem Coefficient.add_value (a b c : Coefficient)
    (h : a.add b = .ok (some c)) :
    let e := max a.exponent b.exponent
    ∃ shift : Nat, c.exponent + shift = e ∧
      c.numerator * (2 : Int) ^ shift =
        a.numerator * 2 ^ (e - a.exponent) + b.numerator * 2 ^ (e - b.exponent) ∧
      (c.exponent ≠ 0 → c.numerator % 2 ≠ 0) := by
  simp only [Coefficient.add] at h
  split at h
  · contradiction
  · simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp at h
    · split at h
      · contradiction
      · rename_i valid
        injection h with h
        injection h with h
        subst c
        obtain ⟨shift, hexp, hnum⟩ := normalize_value 128
          (a.numerator * 2 ^ (max a.exponent b.exponent - a.exponent) +
           b.numerator * 2 ^ (max a.exponent b.exponent - b.exponent))
          (max a.exponent b.exponent)
        refine ⟨shift, hexp, hnum, ?_⟩
        intro noninteger even
        exact valid (by simp [Coefficient.valid, noninteger, even])

private theorem Coefficient.add_zero (a b : Coefficient)
    (h : a.add b = .ok none) :
    let e := max a.exponent b.exponent
    a.numerator * 2 ^ (e - a.exponent) + b.numerator * 2 ^ (e - b.exponent) = 0 := by
  simp only [Coefficient.add] at h
  split at h
  · contradiction
  · simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i zero
      obtain ⟨shift, _, hnum⟩ := normalize_value 128
        (a.numerator * 2 ^ (max a.exponent b.exponent - a.exponent) +
         b.numerator * 2 ^ (max a.exponent b.exponent - b.exponent))
        (max a.exponent b.exponent)
      simp only [beq_iff_eq] at zero
      simpa [zero] using hnum.symm
    · split at h
      · contradiction
      · simp at h

structure Scalar where
  private mk ::
  terms : List Term
  deriving BEq, Repr

private def unsigned (field : String) : Except Error Nat := do
  if field.isEmpty || !field.toList.all Char.isDigit || (field.startsWith "0" && field != "0") then
    throw .invalidWire
  if field.utf8ByteSize > 20 then throw .capacity
  let some n := field.toNat? | throw .invalidWire
  if n >= unsignedLimit then throw .capacity
  return n

private def signed (field : String) : Except Error Int := do
  let n ← if field.startsWith "-" then do
    let magnitude ← unsigned (field.drop 1).toString
    if magnitude == 0 then throw .invalidWire
    pure (-Int.ofNat magnitude)
  else Int.ofNat <$> unsigned field
  if !coefficientFits n then throw .capacity
  return n

private def parseTerm (line : String) : Except Error Term := do
  let [phaseNum, phaseExp, coeffNum, coeffExp] := line.splitOn " " | throw .invalidWire
  let phase := ⟨← unsigned phaseNum, ← unsigned phaseExp⟩
  let coeff := ⟨← signed coeffNum, ← unsigned coeffExp⟩
  if max phase.exponent coeff.exponent > maxExponent then throw .capacity
  if !phase.valid || !coeff.valid then throw .invalidWire
  return ⟨phase, coeff⟩

private def parseTerms (lines : List String) : Except Error (List Term) := do
  let (_, terms) ← lines.foldlM (fun (previous, acc) line => do
    let term ← parseTerm line
    if previous.any (fun phase => phaseOrder phase term.phase != .lt) then throw .invalidWire
    pure (some term.phase, term :: acc)) (none, [])
  return terms.reverse

def decode (wire : String) : Except Error Scalar := do
  if wire.utf8ByteSize > maxWireBytes then throw .capacity
  if !wire.endsWith "\n" then throw .invalidWire
  let version :: countField :: lines := (wire.dropEnd 1).toString.splitOn "\n" | throw .invalidWire
  if version != wireVersion then throw .invalidWire
  let count ← unsigned countField
  if count > maxTerms then throw .capacity
  if lines.length != count then throw .invalidWire
  return ⟨← parseTerms lines⟩

def encode (scalar : Scalar) : String :=
  let header := s!"{wireVersion}\n{scalar.terms.length}\n"
  String.join (header :: scalar.terms.map fun ⟨phase, coeff⟩ =>
    s!"{phase.numerator} {phase.exponent} {coeff.numerator} {coeff.exponent}\n")

private def merge (left right : List Term) : Except Error (List Term) := do
  let mut left := left
  let mut right := right
  let mut reversed := []
  -- Every iteration consumes a term from one or both phase-ordered supports.
  for _ in [:left.length + right.length] do
    match left, right with
    | [], _ | _, [] => break
    | a :: as, b :: bs =>
      match phaseOrder a.phase b.phase with
      | .lt =>
        left := as
        reversed := a :: reversed
      | .gt =>
        right := bs
        reversed := b :: reversed
      | .eq => do
        if let some coefficient ← a.coefficient.add b.coefficient then
          reversed := ⟨a.phase, coefficient⟩ :: reversed
        left := as
        right := bs
  return reversed.reverse ++ left ++ right

def checkedAdd (a b : Scalar) : Except Error Scalar := do
  let terms ← merge a.terms b.terms
  if terms.length > maxTerms then throw .capacity
  return ⟨terms⟩

end QleisliKernel.RInfScalar
