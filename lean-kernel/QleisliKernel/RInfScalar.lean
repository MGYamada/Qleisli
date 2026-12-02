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

private def normalize (numerator : Int) (exponent : Nat) : Coefficient :=
  match exponent with
  | 0 => ⟨numerator, 0⟩
  | exponent + 1 =>
    if numerator = 0 then ⟨0, 0⟩
    else if numerator % 2 = 0 then normalize (numerator / 2) exponent
    else ⟨numerator, exponent + 1⟩

/-- Scaling the normalized numerator to the original dyadic denominator recovers the input. -/
private theorem normalize_value (numerator : Int) (exponent : Nat) :
    ∃ shift : Nat, (normalize numerator exponent).exponent + shift = exponent ∧
      (normalize numerator exponent).numerator * (2 : Int) ^ shift = numerator := by
  induction exponent generalizing numerator with
  | zero => exact ⟨0, rfl, by simp [normalize]⟩
  | succ exponent ih =>
    by_cases zero : numerator = 0
    · subst numerator
      exact ⟨exponent + 1, by simp [normalize], by simp [normalize]⟩
    by_cases even : numerator % 2 = 0
    · obtain ⟨shift, hexponent, hvalue⟩ := ih (numerator / 2)
      refine ⟨shift + 1, ?_, ?_⟩
      · simp only [normalize, zero, even, if_false, if_true]
        omega
      · simp only [normalize, zero, even, if_false, if_true, Int.pow_succ,
          ← Int.mul_assoc, hvalue]
        omega
    · exact ⟨0, by simp [normalize, zero, even], by simp [normalize, zero, even]⟩

private def Coefficient.add (a b : Coefficient) : Except Error (Option Coefficient) := do
  let exponent := max a.exponent b.exponent
  let sa := exponent - a.exponent
  let sb := exponent - b.exponent
  if sa > 63 || sb > 63 then throw .capacity
  let sum := normalize (a.numerator * 2 ^ sa + b.numerator * 2 ^ sb) exponent
  if sum.numerator == 0 then return none
  if !coefficientFits sum.numerator then throw .capacity
  return some sum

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

private def parseTerms (lines : List String) (previous : Option Phase) (acc : List Term) :
    Except Error (List Term) :=
  match lines with
  | [] => .ok acc.reverse
  | line :: rest => do
    let term ← parseTerm line
    if previous.any (fun phase => phaseOrder phase term.phase != .lt) then throw .invalidWire
    parseTerms rest (some term.phase) (term :: acc)

def decode (wire : String) : Except Error Scalar := do
  if wire.utf8ByteSize > maxWireBytes then throw .capacity
  if !wire.endsWith "\n" then throw .invalidWire
  let version :: countField :: lines := (wire.dropEnd 1).toString.splitOn "\n" | throw .invalidWire
  if version != wireVersion then throw .invalidWire
  let count ← unsigned countField
  if count > maxTerms then throw .capacity
  if lines.length != count then throw .invalidWire
  return ⟨← parseTerms lines none []⟩

def encode (scalar : Scalar) : String :=
  let header := s!"{wireVersion}\n{scalar.terms.length}\n"
  String.join (header :: scalar.terms.map fun ⟨phase, coeff⟩ =>
    s!"{phase.numerator} {phase.exponent} {coeff.numerator} {coeff.exponent}\n")

private def merge (left right : List Term) (acc : List Term) : Except Error (List Term) :=
  match left, right with
  | [], rest | rest, [] => .ok (acc.reverse ++ rest)
  | a :: as, b :: bs =>
    match phaseOrder a.phase b.phase with
    | .lt => merge as (b :: bs) (a :: acc)
    | .gt => merge (a :: as) bs (b :: acc)
    | .eq => do
      let sum ← a.coefficient.add b.coefficient
      match sum with
      | some coefficient => merge as bs (⟨a.phase, coefficient⟩ :: acc)
      | none => merge as bs acc
termination_by left.length + right.length

def checkedAdd (a b : Scalar) : Except Error Scalar := do
  let terms ← merge a.terms b.terms []
  if terms.length > maxTerms then throw .capacity
  return ⟨terms⟩

end QleisliKernel.RInfScalar
