import Init.Data.Dyadic.Basic
import Init.Omega

/-! Independent exact-integer reference for the sparse phase pilot.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace PhasePilot

def turnSplit (n half : Int) : Int × Bool :=
  let turn := n % (half * 2)
  if turn < half then (turn, false) else (turn - half, true)

/-- Reducing modulo a whole turn splits into the half-turn remainder and quotient parity. -/
theorem turnSplit_eq_halfTurn (n half : Int) (positive : 0 < half) :
    turnSplit n half = (n % half, decide (n / half % 2 = 1)) := by
  have q := congrArg (fun x : Int => half * x) (Int.emod_add_mul_ediv (n / half) 2)
  change half * ((n / half) % 2 + 2 * ((n / half) / 2)) = half * (n / half) at q
  rw [Int.mul_add, ← Int.mul_assoc] at q
  have h₁ := Int.emod_add_mul_ediv n half
  have h₂ := Int.emod_add_mul_ediv n (half * 2)
  rw [← Int.ediv_ediv_of_nonneg (Int.le_of_lt positive)] at h₂
  have split : n % (half * 2) = n % half + half * (n / half % 2) := by omega
  have lo := Int.emod_nonneg n (Int.ne_of_gt positive)
  have hi := Int.emod_lt_of_pos n positive
  rcases (n / half).emod_two_eq with parity | parity
  · simp [turnSplit, split, parity, hi]
  · have larger : ¬ n % half + half < half := by omega
    simp [turnSplit, split, parity, larger]

inductive Error where
  | invalidWire | capacity
  deriving Repr

structure Phase where
  numerator : Nat
  exponent : Nat
  negative : Bool
  deriving BEq

def maxExponent := 1000000
def maxWireBytes := 256 * 1024

def reconstruct (n : Int) (rawExponent : Nat) (negative := false) : Except Error Phase := do
  if n = 0 then return ⟨0, 0, negative⟩
  let zeros := min rawExponent n.trailingZeros
  let exponent := rawExponent - zeros
  if exponent = 0 then return ⟨0, 0, negative⟩
  if exponent > maxExponent then throw .capacity
  let (remainder, sign) := turnSplit (n / (2 : Int) ^ zeros) ((2 : Int) ^ (exponent - 1))
  return ⟨remainder.toNat, if remainder = 0 then 0 else exponent, negative != sign⟩

/-- Scaling a dyadic numerator to a common exponent preserves its coordinate. -/
theorem alignedCoordinate (numerator source target : Nat) (fits : source ≤ target) :
    (numerator <<< (target - source)) * 2 ^ source = numerator * 2 ^ target := by
  rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel fits]

/-- Aligned integer addition gives the sum over the original product denominator. -/
theorem alignedSum (a b ae be exponent : Nat) (left : ae ≤ exponent) (right : be ≤ exponent) :
    (((a <<< (exponent - ae)) + (b <<< (exponent - be))) * 2 ^ ae) * 2 ^ be =
      (a * 2 ^ be + b * 2 ^ ae) * 2 ^ exponent := by
  rw [Nat.add_mul, Nat.add_mul]
  calc
    _ = ((a <<< (exponent - ae)) * 2 ^ ae) * 2 ^ be +
        ((b <<< (exponent - be)) * 2 ^ be) * 2 ^ ae := by ac_rfl
    _ = _ := by rw [alignedCoordinate _ _ _ left, alignedCoordinate _ _ _ right, Nat.add_mul]; ac_rfl

structure Coefficient where
  numerator : Int
  exponent : Nat

structure Term where
  phase : Phase
  coefficient : Coefficient

abbrev Scalar := List Term

def maxTerms := 4096
def maxPairs := 1000000
def maxWideBits := maxWireBytes * 128

def order (left right : Phase) : Ordering :=
  if left.numerator == 0 || right.numerator == 0 then compare left.numerator right.numerator
  else
    let exponent := max left.exponent right.exponent
    compare (left.numerator <<< (exponent - left.exponent))
      (right.numerator <<< (exponent - right.exponent))

def coefficientFits (n : Int) : Bool := -(2 : Int) ^ 63 ≤ n && n < (2 : Int) ^ 63

def reduceCoefficient (n : Int) (e : Nat) : Except Error (Option Coefficient) := do
  if n = 0 then return none
  let cancelled := min e n.trailingZeros
  let n := n / 2 ^ cancelled
  let e := e - cancelled
  if !coefficientFits n || e > maxExponent then throw .capacity
  return some ⟨n, e⟩

def addCoefficient (a b : Coefficient) : Except Error (Option Coefficient) := do
  let exponent := max a.exponent b.exponent
  let left := exponent - a.exponent
  let right := exponent - b.exponent
  if left > 63 || right > 63 then throw .capacity
  reduceCoefficient (a.numerator * 2 ^ left + b.numerator * 2 ^ right) exponent

def insert (term : Term) : Scalar → Except Error Scalar
  | [] => pure [term]
  | first :: rest =>
    match order term.phase first.phase with
    | .lt => pure (term :: first :: rest)
    | .eq => do
      return match ← addCoefficient first.coefficient term.coefficient with
        | some coefficient => { first with coefficient } :: rest
        | none => rest
    | .gt => return first :: (← insert term rest)

def add (left right : Scalar) : Except Error Scalar := do
  let result ← right.foldlM (fun terms term => insert term terms) left
  if result.length > maxTerms then throw .capacity
  return result

def productPhase (left right : Phase) (bits : Nat) : Except Error (Phase × Nat) := do
  if left.numerator = 0 || right.numerator = 0 then
    let operand := if left.numerator = 0 then right else left
    let width := if operand.numerator < 2 ^ 64 then 0 else operand.numerator.log2 + 1
    if width > bits then throw .capacity
    return (operand, bits - width)
  let exponent := max left.exponent right.exponent
  let leftShift := exponent - left.exponent
  let rightShift := exponent - right.exponent
  let leftWidth := left.numerator.log2 + 1 + leftShift
  let rightWidth := right.numerator.log2 + 1 + rightShift
  let width := max leftWidth rightWidth + 1
  if left.numerator < 2 ^ 64 && right.numerator < 2 ^ 64 && width ≤ 129 then
    let sum := (left.numerator <<< leftShift) + (right.numerator <<< rightShift)
    if sum < 2 ^ 128 then return (← reconstruct (Int.ofNat sum) exponent, bits)
  if width > bits then throw .capacity
  let a := left.numerator <<< leftShift
  let b := right.numerator <<< rightShift
  return (← reconstruct (Int.ofNat (a + b)) exponent, bits - width)

def multiply (left right : Scalar) : Except Error Scalar := do
  if left.length * right.length > maxPairs then throw .capacity
  let mut terms := []
  let mut bits := maxWideBits
  for a in left do
    for b in right do
      let (phase, remaining) ← productPhase a.phase b.phase bits
      bits := remaining
      let numerator := a.coefficient.numerator * b.coefficient.numerator
      let coefficient ← reduceCoefficient (if phase.negative then -numerator else numerator)
        (a.coefficient.exponent + b.coefficient.exponent)
      if let some c := coefficient then
        terms ← insert ⟨{ phase with negative := false }, c⟩ terms
        if terms.length > maxTerms then throw .capacity
  return terms

def conjugate (scalar : Scalar) : Except Error Scalar := do
  let mut terms := []
  let mut bits := maxWideBits
  for term in scalar do
    if term.phase.exponent > 65 then
      let width := term.phase.exponent - 1
      if width > bits then throw .capacity
      bits := bits - width
    let phase ← reconstruct (-Int.ofNat term.phase.numerator) term.phase.exponent
    let numerator := if phase.negative then -term.coefficient.numerator else term.coefficient.numerator
    if !coefficientFits numerator then throw .capacity
    terms ← insert ⟨{ phase with negative := false }, { term.coefficient with numerator }⟩ terms
  return terms

private def parseNat (text : String) : Except Error Nat := do
  let some value := text.toNat? | throw .invalidWire
  if toString value != text then throw .invalidWire
  return value

private def parseInt (text : String) : Except Error Int := do
  let some value := text.toInt? | throw .invalidWire
  if toString value != text then throw .invalidWire
  return value

def decode (bytes : ByteArray) : Except Error Scalar := do
  if bytes.size > maxWireBytes then throw .capacity
  let some text := String.fromUTF8? bytes | throw .invalidWire
  let "rinfty-sparse-v1" :: count :: rows := text.splitOn "
" | throw .invalidWire
  let count ← parseNat count
  if count > maxTerms then throw .capacity
  let mut lines := rows
  let mut terms : Scalar := []
  for _ in [:count] do
    let row :: remaining := lines | throw .invalidWire
    lines := remaining
    let [key, power, coefficient, scale] := row.splitOn " " | throw .invalidWire
    let n ← parseNat key
    let e ← parseNat power
    let c ← parseInt coefficient
    let ce ← parseNat scale
    if e > maxExponent || ce > maxExponent || !coefficientFits c then throw .capacity
    if n = 0 then
      if e != 0 then throw .invalidWire
    else if n % 2 != 1 || n.log2 + 1 ≥ e then throw .invalidWire
    if c = 0 || (ce != 0 && c % 2 = 0) then throw .invalidWire
    let p : Phase := ⟨n, e, false⟩
    if let previous :: _ := terms then
      if order previous.phase p != .lt then throw .invalidWire
    terms := ⟨p, ⟨c, ce⟩⟩ :: terms
  if lines != [""] then throw .invalidWire
  return terms.reverse

def encode (scalar : Scalar) : Except Error ByteArray := do
  let mut wire := s!"rinfty-sparse-v1
{scalar.length}
".toUTF8
  for term in scalar do
    let fields := s!" {term.phase.exponent} {term.coefficient.numerator} {term.coefficient.exponent}
".toUTF8
    let digitLimit := maxWireBytes - (wire.size + fields.size)
    let n := term.phase.numerator
    if digitLimit = 0 || (n.log2 + 1 > 3 * digitLimit && n ≥ 10 ^ digitLimit) then
      throw .capacity
    wire := wire ++ (toString n).toUTF8 ++ fields
  return wire

def read (path : String) : IO (Except Error Scalar) := do
  let bytes ← IO.FS.withFile path .read fun handle => handle.read (maxWireBytes + 1).toUSize
  return decode bytes

@[noinline] def measuredOperation (operation : String) (inputs : ByteArray × Scalar × Scalar) :
    Except Error ByteArray := do
  let (wire, left, right) := inputs
  let scalar ← match operation with
    | "add" => add left right
    | "multiply" => multiply left right
    | "codec" => decode wire
    | "conjugate" => conjugate left
    | _ => throw .invalidWire
  encode scalar

def measure (operation leftPath rightPath count : String) : IO UInt32 := do
  let some rounds := count.toNat? | return 1
  if rounds = 0 then return 1
  let bytes ← IO.FS.withFile leftPath .read fun handle => handle.read (maxWireBytes + 1).toUSize
  let .ok left := decode bytes | return 1
  let .ok right ← PhasePilot.read rightPath | return 1
  let inputs ← IO.mkRef (bytes, left, right)
  let mut outputBytes := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do
    let .ok output := measuredOperation operation (← inputs.get) | return 1
    outputBytes := outputBytes + output.size
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{elapsed / rounds} {outputBytes}"
  return 0

end PhasePilot

open PhasePilot in
def main (args : List String) : IO UInt32 := do
  if let ["measure", operation, left, right, count] := args then
    return ← measure operation left right count
  let result ← match args with
    | ["construct", power, text] => pure do
      if text.utf8ByteSize > maxWireBytes then throw .capacity
      let phase ← reconstruct (← parseInt text) (← parseNat power)
      return [⟨{ phase with negative := false }, ⟨if phase.negative then -1 else 1, 0⟩⟩]
    | [operation, path] => do
      let scalar ← PhasePilot.read path
      pure do
        let terms ← scalar
        match operation with
        | "round-trip" => pure terms
        | "conjugate" => conjugate terms
        | _ => throw .invalidWire
    | [operation, left, right] => do
      let left ← PhasePilot.read left
      let right ← PhasePilot.read right
      pure do
        match operation with
        | "add" => add (← left) (← right)
        | "multiply" => multiply (← left) (← right)
        | _ => throw .invalidWire
    | _ => pure (.error .invalidWire)
  match result >>= encode with
  | .ok bytes =>
    (← IO.getStdout).write bytes
    return 0
  | .error error =>
    IO.eprintln (repr error)
    return 1
