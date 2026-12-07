import Init.Data.Dyadic.Basic
import Init.Omega

/-! Independent exact-integer reference for the one-term phase pilot.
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
private def header := "rinfty-sparse-v1\n1\n"

def reconstruct (n : Int) (rawExponent : Nat) (negative := false) : Except Error Phase := do
  if n = 0 then return ⟨0, 0, negative⟩
  let zeros := min rawExponent n.trailingZeros
  let exponent := rawExponent - zeros
  if exponent = 0 then return ⟨0, 0, negative⟩
  if exponent > maxExponent then throw .capacity
  let (remainder, sign) := turnSplit (n / (2 : Int) ^ zeros) ((2 : Int) ^ (exponent - 1))
  return ⟨remainder.toNat, if remainder = 0 then 0 else exponent, negative != sign⟩

def Phase.conjugate (phase : Phase) : Except Error Phase :=
  reconstruct (-Int.ofNat phase.numerator) phase.exponent phase.negative

def Phase.encode (phase : Phase) : Except Error ByteArray := do
  let coefficient := if phase.negative then "-1" else "1"
  let fields := s!" {phase.exponent} {coefficient} 0\n"
  let digitLimit := maxWireBytes - header.utf8ByteSize - fields.utf8ByteSize
  -- A key of at most 3 * digitLimit bits fits because 2^3 < 10. Near the
  -- limit compare integers before rendering a potentially enormous decimal.
  if phase.numerator.log2 + 1 > 3 * digitLimit && phase.numerator ≥ 10 ^ digitLimit then
    throw .capacity
  return (header ++ toString phase.numerator ++ fields).toUTF8

private def parseNat (text : String) : Except Error Nat := do
  let some value := text.toNat? | throw .invalidWire
  if toString value != text then throw .invalidWire
  return value

def Phase.decode (bytes : ByteArray) : Except Error Phase := do
  if bytes.size > maxWireBytes then throw .capacity
  let some text := String.fromUTF8? bytes | throw .invalidWire
  let ["rinfty-sparse-v1", "1", row, ""] := text.splitOn "\n" | throw .invalidWire
  let [key, power, coefficient, "0"] := row.splitOn " " | throw .invalidWire
  let exponent ← parseNat power
  if exponent > maxExponent then throw .capacity
  let n ← parseNat key
  let negative ← match coefficient with
    | "1" => pure false
    | "-1" => pure true
    | _ => throw .invalidWire
  if n = 0 then
    if exponent != 0 then throw .invalidWire
  else if n % 2 != 1 || n.log2 + 1 ≥ exponent then throw .invalidWire
  return ⟨n, exponent, negative⟩

end PhasePilot

open PhasePilot in
def main (args : List String) : IO UInt32 := do
  let result ← match args with
    | ["construct", power, text] => pure do
      if text.utf8ByteSize > maxWireBytes then throw .capacity
      let some n := text.toInt? | throw .invalidWire
      if toString n != text then throw .invalidWire
      reconstruct n (← parseNat power)
    | [operation, path] => do
      let bytes ← IO.FS.withFile path .read fun handle => handle.read (maxWireBytes + 1).toUSize
      pure do
        let phase ← Phase.decode bytes
        match operation with
        | "round-trip" => pure phase
        | "conjugate" => phase.conjugate
        | _ => throw .invalidWire
    | _ => pure (.error .invalidWire)
  match result >>= Phase.encode with
  | .ok bytes =>
    (← IO.getStdout).write bytes
    return 0
  | .error error =>
    IO.eprintln (repr error)
    return 1
