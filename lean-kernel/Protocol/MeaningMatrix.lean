import Protocol.SourceUsage
import QleisliKernel.CoefficientParadigm

/-! Exact source equations for the small unary provider fragment. They
depend on the original source recipe, never on emitted gates or matrices.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.SourceContracts
open SourceTypes SourceProviders Semantics.Exact Semantics.Finite

inductive Failure where
  | usage (reason : SourceUsage.Failure)
  | unsupported | capacity | binding | equation | missing | invalid | coefficient
  deriving BEq, DecidableEq, Repr

inductive Space where
  | unit | bit
  deriving BEq, DecidableEq, Repr

def Space.atom : Space → Atom
  | .unit => .unit
  | .bit => .bit

def space : Semantics.SymbolicBasis.Code → Except Failure Space
  | [.fixed .unit] => .ok .unit
  | [.fixed .bit] => .ok .bit
  | _ => .error .unsupported

/-- The low axis is the selector. The target can have no axes, but it
still occupies a port and contributes one exact scalar to each block. -/
inductive Operation where
  | unary (target : Space) (recipe : Recipe) (inverse : Bool)
  | select (target : Space) (zero one : Recipe)
  | cnot
  deriving BEq, DecidableEq, Repr

def Operation.ports : Operation → List Space
  | .unary target .. => [target]
  | .select target .. => [.bit,target]
  | .cnot => [.bit,.bit]

def Operation.basis (op : Operation) : Basis :=
  match op.ports with
  | [s] => [s.atom]
  | ports => .pair :: ports.map Space.atom

private def diagonal (row column : Nat) (value : Scalar) : Scalar :=
  if row == column then value else .zero

/-- Coordinates are 1, √2, i, i√2. In particular H has entries ±√2/2
and the positive eighth turn is (√2 + i√2)/2. -/
def entry (recipe : Recipe) (inverse : Bool) (row column : Nat) : Scalar :=
  match recipe with
  | .identity => diagonal row column .one
  | .hadamard =>
    ⟨.integer 0,⟨if row == 1 && column == 1 then -1 else 1,1⟩,.integer 0,.integer 0⟩
  | .phaseEighth =>
    diagonal row column ⟨.integer 0,⟨1,1⟩,.integer 0,⟨if inverse then -1 else 1,1⟩⟩

def Operation.entryAt (op : Operation) (row column : Nat) : Scalar :=
  match op with
  | .unary _ recipe inverse => entry recipe inverse row column
  | .select _ zero one =>
    if row % 2 != column % 2 then .zero
    else entry (if column % 2 == 0 then zero else one) false (row / 2) (column / 2)
  | .cnot =>
    let output := if column % 2 == 0 then column else (column + 2) % 4
    diagonal row output .one

private def table (n : Nat) (f : Nat → Nat → Scalar) : Matrix :=
  ⟨n,n,(List.range n).flatMap fun i => (List.range n).map (f i)⟩

def Operation.contract (op : Operation) : Contract :=
  let n := 2 ^ width op.basis
  let code : Encoding := ⟨op.basis,op.basis,table n (fun i j => diagonal i j .one)⟩
  ⟨code,code,table n op.entryAt⟩

def Operation.controlled (target : Space) (action : Recipe) : Operation :=
  .select target .identity action

/-- Each port has its own ordered list, including the empty list for Unit. -/
def Operation.axes (op : Operation) : List (List Nat) :=
  op.ports.zipIdx.map fun (port,i) =>
    List.range' (width ((op.ports.take i).map Space.atom)) (width [port.atom])

def coordinates (matrix : Matrix) : Except Failure (List String) :=
  matrix.entries.mapM fun value => do
    let .ok s := RInfScalar.checkedFromLegacy (CoefficientParadigm.finiteCoordinates value)
      | throw .coefficient
    return RInfScalar.encode s

/-- These profiles encode the same finite entries. A broader carrier never
widens the supported source operations. Check the actual coefficient wires. -/
def admits (domain : CoefficientParadigm.Paradigm) (wire : String) : Bool :=
  wire.utf8ByteSize ≤ 256 && (CoefficientParadigm.check domain wire.toUTF8).isOk

theorem coefficient_checked {p wire} (accepted : admits p wire = true) :
    ∃ scalar : RInfScalar.Scalar, RInfScalar.decodeBytes wire.toUTF8 = .ok scalar ∧
      scalar.Canonical ∧ CoefficientParadigm.admits p scalar = true := by
  obtain ⟨_,ok⟩ := Bool.and_eq_true _ _ |>.mp accepted
  cases h : CoefficientParadigm.check p wire.toUTF8 with
  | error _ =>
    rw [h] at ok
    change false = true at ok
    contradiction
  | ok member => exact ⟨member.scalar,member.decoded,member.canonical,member.inDomain⟩

/-- Equality is pointwise even after adjoining an arbitrary untouched
reference. No normalization by a chosen amplitude or global phase occurs. -/
def withReference {n : Nat} (m : Matrix) (a b : Fin n) (i j : Nat) : Scalar :=
  if a = b then m.entry i j else .zero

theorem controlled_scalar :
    (Operation.controlled .unit .phaseEighth).contract.logical.entry 0 0 = .one ∧
    (Operation.controlled .unit .phaseEighth).contract.logical.entry 1 1 =
      entry .phaseEighth false 0 0 ∧
    (Operation.controlled .unit .phaseEighth).contract.logical.entry 1 1 ≠ .one := by
  exact ⟨rfl,rfl,by decide⟩

end QleisliKernel.Protocol.SourceContracts
