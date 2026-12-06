import QleisliKernel.Qirf.Validity

/-! Exact rectangular equations over the original, independently checked root.
The caller supplies a requirement, never a reconstructed action or a receipt.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Qirf.PureLeaf
open Semantics.Exact Semantics.Finite Finite

structure Checked where
  root : Validity.Root
  actual : Matrix

def wide (domain codomain : Basis) : Bool :=
  width domain == 8 && width codomain == 8

def workLimit (domain codomain : Basis) : Nat :=
  if wide domain codomain then widePureLeafWorkLimit else exactWorkLimit

/-- The eight-bit allowance applies to the actual leaf equations. Root
validation keeps its existing budget and returns the unspent reserve to the
same shared counter before the matrix calculation. -/
private def checkRoot (artifact : Artifact) (order : Array Nat) : WorkM Validity.Root := fun work =>
  let budget := min work exactWorkLimit
  let (result,left) := (Validity.checkRoot artifact order).run budget
  (result,work-budget+left)

private theorem checkRoot_original (artifact : Artifact) (order : Array Nat) (root : Validity.Root)
    (work left : Nat) (ok : (checkRoot artifact order).run work = (.ok root,left)) :
    ∃ after, (Validity.checkRoot artifact order).run (min work exactWorkLimit) = (.ok root,after) := by
  unfold checkRoot at ok
  cases read : (Validity.checkRoot artifact order).run (min work exactWorkLimit) with
  | mk result after =>
    change (match (Validity.checkRoot artifact order).run (min work exactWorkLimit) with
      | (value,rest) => (value,work-min work exactWorkLimit+rest)) = (.ok root,left) at ok
    rw [read] at ok
    exact ⟨after,congrArg (fun pair => (pair.1,after)) ok⟩

private def reconstruct (domain codomain : Basis) (root : Validity.Root) : WorkM Matrix :=
  if wide domain codomain then
    Raw.BranchFunction.reconstructSingle root.dependencies root.program
  else
    Raw.BranchFunction.reconstruct root.dependencies root.program

private theorem reconstruct_execution (domain codomain : Basis) (root : Validity.Root)
    (actual : Matrix) (work left : Nat) (ok : (reconstruct domain codomain root).run work = (.ok actual,left)) :
    Raw.BranchFunction.Reconstruction root.dependencies root.program actual := by
  unfold reconstruct at ok
  split at ok
  · exact Raw.BranchFunction.reconstructSingle_execution _ _ _ _ _ ok
  · exact Raw.BranchFunction.reconstruct_execution _ _ _ _ _ ok

/-- Both source type trees and both ordered owner ports are part of the
obligation. This grants neither a two-sided inverse nor controlled access. -/
def check (artifact : Artifact) (order : Array Nat) (domain codomain : Basis)
    (input output : Semantics.Raw.Port) (required : Matrix) : WorkM Checked := do
  guard ((← get) ≤ workLimit domain codomain) .limit
  let root ← checkRoot artifact order
  guard (denseBasisValid domain && denseBasisValid codomain) .limit
  guard (artifact.rootInterface == some (domain,codomain)) .request
  guard (root.program.inputs == [input] && root.program.outputs == [output.token] &&
    root.program.classicalInputs.isEmpty && root.program.classicalOutputs.isEmpty &&
    (root.program.effect == .unitary || root.program.effect == .iso)) .request
  guard (input.bits == width domain && output.bits == width codomain &&
    root.checked.state.quantum.live == [output]) .request
  guard (required.rows == 2^width codomain && required.cols == 2^width domain) .request
  let actual ← reconstruct domain codomain root
  let isometry ← exactWork (Exact.Matrix.isometryWork actual)
  guard isometry .equation
  exactWork (Exact.charge actual.entries.length)
  guard (actual == required) .equation
  return ⟨root,actual⟩

/-- Necessary facts from this execution, including the actual root validation,
body reconstruction, exact Gram check and the independent requested matrix. -/
structure Postcondition (artifact : Artifact) (order : Array Nat) (domain codomain : Basis)
    (input output : Semantics.Raw.Port) (required : Matrix) (checked : Checked)
    (work : Nat) : Prop where
  root : ∃ input after, (Validity.checkRoot artifact order).run input = (.ok checked.root,after)
  domainValid : denseBasisValid domain = true
  codomainValid : denseBasisValid codomain = true
  interface : artifact.rootInterface = some (domain,codomain)
  inputs : checked.root.program.inputs = [input]
  outputs : checked.root.program.outputs = [output.token]
  classicalInputs : checked.root.program.classicalInputs = []
  classicalOutputs : checked.root.program.classicalOutputs = []
  pureEffect : checked.root.program.effect = .unitary ∨ checked.root.program.effect = .iso
  inputWidth : input.bits = width domain
  outputWidth : output.bits = width codomain
  live : checked.root.checked.state.quantum.live = [output]
  rows : required.rows = 2^width codomain
  cols : required.cols = 2^width domain
  body : Raw.BranchFunction.Reconstruction checked.root.dependencies checked.root.program checked.actual
  isometry : ∃ a b, Exact.Matrix.isometry checked.actual a = (.ok true,b)
  equation : checked.actual = required

theorem check_postcondition (artifact : Artifact) (order : Array Nat) (domain codomain : Basis)
    (input output : Semantics.Raw.Port) (required : Matrix) (checked : Checked) (work left : Nat)
    (ok : (check artifact order domain codomain input output required).run work = (.ok checked,left)) :
    Postcondition artifact order domain codomain input output required checked work := by
  obtain ⟨allowance,afterGet,got,h⟩ := bind_success _ _ _ _ _ ok
  have current : allowance = work ∧ afterGet = work := by cases got; exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := current
  obtain ⟨_,beforeRoot,allow,h⟩ := bind_success _ _ _ _ _ h
  have unchanged := (guard_success _ _ _ _ allow).2
  subst beforeRoot
  obtain ⟨root,a,hr,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,b,hb,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,c,hi,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,d,hp,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,e,hl,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,f,hd,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨actual,g,ha,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨isometry,j,hs,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,k,hg,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,l,_,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨_,m,he,h⟩ := bind_success _ _ _ _ _ h
  have same := (pure_success _ _ _ _ h).1
  subst checked
  have basis := (guard_success _ _ _ _ hb).1
  have ports := (guard_success _ _ _ _ hp).1
  have live := (guard_success _ _ _ _ hl).1
  have dims := (guard_success _ _ _ _ hd).1
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff] at basis ports live dims
  have iso := (guard_success _ _ _ _ hg).1
  have gram := exactWork_success _ _ _ _ hs
  rw [iso] at gram
  obtain ⟨beforeCheck,checkedRoot⟩ := checkRoot_original _ _ _ _ _ hr
  exact ⟨⟨_,beforeCheck,checkedRoot⟩,basis.1,basis.2,beq_iff_eq.mp (guard_success _ _ _ _ hi).1,
    ports.1.1.1.1,ports.1.1.1.2,ports.1.1.2,ports.1.2,ports.2,
    live.1.1,live.1.2,live.2,dims.1,dims.2,reconstruct_execution domain codomain root actual f g ha,⟨g,j,gram⟩,
    beq_iff_eq.mp (guard_success _ _ _ _ he).1⟩

/-- Two checked original bodies in the same complete domain and codomain
agree as full exact matrices when they discharge the same equation. -/
theorem Postcondition.same_requested_operator
    {source output : Artifact} {sourceOrder outputOrder : Array Nat}
    {domain codomain : Basis}
    {sourceIn sourceOut outputIn outputOut : Semantics.Raw.Port}
    {required : Matrix} {before after : Checked} {sourceWork outputWork : Nat}
    (sourceCheck : Postcondition source sourceOrder domain codomain
      sourceIn sourceOut required before sourceWork)
    (outputCheck : Postcondition output outputOrder domain codomain
      outputIn outputOut required after outputWork) :
    before.actual = after.actual :=
  sourceCheck.equation.trans outputCheck.equation.symm

#print axioms Postcondition.same_requested_operator

end QleisliKernel.Qirf.PureLeaf
