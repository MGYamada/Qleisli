import Qleisli.HistoricalBasis
import Mathlib.Data.List.Basic

/-! Denotation of recovered historical constructor trees. Each comparison
uses the original prefix order, including Unit leaves and tuple arities.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
set_option autoImplicit false

namespace Qleisli.HistoricalBasis
open QleisliKernel.Semantics.Finite

theorem embed_injective : Function.Injective embed :=
  List.map_injective_iff.mpr (fun _ _ h => Subtype.ext h)

/-- A modern atomic register is never a historical tuple of the same width,
including within a larger prefix tree. -/
theorem excludesAtomic (basis : HistoricalAtoms) (n : Nat) :
    Atom.bits n ∉ embed basis := by
  intro present
  obtain ⟨⟨atom,h⟩,_,equal⟩ := List.mem_map.mp present
  change atom = .bits n at equal
  subst atom
  contradiction

def bitCount (basis : HistoricalAtoms) : Nat :=
  (basis.filter (fun atom => atom.val == .bit)).length

theorem width_embed (basis : HistoricalAtoms) : width (embed basis) = bitCount basis := by
  induction basis with
  | nil => rfl
  | cons atom rest ih =>
    rcases atom with ⟨atom,h⟩
    unfold embed width bitCount at ih ⊢
    cases atom <;> first | contradiction | simpa [Nat.add_comm] using ih

/-- The historical prefix rules, parameterized by the two original profiles. -/
def step (depthLimit arityLimit : Nat) (stack : Option (List Nat))
    (atom : HistoricalAtom) : Option (List Nat) := do
  let depth :: rest ← stack | none
  if depth > depthLimit then none else
  match atom.val with
  | .unit | .bit => some rest
  | .pair => some ((depth+1) :: (depth+1) :: rest)
  | .tuple n =>
    if n < 3 || n > arityLimit then none
    else some (List.replicate n (depth+1) ++ rest)
  | .bits _ => none

def tableBasis (basis : HistoricalAtoms) : Bool :=
  basis.length ≤ 128 && bitCount basis ≤ 6 &&
    basis.foldl (step 32 128) (some [0]) == some []

def squareBasis (basis : HistoricalAtoms) : Bool :=
  basis.length ≤ 4096 && bitCount basis ≤ 12 &&
    basis.foldl (step 64 4096) (some [1]) == some []

private def rootStep (stack : Option (List Nat)) (atom : Atom) : Option (List Nat) := do
  let depth :: rest ← stack | none
  if depth > 64 then none else
  match atom with
  | .unit | .bit | .bits _ => some rest
  | .pair => some ((depth+1) :: (depth+1) :: rest)
  | .tuple n =>
    if n < 3 || n > 4096 then none
    else some (List.replicate n (depth+1) ++ rest)

private theorem fold_embed (basis : HistoricalAtoms) (stack : Option (List Nat))
    (next : Option (List Nat) → Atom → Option (List Nat)) (depth arity : Nat)
    (agree : ∀ s a, next s a.val = step depth arity s a) :
    (embed basis).foldl next stack = basis.foldl (step depth arity) stack := by
  induction basis generalizing stack with
  | nil => rfl
  | cons a rest ih =>
    simp only [embed,List.map_cons,List.foldl_cons,agree]
    exact ih _

theorem table_embed (basis : HistoricalAtoms) :
    QleisliKernel.Finite.basisValid (embed basis) = tableBasis basis := by
  unfold QleisliKernel.Finite.basisValid tableBasis
  rw [width_embed,fold_embed basis _ _ 32 128]
  · simp only [embed,List.length_map]
  · rintro s ⟨atom,h⟩
    cases atom <;> first | rfl | contradiction

theorem square_embed (basis : HistoricalAtoms) :
    QleisliKernel.Qirf.Validity.rootBasis (embed basis) = squareBasis basis := by
  change ((embed basis).length ≤ 4096 && width (embed basis) ≤ 12 &&
    (embed basis).foldl rootStep (some [1]) == some []) = _
  unfold squareBasis
  rw [width_embed,fold_embed basis _ _ 64 4096]
  · simp only [embed,List.length_map]
  · rintro s ⟨atom,h⟩
    cases atom <;> first | rfl | contradiction

/-- The requested table has the original low-axis order and exact phases. -/
def tableProgram (basis : HistoricalAtoms) (target : QleisliKernel.Qirf.Target) :
    Option QleisliKernel.Semantics.Observation.Program := do
  let bits := bitCount basis
  let (permutation,phases) ← match target with
    | .permutation table => some (table,List.replicate table.length 0)
    | .phase8 table => some (List.range table.length,table)
    | .circuit _ => none
  let step : Step := ⟨[],.monomial (List.range bits) permutation phases⟩
  return ⟨[⟨0,List.range bits,bits⟩],[],[.pure (.applyUnitary 0 1 [step])],[1],[],.unitary⟩

theorem tableProgram_embed (basis : HistoricalAtoms) (target : QleisliKernel.Qirf.Target) :
    QleisliKernel.Semantics.Qirf.targetProgram (embed basis) target = tableProgram basis target := by
  unfold QleisliKernel.Semantics.Qirf.targetProgram tableProgram
  rw [width_embed]
  rfl

/-- The historical square predicate for a given program. The actual
acceptance premise below uses the current ordered-port checker. -/
def squareInterface (root : Option (HistoricalAtoms × HistoricalAtoms))
    (program : QleisliKernel.Semantics.Observation.Program) : Bool :=
  match root with
  | none => true
  | some (input,output) =>
    squareBasis input && squareBasis output && program.effect == .unitary &&
    program.classicalInputs.isEmpty && program.classicalOutputs.isEmpty &&
    program.inputs.length == 1 && program.outputs.length == 1 &&
    ((program.inputs[0]?).map fun port =>
      port.bits == bitCount input && port.bits == bitCount output).getD false

theorem squareInterface_exact {artifact : QleisliKernel.Qirf.Artifact} (basis : ArtifactBasis artifact)
    (program : QleisliKernel.Semantics.Observation.Program) :
    QleisliKernel.Qirf.Validity.interfaceValid artifact program =
      squareInterface basis.rootInterface program := by
  unfold QleisliKernel.Qirf.Validity.interfaceValid squareInterface
  rw [← basis.rootInterfaceExact]
  cases basis.rootInterface with
  | none => rfl
  | some pair =>
    rcases pair with ⟨input,output⟩
    simp [square_embed,width_embed]

open QleisliKernel.Protocol.Validity
open QleisliKernel

private theorem recoverCaller {artifact : Qirf.Artifact} (basis : ArtifactBasis artifact)
    {signature : Basis} (matchesRoot : artifact.rootInterface = some (signature,signature)) :
    ∃ input, basis.rootInterface = some (input,input) ∧ embed input = signature := by
  have aligned := basis.rootInterfaceExact.trans matchesRoot
  cases found : basis.rootInterface with
  | none => simp [found] at aligned
  | some pair =>
    rcases pair with ⟨input,output⟩
    simp only [found,Option.map_some,Prod.map_apply,Option.some.injEq,Prod.mk.injEq] at aligned
    have eq := embed_injective (aligned.2.trans aligned.1.symm)
    exact ⟨input,by rw [eq],aligned.1⟩

/-- Ordinary acceptance always protects the original root, even if a
signature uses atomic Bits. For an artifact in the historical image the
caller signature follows from the actual two interfaces. No premise about
a hand-picked request basis, execution result or successful producer occurs. -/
theorem acceptedDenotation (bytes : ByteArray) (hasRequest : Bool) (work left : Nat)
    (ok : (check bytes).run work = (.ok hasRequest,left)) :
    ∃ (binding : Acceptance bytes hasRequest work left) (checked : Qirf.Validity.Checked),
      binding.artifact.programs[binding.artifact.root]? = some checked.root.program ∧
      Semantics.Ownership.OwnershipSafe checked.root.program ∧
      Semantics.ClassicalScope.ScopeSafe checked.root.program ∧
      Qirf.Validity.portInterfaceValid binding.artifact checked.root.program = true ∧
      ∀ (basis : ArtifactBasis binding.artifact) (request : Qirf.Validity.Request),
        binding.requirement = some request →
        ∃ (input : HistoricalAtoms) (equation : Qirf.Validity.Equation),
          (readRequest binding.requestBytes).run binding.afterArtifact =
            (.ok (some request),binding.afterRequest) ∧
          basis.rootInterface = some (input,input) ∧ embed input = request.signature ∧
          checked.equation = some equation ∧
          (request.sources = none ∨ request.sources = some binding.artifact.sources) ∧
          tableProgram input request.target = some equation.target ∧
          Qleisli.Semantics.Qirf.FiniteContract checked.root.dependencies checked.root.program
            (embed input) request.target equation.actual := by
  obtain ⟨binding⟩ := check_acceptance bytes hasRequest work left ok
  obtain ⟨checked,_,meaning⟩ := Qleisli.Qirf.Validity.inspect_sound _ _ _ _ _ binding.accepted
  refine ⟨binding,checked,meaning.root.original,meaning.root.resources,meaning.root.scopes,
    meaning.root.interface,?_⟩
  intro basis request requested
  have decoded := binding.requestBound
  have caller := meaning.requested
  rw [requested] at decoded caller
  obtain ⟨equation,present,verified⟩ := caller
  obtain ⟨input,interfaceMatch,exactInput⟩ := recoverCaller basis verified.interface
  refine ⟨input,equation,decoded,interfaceMatch,exactInput,present,verified.sources,?_,?_⟩
  · rw [← tableProgram_embed,exactInput]
    exact verified.target
  · rw [exactInput]
    exact verified.contract

#print axioms acceptedDenotation

end Qleisli.HistoricalBasis
