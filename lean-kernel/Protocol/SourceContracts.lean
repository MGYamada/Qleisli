import Protocol.MeaningContracts

/-! Stage 6 of source evidence. Check each actual native program or selected
interval against the independently read source equations. No execution handle.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.SourceContracts
open Semantics.Finite Semantics.Exact Semantics.SourceMeaning CoefficientParadigm

def profile := "finite-source-contracts-v1"

structure Claim where
  subject : Subject
  interface : Contract
  axes : List (List Nat)
  coefficients : List String
  deriving BEq, DecidableEq, Repr

def claim (task : Task) : Except Failure Claim := do
  let op := task.subject.operation
  let expected := op.contract
  return ⟨task.subject,expected,op.axes,← coordinates expected.logical⟩

structure Evidence where
  version : String
  domain : String
  usage : SourceUsage.Evidence
  premises : List Premise
  rows : List Claim

/-- Check the entire source contract, including isometry and ordered
interfaces. Demand equality of the actual operator on the whole space,
even where a smaller encoded subspace might have sufficed. -/
def agrees (deps : List Dependency) (task : Task) : Bool :=
  let contract := task.subject.operation.contract
  match (Finite.contractRead contract).run taskBudget with
  | (.error _,_) => false
  | (.ok decoded,left) =>
    match (Raw.BranchFunction.reconstruct deps task.program).run left with
    | (.error _,_) => false
    | (.ok operator,_) => decide (decoded = contract ∧ operator = contract.logical)

def supported (p : Paradigm) (row : Claim) : Bool :=
  row.coefficients.length ≤ 16 && row.coefficients.all (admits p)

structure Checked (s : SourceJudgment.Subject) (domain : Paradigm) (e : Evidence) where
  version : e.version = profile
  selected : e.domain = domain.name
  usage : SourceUsage.Checked s e.usage
  validated : SourceUsage.check s e.usage = .ok usage
  expected : Plan
  planned : plan usage = .ok expected
  complete : e.premises = expected.premises
  exactRows : expected.tasks.mapM claim = .ok e.rows
  coefficients : e.rows.all (supported domain) = true
  compared : expected.tasks.all (agrees (dependencies usage.lowering.original.derivation.input)) = true

def check (s : SourceJudgment.Subject) (domain : Paradigm) (e : Evidence) :
    Except Failure (Checked s domain e) := do
  if version : e.version = profile then
    if selected : e.domain = domain.name then
      match validated : SourceUsage.check s e.usage with
      | .error reason => throw (.usage reason)
      | .ok usage =>
        match planned : plan usage with
        | .error reason => throw reason
        | .ok expected =>
          if complete : e.premises = expected.premises then
            if e.rows.length > 128 then throw .capacity
            if coefficients : e.rows.all (supported domain) = true then
              match derived : expected.tasks.mapM claim with
              | .error reason => throw reason
              | .ok rows =>
                if same : e.rows = rows then
                  let deps := dependencies usage.lowering.original.derivation.input
                  if compared : expected.tasks.all (agrees deps) = true then
                    return ⟨version,selected,usage,validated,expected,planned,complete,
                      derived.trans (congrArg Except.ok same.symm),coefficients,compared⟩
                  else throw .equation
                else if e.rows.isSublist rows then throw .missing else throw .invalid
            else throw .coefficient
          else if e.premises.isSublist expected.premises then throw .missing else throw .invalid
    else throw .coefficient
  else throw .unsupported

theorem check_binding {s p e} (c : Checked s p e) (_ok : check s p e = .ok c) :
    let d := c.usage.lowering.original.derivation
    e.usage.lowering.original.subject = s ∧ d.input.value.artifact.sources = s.sources ∧
    d.input.NativeBinding ∧ SourceUsage.check s e.usage = .ok c.usage ∧
    plan c.usage = .ok c.expected ∧ e.premises = c.expected.premises ∧
    c.expected.tasks.mapM claim = .ok e.rows := by
  obtain ⟨subject,sources,_,_,native,_,_⟩ := SourceUsage.check_binding c.usage c.validated
  exact ⟨subject,sources,native,c.validated,c.planned,c.complete,c.exactRows⟩

private theorem claimed {tasks : List Task} {rows : List Claim}
    (computed : tasks.mapM claim = .ok rows) (row : Claim) (member : row ∈ rows) :
    ∃ task ∈ tasks, claim task = .ok row := by
  induction tasks generalizing rows with
  | nil =>
    simp [List.mapM_nil, pure, Except.pure] at computed
    subst rows
    contradiction
  | cons t ts ih =>
    rw [List.mapM_cons] at computed
    cases h : claim t with
    | error _ => simp [h, bind, Except.bind] at computed
    | ok next =>
      cases hs : ts.mapM claim with
      | error _ => simp [h, hs, bind, Except.bind] at computed
      | ok tail =>
        simp [h, hs, bind, Except.bind, pure, Except.pure] at computed
        subst rows
        rcases List.mem_cons.mp member with eq | rest
        · exact ⟨t, List.mem_cons_self, eq ▸ h⟩
        · obtain ⟨task,mem,ok⟩ := ih hs rest
          exact ⟨task,List.mem_cons_of_mem t mem,ok⟩

/-- No supplied row can be accepted solely by agreeing with another
supplied row. It comes from a selected source obligation. -/
theorem check_row {s p e} (c : Checked s p e) (_ok : check s p e = .ok c)
    (row : Claim) (present : row ∈ e.rows) :
    ∃ task ∈ c.expected.tasks, claim task = .ok row ∧
      row.subject = task.subject ∧ row.interface = task.subject.operation.contract ∧
      row.axes = task.subject.operation.axes ∧
      coordinates row.interface.logical = .ok row.coefficients := by
  obtain ⟨task,mem,computed⟩ := claimed c.exactRows row present
  refine ⟨task,mem,computed,?_⟩
  unfold claim at computed
  cases h : coordinates task.subject.operation.contract.logical with
  | error _ => simp [h, bind, Except.bind] at computed
  | ok coeffs =>
    simp [h, bind, Except.bind, pure, Except.pure] at computed
    subst row
    exact ⟨rfl,rfl,rfl,h⟩

theorem check_coefficients {s p e} (c : Checked s p e) (_ok : check s p e = .ok c)
    (row : Claim) (present : row ∈ e.rows) (wire : String) (written : wire ∈ row.coefficients) :
    ∃ scalar : RInfScalar.Scalar, RInfScalar.decodeBytes wire.toUTF8 = .ok scalar ∧
      scalar.Canonical ∧ CoefficientParadigm.admits p scalar = true := by
  have valid := List.all_eq_true.mp c.coefficients row present
  exact coefficient_checked (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp valid).2 wire written)

/-- The actual reconstruction, under its original dependencies and bounded
work, returns every source coefficient, including phase. Tensoring an
identity on any finite reference preserves the equality entry by entry. -/
theorem check_exact {s p e} (c : Checked s p e) (_ok : check s p e = .ok c)
    (task : Task) (present : task ∈ c.expected.tasks) :
    let contract := task.subject.operation.contract
    let deps := dependencies c.usage.lowering.original.derivation.input
    ∃ before after actual,
      (Finite.contractRead contract).run taskBudget = (.ok contract,before) ∧
      (Raw.BranchFunction.reconstruct deps task.program).run before = (.ok actual,after) ∧
      actual = contract.logical ∧
      ∀ n (a b : Fin n) i j, withReference actual a b i j =
        withReference contract.logical a b i j := by
  intro contract deps
  have ok := List.all_eq_true.mp c.compared task present
  dsimp only [agrees] at ok
  split at ok
  · contradiction
  · rename_i decoded before read
    split at ok
    · contradiction
    · rename_i actual after reconstructed
      obtain ⟨same,exactEq⟩ := of_decide_eq_true ok
      subst decoded
      refine ⟨before,after,actual,read,reconstructed,exactEq,?_⟩
      intro n a b i j
      rw [exactEq]

end QleisliKernel.Protocol.SourceContracts
