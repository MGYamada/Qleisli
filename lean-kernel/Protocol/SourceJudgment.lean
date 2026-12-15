import Protocol.VerificationRequest
import QleisliKernel.SourceTypes.Judgment

/-! Internal stage 3 comparison for original source judgments. This follows
the real finite caller check and retains its exact request, graph and aliases.
It issues no handle and supplies no source-to-artifact correspondence.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.SourceJudgment
open SourceTypes ExecutionView

def profile := "finite-project-judgments-v1"
def manifest := "schema-version = 2\n\n[qrate]\nedition = \"2026\"\n"

/-- Supplied independently of the derivation. The canonical single qrate has
no external dependencies. Its ordered source rows must also match QIRF. -/
structure Subject where
  fragment : String
  qrate : String
  entry : SourceEffectClosure.DefId
  sources : Sources
  request : ByteArray
  deriving DecidableEq

structure Evidence where
  subject : Subject
  rows : List Judgment.Row

inductive Error where
  | identity
  | judgment (failure : Judgment.Failure)
  | native (error : Gate.Error)
  | source (error : Finite.Error)
  deriving BEq, DecidableEq, Repr

structure Original (s : Subject) where
  selection : VerificationRequest.FiniteSelection .ordinary
  work : Nat
  packet : ByteArray
  decoded : VerificationRequest.read s.request = .ok ⟨.ordinary,some selection,work,packet⟩
  domain : selection.choice = .membership .rInfinity
  decision : NativeContext.Decision .ordinary
  left : Nat
  accepted : VerificationRequest.check ⟨.ordinary,some selection,work,packet⟩ = (.ok decision,left)
  value : CheckedFinite.Checked
  caller : decision.value = .caller value
  noRequest : value.requestBytes = none
  bound : value.artifact.sources = s.sources

private def original (s : Subject) : Except Error (Original s) :=
  match decoded : VerificationRequest.read s.request with
  | .error e => .error (.native e)
  | .ok ⟨.ordinary,some selection,work,packet⟩ =>
    if domain : selection.choice = .membership .rInfinity then
      match accepted : VerificationRequest.check ⟨.ordinary,some selection,work,packet⟩ with
      | (.error e,_) => .error (.native e)
      | (.ok decision,left) =>
        match caller : decision.value with
        | .caller value =>
          if noRequest : value.requestBytes = none then
            if bound : value.artifact.sources = s.sources then
              .ok ⟨selection,work,packet,decoded,domain,decision,left,accepted,value,caller,noRequest,bound⟩
            else .error .identity
          else .error (.judgment .unsupported)
        | _ => .error (.judgment .unsupported)
    else .error (.judgment .unsupported)
  | _ => .error (.judgment .unsupported)

private def reserve (s : Subject) : Nat :=
  128 * (1 + (s.sources.toList.map fun row => row.1.utf8ByteSize + row.2.utf8ByteSize + 1).sum)

/-- The remaining allowance of the same decision pays for source checking.
The comparison has separate finite byte, module, declaration and depth caps. -/
structure Derivation (s : Subject) where
  input : Original s
  supported : s.fragment = profile ∧ s.qrate = manifest ∧ s.entry = ("main","main")
  capacity : s.sources.size ≤ 8 ∧ reserve s ≤ 128 * 16384 ∧ reserve s ≤ input.left
  catalogue : GenericCatalogue.Checked s.sources
  afterSource : Nat
  parsed : (GenericCatalogue.read s.sources).run (input.left - reserve s) = (.ok catalogue,afterSource)
  duties : GenericCatalogue.Duties catalogue
  left : Nat
  closed : (GenericCatalogue.readDuties catalogue).run afterSource = (.ok duties,left)
  rows : List Judgment.Row
  computed : Judgment.rows catalogue = .ok rows

def derive (s : Subject) : Except Error (Derivation s) := do
  if supported : s.fragment = profile ∧ s.qrate = manifest ∧ s.entry = ("main","main") then
    if s.sources.size > 8 || reserve s > 128 * 16384 then throw (.judgment .capacity)
    let input ← original s
    if capacity : s.sources.size ≤ 8 ∧ reserve s ≤ 128 * 16384 ∧ reserve s ≤ input.left then
      match parsed : (GenericCatalogue.read s.sources).run (input.left - reserve s) with
      | (.error e,_) => throw (.source e)
      | (.ok catalogue,afterSource) =>
        match closed : (GenericCatalogue.readDuties catalogue).run afterSource with
        | (.error e,_) => throw (.source e)
        | (.ok duties,left) =>
          match computed : Judgment.rows catalogue with
          | .error e => throw (.judgment e)
          | .ok rows => return ⟨input,supported,capacity,catalogue,afterSource,parsed,duties,left,closed,rows,computed⟩
    else throw (.judgment .capacity)
  else throw (.judgment .unsupported)

structure Checked (s : Subject) (e : Evidence) where
  same : e.subject = s
  derivation : Derivation s
  exactRows : e.rows = derivation.rows

/-- Omission is diagnosed only after independently checking the actual
subject. The producer cannot choose which bodies or branches are checked. -/
def check (s : Subject) (e : Evidence) : Except Error (Checked s e) := do
  let d ← derive s
  if same : e.subject = s then
    match ok : Judgment.compare e.rows d.rows with
    | .ok () => return ⟨same,d,Judgment.compare_exact _ _ ok⟩
    | .error reason => throw (.judgment reason)
  else throw .identity

theorem check_binding (s : Subject) (e : Evidence) (accepted : Checked s e)
    (_ok : check s e = .ok accepted) :
    let d := accepted.derivation
    e.subject = s ∧ d.input.value.artifact.sources = s.sources ∧
    Judgment.rows d.catalogue = .ok e.rows ∧
    d.catalogue.records.map (·.id) = GenericCatalogue.runtimeIds d.catalogue.modules ∧
    (∀ i : Fin d.catalogue.records.length, (d.catalogue.records[i.val]'i.isLt).Parsed) := by
  refine ⟨accepted.same,accepted.derivation.input.bound,?_,accepted.derivation.catalogue.identified,
    accepted.derivation.catalogue.parsed⟩
  rw [accepted.exactRows]
  exact accepted.derivation.computed

/-- The actual verification call binds the checked graph and all original
caller aliases. The selected source declaration is a separate obligation. -/
theorem Original.caller_binding {s} (o : Original s) :
    ∃ input, Packet.read o.packet = .ok input ∧ input.scope = .caller ∧
      Nonempty (CheckedCaller.FiniteBinding input.original input.graph input.caller input.indices
        o.value o.work o.left) := by
  let r : VerificationRequest.Request := ⟨.ordinary,some o.selection,o.work,o.packet⟩
  obtain ⟨_,⟨input,read,_,_,checked,scope⟩,_,_⟩ :=
    VerificationRequest.finite_binding r o.selection rfl o.decision o.left o.accepted
  change Native.Ordinary.scope o.decision.value = input.scope at scope
  rw [o.caller] at scope
  have inputCaller : input.scope = .caller := scope.symm
  change ((Gate.lift (Packet.read o.packet)) >>= Native.ordinaryInput).run o.work =
    (.ok o.decision.value,o.left) at checked
  change Packet.read o.packet = .ok input at read
  rw [Gate.bind_run,read,o.caller] at checked
  change (Native.ordinaryInput input).run o.work = (.ok (.caller o.value),o.left) at checked
  simp only [Native.ordinaryInput,inputCaller] at checked
  obtain ⟨result,remaining,compared,returned⟩ := Gate.bind_success _ _ _ _ _ checked
  change ((.ok (.caller result) : Except Gate.Error Native.Ordinary),remaining) =
    (.ok (.caller o.value),o.left) at returned
  cases returned
  exact ⟨input,read,inputCaller,CheckedCaller.finite_binding _ _ _ _ _ _ _ compared⟩

/-- A shorter ordered list of genuine judgments cannot cover the subject,
even when all envelope fields are byte-for-byte correct. -/
theorem missing_rows {s : Subject} (d : Derivation s) (actual : List Judgment.Row)
    (derived : derive s = .ok d) (different : actual ≠ d.rows)
    (subset : actual.isSublist d.rows = true) :
    check s ⟨s,actual⟩ = .error (.judgment .missing) := by
  have refusal : Judgment.compare actual d.rows = .error .missing := by
    simp [Judgment.compare, different, subset]
  simp [check,derived,Bind.bind,Except.bind]
  split
  · rename_i ok
    rw [refusal] at ok
    contradiction
  · rename_i reason h
    rw [refusal] at h
    cases h
    rfl

end QleisliKernel.Protocol.SourceJudgment
