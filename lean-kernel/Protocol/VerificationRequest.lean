import Protocol.NativeContext
import Protocol.RequestDigest

/-! The typed v1 request carries the exact existing obligation packet. No
compatibility reader can decide a weaker obligation after a rejection.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.VerificationRequest

open ExecutionView CoefficientParadigm

def maxInputBytes : Nat := Packet.maxPacketBytes + 144

private def supportsFiniteSelection : NativeContext.Mode → Bool
  | .ordinary | .contract | .carrierPure | .ordinaryRoot | .runtimeRoot
  | .qmatchSource | .qmatchSourceV5 => true
  | _ => false

inductive FiniteChoice where
  | membership (paradigm : Paradigm)
  | includeR3
  deriving DecidableEq

def FiniteChoice.name : FiniteChoice → String
  | .membership paradigm => paradigm.name
  | .includeR3 => "R_3-inclusion"

def FiniteChoice.admitted : FiniteChoice → Semantics.Exact.Scalar → Prop
  | .membership paradigm => finiteAdmitted paradigm
  | .includeR3 => fun scalar => finiteAdmitted .r3 scalar ∧ finiteAdmitted .rInfinity scalar

private theorem FiniteChoice.admits (choice : FiniteChoice) (scalar : Semantics.Exact.Scalar) :
    choice.admitted scalar :=
  match choice with
  | .membership paradigm => finite_admitted paradigm scalar
  | .includeR3 => ⟨finite_admitted .r3 scalar, finite_admitted .rInfinity scalar⟩

structure FiniteSelection (mode : NativeContext.Mode) where
  choice : FiniteChoice
  eligible : supportsFiniteSelection mode = true
  admits : ∀ scalar, choice.admitted scalar

structure Request where
  obligation : NativeContext.Mode
  finiteSelection : Option (FiniteSelection obligation)
  work : Nat
  packet : ByteArray

private def readSelector (name : String) :
    Option (Σ mode : NativeContext.Mode, Option (FiniteSelection mode)) := do
  match name.splitOn "+" with
  | [base] =>
    let mode ← NativeContext.Mode.parse base
    return ⟨mode, none⟩
  | [base, domain] =>
    let mode ← NativeContext.Mode.parse base
    let choice ← match domain with
      | "R_3" => some (.membership .r3)
      | "R_infty" => some (.membership .rInfinity)
      | "R_3-inclusion" => some .includeR3
      | _ => none
    if eligible : supportsFiniteSelection mode = true then
      return ⟨mode, some ⟨choice, eligible, choice.admits⟩⟩
    else none
  | _ => none

private def Request.selector (request : Request) : String :=
  match request.finiteSelection with
  | none => request.obligation.name
  | some selection => request.obligation.name ++ "+" ++ selection.choice.name

private def Request.includesR3 (request : Request) : Prop :=
  request.finiteSelection.map FiniteSelection.choice = some .includeR3

instance (request : Request) : Decidable request.includesR3 :=
  inferInstanceAs (Decidable (_ = _))

/-- QLR1, work and two little-endian string lengths, exact product and
obligation, then the complete inner packet. Its own reader binds edition,
scope and original source or artifact. -/
def read (bytes : ByteArray) : Except Gate.Error Request := do
  if bytes.size < 16 || bytes.size > maxInputBytes ||
      bytes.extract 0 4 != "QLR1".toUTF8 then throw .packet
  let work := Packet.u32 bytes 4
  if work > widePureLeafWorkLimit then throw (.native .limit)
  let versionSize := Packet.u32 bytes 8
  let obligationSize := Packet.u32 bytes 12
  let obligationStart := 16 + versionSize
  let packetStart := obligationStart + obligationSize
  if versionSize > 64 || obligationSize > 64 || packetStart ≥ bytes.size ||
      bytes.size - packetStart > Packet.maxPacketBytes then throw .packet
  if bytes.extract 16 obligationStart != productVersion.toUTF8 then throw .version
  let some name := String.fromUTF8? (bytes.extract obligationStart packetStart)
    | throw .packet
  let some ⟨obligation, finiteSelection⟩ := readSelector name
    | throw .packet
  let packet := bytes.extract packetStart bytes.size
  let applicable := obligation == .contract && packet.size ≥ 28 && Packet.u32 packet 8 == 1
  if work > exactWorkLimit && !applicable then throw (.native .limit)
  match obligation with
  | .readout | .preparation =>
    -- These component formats carry their own checked visit budgets.
    if work != exactWorkLimit then throw .packet
  | _ => pure ()
  return ⟨obligation, finiteSelection, work, packet⟩

def check (request : Request) :
    Except Gate.Error (NativeContext.Decision request.obligation) × Nat :=
  let checked := (NativeContext.run request.obligation productVersion request.packet).run request.work
  match checked with
  | (.ok decision, left) =>
    if request.includesR3 ∧ decision.scope = .inspection then (.error .packet, left) else checked
  | _ => checked

private theorem checked_obligation (request : Request)
    (decision : NativeContext.Decision request.obligation) (left : Nat)
    (ok : check request = (.ok decision,left)) :
    (NativeContext.run request.obligation productVersion request.packet).run request.work =
      (.ok decision,left) ∧ (request.includesR3 → decision.scope ≠ .inspection) := by
  unfold check at ok
  cases original : (NativeContext.run request.obligation productVersion request.packet).run request.work with
  | mk result remaining =>
    rw [original] at ok
    cases result with
    | error error =>
      change (Except.error error, remaining) = (Except.ok decision, left) at ok
      cases ok
    | ok value =>
      by_cases refused : request.includesR3 ∧ value.scope = .inspection
      · simp [refused] at ok
      · simp only [refused,ite_false] at ok
        cases ok
        exact ⟨rfl, fun included inspection => refused ⟨included, inspection⟩⟩

def resultLines (requestBytes : ByteArray) (lines : List String) : List String :=
  "qleisli.native-result 4" :: RequestDigest.sha256 requestBytes :: lines

/-- Function evidence uses an ordinary graph without a separate QLV1 request.
An unmaterializable view still receives a native inspection of the original
bytes. Both paths can report an arithmetic refusal. Neither issues a result
on failure. Offsets 8 and 36 hold QLV3 scope and QLV1 request length. -/
private def exactDetail (request : Request) (reason : String) : List String :=
  if request.obligation == .qmatchSourceV5 ||
      (request.obligation == .ordinary && request.packet.size ≥ 40 &&
        Packet.u32 request.packet 8 ≤ 1 && Packet.u32 request.packet 36 == 0) then
    [reason]
  else []

private def graphBudget (artifact : QleisliKernel.Qirf.Artifact) : Finite.SourceBudget :=
  .separate (exactWorkLimit - QleisliKernel.Qirf.sourceWork artifact)

/-- The original graph's source debit is exactly the balance reported by
execution and caller gates. Failure consumes none of the entry balance. -/
theorem graph_source_debit (artifact : QleisliKernel.Qirf.Artifact) (entry : Nat) :
    (QleisliKernel.Qirf.reserveSources artifact .start).run entry =
      if QleisliKernel.Qirf.sourceWork artifact ≤ exactWorkLimit then (.ok (graphBudget artifact),entry)
      else (.error (.sourceWorkLimit 0 (QleisliKernel.Qirf.sourceWork artifact)),entry) := by
  unfold QleisliKernel.Qirf.reserveSources
  rw [Finite.bind_run]
  by_cases enough : QleisliKernel.Qirf.sourceWork artifact ≤ exactWorkLimit
  · simp only [enough,ite_true]
    have paid : (Finite.SourceBudget.start.run
        (Finite.exactWork (Exact.charge (QleisliKernel.Qirf.sourceWork artifact)))).run entry =
        (.ok ((),graphBudget artifact),entry) := by
      simp only [Finite.SourceBudget.start,Finite.SourceBudget.run,ExceptT.run,Finite.exactWork,
        Exact.charge,gt_iff_lt,Nat.not_lt.mpr enough,ite_false,Finite.arithmetic,Except.mapError,
        Nat.sub_le,ite_true]
      rfl
    rw [paid]
    rfl
  · simp only [enough,ite_false]
    unfold Finite.SourceBudget.start
    rw [Finite.SourceBudget.charge_failure _ _ _ (Nat.lt_of_not_ge enough),Nat.sub_self]

private def ordinaryBudget : Native.Ordinary → Finite.SourceBudget
  | .inspection _ => .shared
  | .execution checked | .caller checked => graphBudget checked.artifact

/-- Source evidence and the entry graph have distinct work allowances.
Only the native reader supplies the remaining source balance. -/
private def sourceBudget : (mode : NativeContext.Mode) → NativeContext.Value mode → Finite.SourceBudget
  | .ordinary, value => ordinaryBudget value
  | .finiteCoefficient _, value => ordinaryBudget value.ordinary
  | .contract, value =>
    match value.2.request with
    | .instrument checked => checked.checked.sourceBudget
    | .leaf .. => .separate (exactWorkLimit - NativeContract.leafSourceWork value.2.artifact)
    | _ => graphBudget value.2.artifact
  | .carrierPure, value => value.result.sourceBudget
  | .qmatchSource, value => value.result.sourceBudget
  | .ordinaryRoot, value => value.result.sourceBudget
  | .runtimeRoot, value => value.result.sourceBudget
  | .qmatchSourceV5, value => value.2.sourceBudget
  | _, _ => .shared

private def sourceLines (budget : Finite.SourceBudget) : List String :=
  match budget with
  | .shared => []
  | .separate left => ["source_work",toString (exactWorkLimit - left),toString exactWorkLimit]

def reply (bytes : ByteArray) : NativeContext.Reply :=
  match read bytes with
  | .error error =>
    ⟨false, resultLines bytes ["error", NativeContext.Mode.errorCode .ordinary error]⟩
  | .ok request =>
    let (result,left) := check request
    match result with
    | .error (.native (.arithmetic (.workLimit requested))) =>
      ⟨false, resultLines bytes ["error", "limit", "exact_work",
        toString (request.work - left), toString requested]⟩
    | .error (.native (.sourceWorkLimit used requested)) =>
      ⟨false, resultLines bytes ["error", "limit", "source_work",
        toString used, toString requested]⟩
    | .error (.native (.arithmetic .arithmeticCapacity)) =>
      let detail := exactDetail request "exact_capacity"
      ⟨false, resultLines bytes (["error", "limit"] ++ detail)⟩
    | .error (.sourceEvidenceIdentity locator) =>
      let fields := match request.obligation with
        | .ordinaryRoot | .runtimeRoot | .qmatchSourceV5 => locator.fields
        | _ => []
      ⟨false, resultLines bytes (["error", "decoded_view"] ++ fields)⟩
    | .error (.sourceReadout locator) =>
      let fields := if request.obligation == .qmatchSourceV5 then locator.fields else []
      ⟨false, resultLines bytes (["error", "contract"] ++ fields)⟩
    | .error (.sourceEvidenceMeaning locator) =>
      let fields := if request.obligation == .qmatchSourceV5 then locator.fields else []
      ⟨false, resultLines bytes (["error", "contract"] ++ fields)⟩
    | .error error =>
      let inner := NativeContext.reply request.obligation request.work (.error error) left
      ⟨false, resultLines bytes inner.lines.tail⟩
    | .ok decision =>
      let lines := NativeContext.successLines request.obligation decision (request.work - left)
        (some request.selector)
      ⟨true, resultLines bytes (lines.tail ++ sourceLines (sourceBudget request.obligation decision.value))⟩

/-- Successful checking uses the exact selected packet and original checked
ordinary/source obligations. A reply digest grants no decision. -/
theorem source_binding (request : Request)
    (decision : NativeContext.Decision request.obligation) (left : Nat)
    (source : request.obligation ≠ .openQasmPlacement)
    (ok : check request = (.ok decision,left)) :
    ∃ input, Packet.read request.packet = .ok input ∧
      decision.edition = input.edition ∧ decision.scope = input.scope ∧
      (NativeContext.check request.obligation request.packet).run request.work =
        (.ok decision.value,left) ∧
      NativeContext.scope request.obligation decision.value = input.scope := by
  obtain ⟨input, parsed, _, edition, scope, checked, checkedScope⟩ :=
    NativeContext.run_binding request.obligation productVersion request.packet decision
      request.work left source (checked_obligation request decision left ok).1
  exact ⟨input, parsed, edition, scope, checked, checkedScope⟩

/-- An accepted finite selection retains the original checked obligation and
admits every coefficient of that obligation's exact finite carrier. -/
theorem finite_binding (request : Request) (selection : FiniteSelection request.obligation)
    (selected : request.finiteSelection = some selection)
    (decision : NativeContext.Decision request.obligation) (left : Nat)
    (ok : check request = (.ok decision,left)) :
    request.selector = request.obligation.name ++ "+" ++ selection.choice.name ∧
    (∃ input, Packet.read request.packet = .ok input ∧ decision.edition = input.edition ∧
      decision.scope = input.scope ∧
      (NativeContext.check request.obligation request.packet).run request.work =
        (.ok decision.value,left) ∧
      NativeContext.scope request.obligation decision.value = input.scope) ∧
    (∀ scalar, selection.choice.admitted scalar) ∧
    (selection.choice = .includeR3 → decision.scope ≠ .inspection) := by
  have source : request.obligation ≠ .openQasmPlacement := by
    intro wrong
    have eligible := selection.eligible
    rw [wrong] at eligible
    contradiction
  exact ⟨by simp [Request.selector, selected],
    source_binding request decision left source ok, selection.admits, fun included =>
      (checked_obligation request decision left ok).2 (by simp [Request.includesR3, selected, included])⟩

#print axioms finite_binding

/-- The actual inclusion decision in caller scope covers the original QIRF,
the finite graph, and every alias in the original caller packet. -/
theorem ordinary_caller_inclusion_binding (selection : FiniteSelection .ordinary)
    (inclusion : selection.choice = .includeR3) (packet : ByteArray)
    (decision : NativeContext.Decision .ordinary) (work left : Nat)
    (caller : decision.scope = .caller)
    (ok : check ⟨.ordinary,some selection,work,packet⟩ = (.ok decision,left)) :
    ∃ input checked,
      Packet.read packet = .ok input ∧ input.scope = .caller ∧ decision.value = .caller checked ∧
      Nonempty (CheckedCaller.FiniteBinding input.original input.graph input.caller input.indices
        checked work left) ∧
      ∀ scalar, finiteAdmitted .r3 scalar ∧ finiteAdmitted .rInfinity scalar := by
  let request : Request := ⟨.ordinary,some selection,work,packet⟩
  obtain ⟨_,⟨input,read,_,scope,checked,_⟩,admitted,_⟩ :=
    finite_binding request selection rfl decision left ok
  have inputCaller := scope.symm.trans caller
  change ((Gate.lift (Packet.read packet)) >>= Native.ordinaryInput).run work =
    (.ok decision.value,left) at checked
  change Packet.read packet = .ok input at read
  rw [Gate.bind_run, read] at checked
  change (Native.ordinaryInput input).run work = (.ok decision.value,left) at checked
  simp only [Native.ordinaryInput, inputCaller] at checked
  obtain ⟨result,remaining,compared,returned⟩ := Gate.bind_success _ _ _ _ _ checked
  change ((.ok (.caller result) : Except Gate.Error Native.Ordinary),remaining) =
    (.ok decision.value,left) at returned
  have value := (Except.ok.inj (congrArg Prod.fst returned)).symm
  have budget : remaining = left := congrArg Prod.snd returned
  subst remaining
  refine ⟨input,result,read,inputCaller,value,CheckedCaller.finite_binding _ _ _ _ _ _ _ compared,?_⟩
  have both : ∀ scalar, selection.choice.admitted scalar := admitted
  simpa [inclusion, FiniteChoice.admitted] using both

#print axioms ordinary_caller_inclusion_binding

/-- Contract inclusion binds the original typed request and its compared graph,
including the caller aliases when present, in both exact finite domains. -/
theorem contract_inclusion_binding (selection : FiniteSelection .contract)
    (inclusion : selection.choice = .includeR3) (packet : ByteArray)
    (decision : NativeContext.Decision .contract) (work left : Nat)
    (ok : check ⟨.contract,some selection,work,packet⟩ = (.ok decision,left)) :
    ∃ input, Packet.read packet = .ok input ∧ decision.scope = input.scope ∧
      ((input.scope = .execution ∧ Nonempty (CheckedContract.Binding input.original
        input.graph decision.value.2 work left)) ∨
       (input.scope = .caller ∧ Nonempty (CheckedCaller.ContractBinding input.original
        input.graph input.caller input.indices decision.value.2 work left))) ∧
      ∀ scalar, finiteAdmitted .r3 scalar ∧ finiteAdmitted .rInfinity scalar := by
  let request : Request := ⟨.contract,some selection,work,packet⟩
  obtain ⟨_,⟨input,read,_,decisionScope,checked,_⟩,admitted,scopeBound⟩ :=
    finite_binding request selection rfl decision left ok
  change Packet.read packet = .ok input at read
  change (Native.contract packet).run work = (.ok decision.value,left) at checked
  obtain ⟨compared,comparedRead,_,comparedOk⟩ := Native.contract_binding _ _ _ _ checked
  rw [read] at comparedRead
  have same := Except.ok.inj comparedRead
  subst compared
  have both : ∀ scalar, selection.choice.admitted scalar := admitted
  refine ⟨input,read,decisionScope,?_,by simpa [inclusion, FiniteChoice.admitted] using both⟩
  cases scope : input.scope with
  | inspection => exact False.elim (scopeBound inclusion (decisionScope.trans scope))
  | execution =>
    exact .inl ⟨rfl,CheckedContract.check_binding _ _ _ _ _
      (by simpa only [Native.contractInput, scope] using comparedOk)⟩
  | caller =>
    exact .inr ⟨rfl,CheckedCaller.contract_binding _ _ _ _ _ _ _
      (by simpa only [Native.contractInput, scope] using comparedOk)⟩

#print axioms contract_inclusion_binding

end QleisliKernel.Protocol.VerificationRequest
