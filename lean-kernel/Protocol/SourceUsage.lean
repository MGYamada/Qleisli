import Protocol.UsageLinks

/-! Stage 5 of the internal source comparison. Check the original catalogue
and complete structural trace before comparing any ownership, effect or
executable-access claim. This module issues no accepted execution handles.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.SourceUsage
open SourceTypes SourceEffectClosure GenericTypeTrace

def profile := "finite-source-usage-v1"

structure Evidence where
  version : String
  lowering : StructuralLowering.Evidence
  rows : List Row

inductive Failure where
  | lowering (reason : StructuralLowering.Failure)
  | ownership (reason : SourceOwners.Failure)
  | provider (reason : SourceProviders.Failure)
  | occurrence (index : Nat) (reason : LinkFailure)
  | unsupported | capacity | missing | invalid
  deriving BEq, DecidableEq, Repr

def original {s} (d : SourceJudgment.Derivation s) (i : Fin d.catalogue.records.length) : Bound :=
  let body := d.catalogue.records[i.val]'i.isLt
  ⟨body.id,body.definition.original.envelope.parsedHeader.effect,(d.catalogue.all.get i).inferredEffect⟩

private def reserve {s} (d : SourceJudgment.Derivation s) (events : List StructuralLowering.Event) : Nat :=
  512 * 4096 + 1024 * (d.rows.length + 1) + 4096 * (events.length + 1)

private def links {s} (d : SourceJudgment.Derivation s) (events : List StructuralLowering.Event)
    (trace : SourceOwners.Trace) (demands : List SourceProviders.Demand) :
    Except Failure (List (List Row)) :=
  events.zipIdx.mapM fun (event,i) => (link d events trace demands event i).mapError (.occurrence i)

structure Trace {s} (d : SourceJudgment.Derivation s) (events : List StructuralLowering.Event) where
  capacity : d.rows.length ≤ 1024 ∧ events.length ≤ 512 ∧ reserve d events ≤ d.left
  trace : SourceOwners.Trace
  owners : SourceOwners.read d.catalogue d.rows ((d.left - reserve d events) / 4096) = .ok trace
  demands : List SourceProviders.Demand
  providers : SourceProviders.read d.catalogue d.rows = .ok demands
  instances : List (List Row)
  linked : links d events trace demands = .ok instances

def Trace.rows {s d events} (t : @Trace s d events) : List Row :=
  ((List.finRange d.catalogue.records.length).map fun i => Row.bound (original d i)) ++
    t.trace.events.map Row.usage ++ t.demands.map Row.demand ++ t.instances.flatten

/-- Reserve the full Stage 4 limit first, independently of the number
of literal instructions used. The remaining work bounds per-body source
visits and actions. No supplied row controls a limit or a traversal. -/
def read {s} (d : SourceJudgment.Derivation s) (events : List StructuralLowering.Event) :
    Except Failure (Trace d events) := do
  if capacity : d.rows.length ≤ 1024 ∧ events.length ≤ 512 ∧ reserve d events ≤ d.left then
    match owners : SourceOwners.read d.catalogue d.rows ((d.left - reserve d events) / 4096) with
    | .error e => throw (.ownership e)
    | .ok trace =>
      match providers : SourceProviders.read d.catalogue d.rows with
      | .error e => throw (.provider e)
      | .ok demands =>
        match linked : links d events trace demands with
        | .error e => throw e
        | .ok instances =>
          return ⟨capacity,trace,owners,demands,providers,instances,linked⟩
  else throw .capacity

structure Checked (s : SourceJudgment.Subject) (e : Evidence) where
  version : e.version = profile
  lowering : StructuralLowering.Checked s e.lowering
  validated : StructuralLowering.check s e.lowering = .ok lowering
  trace : Trace lowering.original.derivation e.lowering.events
  traced : read lowering.original.derivation e.lowering.events = .ok trace
  exactRows : e.rows = trace.rows

def check (s : SourceJudgment.Subject) (e : Evidence) : Except Failure (Checked s e) := do
  if version : e.version = profile then
    match validated : StructuralLowering.check s e.lowering with
    | .error r => throw (.lowering r.reason)
    | .ok lower =>
      match traced : read lower.original.derivation e.lowering.events with
      | .error reason => throw reason
      | .ok trace =>
        if same : e.rows = trace.rows then return ⟨version,lower,validated,trace,traced,same⟩
        else if e.rows.isSublist trace.rows then throw .missing
        else throw .invalid
  else throw .unsupported

theorem check_binding {s e} (c : Checked s e) (_ok : check s e = .ok c) :
    let d := c.lowering.original.derivation
    e.lowering.original.subject = s ∧ d.input.value.artifact.sources = s.sources ∧
    Judgment.rows d.catalogue = .ok e.lowering.original.rows ∧
    StructuralLowering.read d = .ok e.lowering.events ∧ d.input.NativeBinding ∧
    read d e.lowering.events = .ok c.trace ∧ e.rows = c.trace.rows := by
  obtain ⟨subject,sources,rows,events,checked⟩ :=
    StructuralLowering.check_binding c.lowering c.validated
  exact ⟨subject,sources,rows,events,checked,c.traced,c.exactRows⟩

/-- Inlining, omission from the active graph and wider annotations leave
the independent original-body bound and least-effect obligation intact. -/
theorem check_effects {s e} (c : Checked s e) (_ok : check s e = .ok c) :
    let d := c.lowering.original.derivation
    ∀ i : Fin d.catalogue.records.length,
      let b := original d i
      Row.bound b ∈ e.rows ∧ SourceEffect.permits b.declared b.principal = true ∧
      ∀ assignment, Lawful (effectEntries d.catalogue.records) assignment →
        SourceEffect.rank b.principal ≤ SourceEffect.rank (assignment b.declaration) := by
  intro d i
  refine ⟨?_,(d.catalogue.all.get i).effectBound,(d.catalogue.all.get i).closure.least⟩
  rw [c.exactRows]
  unfold Trace.rows
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

/-- A unitary annotation on any original declaration forbids an allocation
or observation in every reachable direct source effect, even where the
enclosing executable caller is allowed to observe. -/
theorem check_unitary_sources {s e} (c : Checked s e) (ok : check s e = .ok c) :
    let d := c.lowering.original.derivation
    ∀ i : Fin d.catalogue.records.length, (original d i).declared = some .unitary →
      ∀ entry ∈ effectEntries d.catalogue.records,
        Reach (effectEntries d.catalogue.records) (original d i).declaration entry.id →
          entry.formula.direct = .unitary := by
  intro d i declared entry present reached
  have bound := (check_effects c ok i).2.1
  rw [declared] at bound
  exact (d.catalogue.all.get i).closure.unitary_direct
    (SourceEffect.unitary_permits _ bound) entry present reached

theorem check_unique {s a b} (x : Checked s a) (y : Checked s b)
    (same : a.lowering = b.lowering) : a.rows = b.rows := by
  cases a
  cases b
  cases same
  rcases x with ⟨_,x,hx,left,hl,l⟩
  rcases y with ⟨_,y,hy,right,hr,r⟩
  have eq := Except.ok.inj (hx.symm.trans hy)
  cases eq
  have traces := Except.ok.inj (hl.symm.trans hr)
  cases traces
  exact l.trans r.symm

end QleisliKernel.Protocol.SourceUsage
