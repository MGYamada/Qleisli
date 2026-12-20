import Protocol.LoweringBody

/-! Stage 4 of the finite source-evidence comparison. The successful value
depends on the actual stage 3 decision and the exact source-linked trace.
It cannot authorize execution, ownership, Meaning or observation claims.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Protocol.StructuralLowering
open SourceTypes SourceEffectClosure GenericTypeTrace

def profile := "finite-structural-lowering-v1"

structure Evidence where
  version : String
  original : SourceJudgment.Evidence
  events : List Event

/-- Only the equal initial segment can provide instance/caller links on a
mismatch. In particular, never pass through the producer's failing row. -/
structure Refusal where
  reason : Failure
  matched : List Event := []
  deriving Repr

def agreed (proposed observed : List Event) : List Event :=
  ((proposed.zip observed).takeWhile (fun p => decide (p.1 = p.2))).map Prod.fst

theorem agreed_prefix (proposed observed : List Event) :
    List.IsPrefix (agreed proposed observed) observed ∧
    List.IsPrefix (agreed proposed observed) proposed := by
  induction proposed generalizing observed with
  | nil => simp [agreed]
  | cons x xs ih =>
    cases observed with
    | nil => simp [agreed]
    | cons y ys =>
      by_cases h : x = y
      · subst x
        simpa [agreed] using ih ys
      · simp [agreed,h]

def mismatch (proposed observed : List Event) : Refusal :=
  let reason := if proposed.isSublist observed then Failure.missing else Failure.invalid
  ⟨reason,agreed proposed observed⟩

structure Checked (s : SourceJudgment.Subject) (e : Evidence) where
  version : e.version = profile
  original : SourceJudgment.Checked s e.original
  validated : SourceJudgment.check s e.original = .ok original
  structural : read original.derivation = .ok e.events

def check (s : SourceJudgment.Subject) (e : Evidence) : Except Refusal (Checked s e) := do
  if version : e.version = profile then
    match validated : SourceJudgment.check s e.original with
    | .error reason => throw {reason := .source reason}
    | .ok original =>
      match h : read original.derivation with
      | .error reason => throw {reason}
      | .ok events =>
        if same : e.events = events then
          return ⟨version,original,validated,by rw [same]; exact h⟩
        else throw (mismatch e.events events)
  else throw {reason := .unsupported}

/-- The successful comparison has the exact original inputs, the real
caller check and all occurrence intervals. It is a structural binding
theorem, independent of any later source-preservation theorem. -/
theorem check_binding {s e} (c : Checked s e) (_ok : check s e = .ok c) :
    let d := c.original.derivation
    e.original.subject = s ∧ d.input.value.artifact.sources = s.sources ∧
    Judgment.rows d.catalogue = .ok e.original.rows ∧ read d = .ok e.events ∧
    ∃ packet, ExecutionView.Packet.read d.input.packet = .ok packet ∧ packet.scope = .caller ∧
      Nonempty (ExecutionView.CheckedCaller.FiniteBinding packet.original packet.graph packet.caller
        packet.indices d.input.value d.input.work d.input.left) := by
  obtain ⟨subject,original,rows,_⟩ := SourceJudgment.check_binding s e.original c.original c.validated
  exact ⟨subject,original,rows,c.structural,c.original.derivation.input.caller_binding⟩

theorem check_unique {s a b} (x : Checked s a) (y : Checked s b)
    (same : a.original = b.original) : a.events = b.events := by
  cases a
  cases b
  cases same
  have eq := x.validated.symm.trans y.validated
  have h := x.structural
  rw [Except.ok.inj eq,y.structural] at h
  exact (Except.ok.inj h).symm

/-- There is no diagnostic link until the exact subject passes the native
and source checks. Any nonempty failure context is a prefix of both traces. -/
theorem refusal_links {s e r} (failed : check s e = .error r) (hasLinks : r.matched ≠ []) :
    ∃ (original : SourceJudgment.Checked s e.original) (observed : List Event),
      SourceJudgment.check s e.original = .ok original ∧
      read original.derivation = .ok observed ∧
      List.IsPrefix r.matched observed ∧ List.IsPrefix r.matched e.events := by
  unfold check at failed
  split at failed
  · split at failed
    · cases failed; contradiction
    · rename_i original validated
      split at failed
      · cases failed; contradiction
      · rename_i observed replayed
        split at failed
        · cases failed
        · cases failed
          exact ⟨original,observed,validated,replayed,agreed_prefix _ _⟩
  · cases failed; contradiction

end QleisliKernel.Protocol.StructuralLowering
