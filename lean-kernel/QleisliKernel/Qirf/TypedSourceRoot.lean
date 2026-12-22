import QleisliKernel.Qirf.Checked
import QleisliKernel.SourceTypes.SourceRuntimeTrace

/-! Original source coverage for the ordinary and mixed runtime root gates.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Qirf.TypedSourceRoot
open Finite SourceTypes

abbrev Rows := List (String × String)

private def sourceBytes (artifact : Artifact) : Nat :=
  (artifact.sources.toList.map fun row => row.1.utf8ByteSize + row.2.utf8ByteSize).sum

/-- Signature and graph evidence may already cover every supplied row. If
body dependencies are needed, derive their paths from the actual original
body and callees. An ordinary signature already retains its exact original
envelope for the same sources and declaration. -/
def provenance (artifact : Artifact) (owner name : String) (arguments : StaticTypes.Arguments)
    (signatureRows : Rows) (original : Option (OrdinarySignature.Original artifact.sources owner name) := none) :
    WorkM Rows := do
  exactWork (Exact.charge (artifact.entries.size +
    (artifact.entries.toList.map (·.sources.length)).sum +
    (sourceBytes artifact + artifact.sources.size + 1) * (signatureRows.length + 1)))
  -- This coverage pass precedes graph checking. Its bitmap is indexed by
  -- the original receipt rows, whose u32 indices have only been decoded.
  guard (artifact.entries.all fun entry => entry.sources.all (· < artifact.sources.size))
  if Validity.sourcesUsedWithSources artifact signatureRows then
    return signatureRows
  let body ← SourceRuntimeTrace.read artifact.sources owner name arguments original
  SourceTrace.retainStaticRows (signatureRows ++ body.signature.sourceRows ++ body.summary.staticRows)

theorem provenance_indices (artifact : Artifact) (owner name : String)
    (arguments : StaticTypes.Arguments) (signatureRows rows : Rows)
    (original : Option (OrdinarySignature.Original artifact.sources owner name)) (before after : Nat)
    (ok : (provenance artifact owner name arguments signatureRows original).run before = (.ok rows,after)) :
    ∀ entry ∈ artifact.entries, ∀ index ∈ entry.sources, index < artifact.sources.size := by
  unfold provenance at ok
  obtain ⟨_,_,_,ok⟩ := bind_success _ _ _ _ _ ok
  obtain ⟨_,_,inside,_⟩ := bind_success _ _ _ _ _ ok
  intro entry member
  obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp member
  simpa only [List.all_eq_true, decide_eq_true_eq] using
    (Array.all_eq_true.mp (guard_success _ _ _ _ inside).1 i lt)

structure Binding (artifact : Artifact) (order : Array Nat) (owner name : String)
    (arguments : StaticTypes.Arguments) (signatureRows : Rows) (root : Validity.Root)
    (original : Option (OrdinarySignature.Original artifact.sources owner name) := none) where
  rows : Rows
  sourceBudget : SourceBudget
  originalRows : ∃ before after,
    (provenance artifact owner name arguments signatureRows original).run before = (.ok rows,after)
  originalRoot : ∃ before after,
    (Validity.checkRootWithSources artifact order rows).run before = (.ok root,after)

def read (artifact : Artifact) (order : Array Nat) (owner name : String)
    (arguments : StaticTypes.Arguments) (signatureRows : Rows)
    (original : Option (OrdinarySignature.Original artifact.sources owner name) := none)
    (sourceBudget : SourceBudget := .shared) :
    WorkM (Σ root, Binding artifact order owner name arguments signatureRows root original) := do
  let (rows,budget) ← sourceBudget.run <| NaturalAffine.witness (provenance artifact owner name arguments signatureRows original)
  let (_,budget) ← budget.run <| exactWork (Exact.charge (2 * (sourceBytes artifact + artifact.sources.size + 1) *
    (rows.val.length + 1)))
  let budget ← reserveSources artifact budget
  let root ← NaturalAffine.witness (Validity.checkRootWithSources artifact order rows.val)
  return ⟨root.val,⟨rows.val,budget,rows.property,root.property⟩⟩

end QleisliKernel.Qirf.TypedSourceRoot
