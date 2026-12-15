# Constitutional records

- [Ratification](ratification-2026.json) transcribes the actual human adoption
  of the exact edition-2026 constitutional text and governance candidate and
  initial Guardian appointment, effective 2026-10-04 (Asia/Tokyo).
- [Initial interpretation adoption](interpretations/initial-2026-adoption.json)
  records the appointed Guardian's subsequent explicit adoption of QS-2026-01,
  PR-2026-01 and RS-2026-01. The [reviewed text](interpretations/initial-2026-reviewed.txt)
  preserves the exact approved packet, including its historical candidate status.
- [Guarantee ledger](guarantees.json) records those three interpretations as
  binding pending broader obligations and two discharged scoped QS guarantees.
  Existing proofs are not automatically admitted as constitutional discharges.
- [Exactness adoption](interpretations/exactness-2026-adoption.json) records
  the Guardian's adoption of EXACT-2026-01 on 2026-10-05. The
  [reviewed supplement](proposals/exactness-2026.md) retains its historical
  candidate status and exact approved bytes. It applies across QS, PR and RS;
  it creates no fourth jurisdiction or discharged guarantee. Ledger schema v5
  retains the three broader obligations, adds the pending supplement, and
  preserves both admitted guarantees and their current evidence bindings.
- [Initial scoped QS admission](guarantees/initial-2026-admission.json) records
  the subsequent human adequacy judgment for the exact
  [reviewed proposal](proposals/initial-guarantees.json): ordinary QLV1 ownership
  and classical scope. Its historical candidate text stays unchanged. The
  [Book explanation](../docs/src/design/initial-guarantees.md) states the exact
  limits. The three broader obligations remain pending.

The [Constitution](../CONSTITUTION.md) is the sole entrenched text.
[Governance](../GOVERNANCE.md) records the current human holder and arrangements.
The [constitutional CI specification](../CONSTITUTIONALCI.md) fixes the
subordinate operational checks, evidence boundaries, limitations and change rules.
The [authority Reference](../docs/src/reference/authority.md) explains the hierarchy;
[initial interpretations](../docs/src/design/initial-interpretations.md) render the
adopted requirements with updated status. GitHub Issues remain the work tracker;
these files record acts, interpreted obligations and evidence.

The human transcripts are provenance, not cryptographic signatures. Their clock
fields are subsequent observations, not timestamps of the human messages. A
hash binds bytes; it cannot establish who authored them.

## Agent startup and handoff

Before development starts or resumes after a model change, new session or
context reset, reconstruct constitutional state from repository originals.
This is a working procedure under the adopted governance, not a new binding
interpretation or a change to the Constitution.

1. Read the [Constitution](../CONSTITUTION.md), [governance](../GOVERNANCE.md),
   [authority hierarchy](../docs/src/reference/authority.md) and
   [ratification](ratification-2026.json). Read the current
   [ledger](guarantees.json), its referenced adopted interpretation texts and
   human adoption records, and the admitted guarantee proposals, admission
   records and current evidence relevant to the work. Conversation summaries,
   prior model conclusions and historical candidate labels do not replace
   those originals or the subsequent actual adoption records.
2. Run `python3 scripts/check_constitution.py` from the repository root.
   Also use `--base-ref` with the exact previously reviewed commit supplied by
   the task or review process to check continuity. Record that commit; an
   unchecked current HEAD or a newly edited expected hash is not an independent
   trusted base. If no trusted base is available, report that continuity was
   not checked against one rather than inventing a baseline.
3. Before dependent changes, report the applicable adopted interpretations,
   protected guarantees, remaining pending obligations, and the check result
   and base used. Preserve each recorded scope and premise. Source/evidence
   identity checks are not a fresh Lean replay, a human adequacy judgment,
   full QS/PR/RS discharge or release approval.
4. If required records are missing, conflicting or fail verification, report
   the concrete problem and stop changes that depend on that unresolved state.
   Do not invent approval, weaken a guarantee, change proof status or rewrite
   protected text, records or expected hashes merely to make a check pass.
   Constitutional judgments remain with the human Guardian; ordinary technical
   repairs within adopted requirements remain ordinary maintenance.

A model or agent change does not require re-ratification or re-adoption of
valid existing decisions. It also does not resume paused development or widen
the user's authorization. Ordinary implementation covered by existing
interpretations requires no fresh Guardian ruling merely because the model
changed. New binding interpretations and guarantee admissions still require
the responsible human's explicit judgment on the concrete reviewed proposal;
admission also requires the applicable checked proof or evidence. AI output,
silence, general permission to develop and passing CI cannot supply that act.

## Ledger admission scope

The ledger is not a catalogue of Lean declarations or development milestones.
Record only guarantees concerning the constitutional QS, PR or RS obligations,
with their defined scope, premises, checked evidence and explicit human admission.
Ordinary helper lemmas, transport proofs and implementation checks stay in proof
sources and validation records. Supporting a ledgered guarantee updates its
current evidence when necessary; it does not automatically create another entry.
The two already admitted scoped QS guarantees retain their protection.
This operational clarification follows Article VI; it adopts no interpretation
or new guarantee.

## Integrity checks and limits

Run `python3 scripts/check_constitution.py` to validate the adopted identities
and current ledger. `--base-ref COMMIT` additionally protects existing
records against the selected base. The earlier bootstrap ledger remains at
`tests/fixtures/constitution_v030/bootstrap-ledger.json`; the explicit new human
interpretation event authorizes that transition, not a proof discharge. The
later admission has its own event, and preserves the preceding pending ledger
at `tests/fixtures/constitution_v030/pending-ledger.json`.
The exactness transition accepts a genuine schema-v4 Git base and separately
protects the new text and adoption event. It rejects removal, rollback,
fabricated discharge and changed bytes during evidence checking. Scoped release
disclosures must retain all four pending interpretation IDs, including EXACT.
The verifier returns the digest of the ledger bytes it actually checked.
Receipt production and release consumption bind that digest to their captured
ledger before reporting readiness; equal counts cannot substitute for identity.

`--require-release-ready` delegates to the scoped release gate. The v0.3.0
gate checks the caller-selected requirements base, acceptance evidence and
same-run producer receipts. For stable v0.3.0 it also checks companion
qualification and, on the tag run, the earlier successful pre-tag record.
The [v0.3.0 audit](../release/v0.3.0-evidence/README.md) records the separate
maintainer decision. The disclosed broader obligations remain pending.

Current evidence is separate from the historical admission. It must bind
the reviewed properties and formalization to current acceptance and artifacts,
with continuity for the protected meanings. A change in semantic representations
requires checked transport support; a source hash or review marker alone cannot
establish it.

The current atomic-Bits profile checks the original decoded root with
[the recovered basis](../lean/Qleisli/HistoricalBasis.lean),
[its denotation](../lean/Qleisli/HistoricalDenotation.lean) and
[the combined transport](../lean/Qleisli/HistoricalRawBasisReview.lean).
The two admitted scopes, premises, original byte and root bindings and
historical baseline stay fixed. The typed reviews check the exact basis
constructors and table action. The legacy full-expression identity profile
remains available for unchanged representations.

The fixed Raw/Basis profile additionally checks the historical operation
meanings in `lean/Qleisli/Semantics/RawLegacy/`, the bidirectional embedding in
`lean/Qleisli/RawRepresentationTransport.lean`, and its fixed
`RawTransportReview.lean`. Its extractor retains the actual current checker,
original-byte witness and root-selection types. Only a fixed namespace/helper
mapping and bound-variable display names differ in the historical semantic
comparison; binder kinds, indices, types, bodies and constructor fields remain
protected. The historical event constructors are checked in their legacy
namespace, and the typed review checks that both readers preserve the entire
event trace under the embedding. Live verification runs all three typed reviews and a fresh extraction. This profile does not itself enable a new opcode or establish
source, decoder, native compiler or runtime preservation.

The [Lean 4.35.0 dependency basis approval](guarantees/lean435-dependency-basis-approval.json)
records the Guardian's decision in [#469](https://github.com/MGYamada/Qleisli/issues/469).
The current Raw/Basis profile fixes the approved Lean revision, the dependency
manifests and the five additional declaration origins. It checks fresh extraction
against the original admitted baseline with the same protected meanings and
original-subject bindings.

### Finite-basis successor qualification

The two admitted guarantees apply to ownership and classical scope of the
original decoded ordinary QLV1 root. The historical replay uses the approved
source archive, Lean 4.30.0, the pinned dependency manifests and the fixed
extractor. Compare the complete output with the admitted extraction under
the historical replay record. [Historical replay](../tests/fixtures/constitution_v030/initial-guarantees-continuity/README.md)

The reader recovers each entry signature and both root interface bases
from the exact artifact in the current native acceptance witness. It preserves
constructor order and rejects atomic `Bits` in the historical basis. The
same witness supplies ownership and classical scope of the selected root.

The [comparison at #1250](https://github.com/MGYamada/Qleisli/pull/1250)
checked the old and new definitions of width, both shape checks, the square
interface and requested table action across the full historical domain.
The [two replays](https://github.com/MGYamada/Qleisli/issues/833#issuecomment-7743331958)
precede the [conditional cutover decision](https://github.com/MGYamada/Qleisli/issues/833#issuecomment-7747574312).
That decision requires the separate successor-only review and CI to pass.
It leaves the QLV1 wire, the admissions and the historical replay unchanged.

To reproduce the comparison, use a clean checkout of
`afd4c55f4045d9ba4f595a0196f74cc9569eed48` with its pinned manifests and
Lean 4.35.0. Its tree matches the merge at
`a2046108d6c10b06fce953707a18d78278c46c92`. Run the following commands
in that checkout. Its `FiniteBasisTransport.lean`, `HistoricalBasisReview.lean`,
`BasisTransportReview.lean` and `basis-transport.stdout.txt` belong to the
comparison. Keep that build separate from the current release checks.

```sh
base=aba8c36426daae03d6c28e3832c0e60e7d1ee3ca
out=$(mktemp -d)
(cd lean-kernel && lake build)
(cd lean && lake build)
python3 scripts/check_successor_continuity.py --base-ref "$base" --emit-record > "$out/comparison.json"
python3 scripts/check_successor_continuity.py --base-ref "$base" --record "$out/comparison.json"
```

The two records at this comparison commit have SHA-256
`b212c20decf87b952f35897e8cc5a0c33af3fc70f96525399962872849ec4dd8`.

The [recovered denotation](../lean/Qleisli/HistoricalDenotation.lean)
uses only the historical constructors recovered from current bytes.
It checks the two historical shape profiles and the exact table program.
The accepted-root theorem starts from the production QLV1 decision. It
preserves ownership, classical scope and the current ordered-port check
even for programs outside the historical basis. For a recovered artifact,
the actual caller and the root interface determine the same signature.
The conclusion includes the requested equation with that signature.

The combined review restores the historical Raw programs and bases from that
same artifact. Every artifact encoded from the historical representation can
be recovered. The reader preserves both arms of each observing branch and
refuses a program containing a Raw constructor outside the historical image.
For the original accepted root, it proves the two historical properties and
exact trace transport. With a caller request, the checked equation concerns
the encoding of that same historical root. [Combined Raw and basis review](../lean/Qleisli/HistoricalRawBasisReview.lean)

The current release verifier runs
`python3 scripts/check_initial_guarantees.py --verify-lean` after the build
and audits. It requires [the combined typed review](../tests/fixtures/constitution_v030/initial-guarantees-continuity/SuccessorReview.lean),
[its twelve axiom reports](../tests/fixtures/constitution_v030/initial-guarantees-continuity/successor-transport.stdout.txt),
[the independent basis review](../tests/fixtures/constitution_v030/initial-guarantees-continuity/RecoveredBasisReview.lean),
the Raw trace review and the fresh extraction. Missing sources, changed
commands or outputs and reintroduction of the retired proofs into the current
source closure fail validation. Saved hashes alone cannot establish a replay.

The [independent review command](../scripts/check_successor_continuity.py)
binds a version 3 record to the reviewed base, current ledger, both scopes,
proof closure, typed reviews and axiom output. Use the same reviewed commit
for both commands in the current checkout. The negative tests first compile
weaker claims on their own, then check rejection at the required types.

```sh
out=$(mktemp -d)
python3 scripts/check_successor_continuity.py --base-ref REVIEWED_COMMIT --emit-record > "$out/successor.json"
python3 scripts/check_successor_continuity.py --base-ref REVIEWED_COMMIT --record "$out/successor.json"
python3 scripts/test_check_successor_continuity.py --verify-lean
```

Changes to the checker or workflow remain subject to review. This implementation
does not complete constitutional CI, prove a Fundamental Theorem, or implement
an automated Article IX correction path. A valid human rectification would need
its concrete record and reviewed enforcement support; editing a hash cannot
authorize it.
