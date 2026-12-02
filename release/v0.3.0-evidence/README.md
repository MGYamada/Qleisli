# Stable v0.3.0 final audit

Masahiko G. Yamada, acting as project maintainer, approved three decisions
after publication on 2026-11-30 JST. He approved the exact stable requirements
base and six supplemental criteria, the exact tagged acceptance packet, and
retention of the published release. The recorded decision date is distinct from
the earlier publication date. The record locates an attributable post-release
approval. The historical search for a contemporaneous approval is recorded in
the issue. [Maintainer decision](https://github.com/MGYamada/Qleisli/issues/770#issuecomment-7265408805) ·
[Issue #770](https://github.com/MGYamada/Qleisli/issues/770)

| Approved item | Exact identity |
| --- | --- |
| Published product | v0.3.0, edition 2026, commit `c0bbd76238a773b3c532611782fe9d46fc2750be`, tree `7469dafe42252ed852576f0fca2594e5a0fbfed3`, published 2026-11-23 03:47:19 JST. [GitHub release](https://github.com/MGYamada/Qleisli/releases/tag/v0.3.0) |
| Stable requirements | Base `d0d73c48f6efe10d68a95387e9d22ad78dc62524`, supplement SHA-256 `beb43240bf8f1d254e1feec956bce739d9500955f27ec9ea803144ebfc20c781`, frozen baseline SHA-256 `00f95429a72489e3bdd2b41f20dc7859d53d25ece050496eae16119db419c53b`. |
| Tagged packet | Git blob `c7e76963300ce986c849bc31118fe8ddf40b4bf6`. 935 updated baseline evidence rows and six stable criteria. [Immutable packet](https://github.com/MGYamada/Qleisli/blob/c0bbd76238a773b3c532611782fe9d46fc2750be/release/stable-acceptance-review.md) |
| Companion candidate | qlirgo 0.2.0 at `b4010e93d14c27b755b3c72e6f02ec78fae4436c`. The receipt covers the exact candidate package across the three named hosts. [Pinned source](https://github.com/MGYamada/qlirgo/tree/b4010e93d14c27b755b3c72e6f02ec78fae4436c) |

## Readiness and retained evidence

The pre-tag workflow on `main` and the tag workflow each report
`ready-scoped-candidate` for the same commit and tree. Pre-tag run
`45029110449` attempt 1 completed at 16:03:24 UTC on 2026-11-22. The
tag run `45042353176` attempt 1 started at 16:10:44 UTC. Each had
29 successful jobs. The tag gate checked the prior pre-tag record and
its own same-attempt evidence. The observations retain the Actions run
and job records and the readiness JSON emitted by each live job.
[Pre-tag job](https://github.com/MGYamada/Qleisli/actions/runs/45029110449/job/137267117094) ·
[Tag job](https://github.com/MGYamada/Qleisli/actions/runs/45042353176/job/137312693511) ·
[Observations](observations.json)

| Retained record | Scope |
| --- | --- |
| [Pre-tag archive](actions-14762026954.zip) | Exact Actions ZIP for the approved tagged commit, base, digests and pinned companion. |
| [Earlier package reports](earlier-package-reports.zip) | The earlier candidate's package report and command logs preserved byte for byte. The original Actions archive SHA-256 and the independently checked member hashes of the earlier crate and source tar are in the observations. |
| [Earlier distribution archive](actions-14751149285.zip) | Exact Actions ZIP for the joined distribution and clean-install result. Its report binds the earlier package report by digest. |
| [Earlier native comparisons](actions-14751241982.zip) | Exact Actions ZIP. 73 tasks for the earlier candidate passed. |
| [Tag native comparisons](actions-14765099796.zip) | Exact Actions ZIP. The same 73 tasks passed for the tagged candidate. |
| [Published evidence bundle](qleisli-0.3.0-validation-evidence.zip) and [release validation](release-validation.json) | Exact copies of the published records, including same-run distribution, Lean replay and companion receipts. |

The 2026-12-02 audit matched the five original Actions ZIP digests to
GitHub metadata, checked the earlier package payloads against their report,
and matched the published evidence files to their release-asset digests.
It compared the tag distribution receipt's crate and source archive hashes
with the published GitHub asset metadata. The original Actions package ZIP
included the 212 MB earlier source tar and an earlier crate. The durable
record retains their verified digests and the report and logs. The retained
records can be checked after the Actions retention window with
`shasum -a 256 -c SHA256SUMS` from this directory.
[Checksums](SHA256SUMS) · [Asset provenance follow-up #766](https://github.com/MGYamada/Qleisli/issues/766)

## Checklist reconciliation

- [#698](https://github.com/MGYamada/Qleisli/issues/698) covers the technical
  stable gate. The historical tag and pre-tag outputs establish the hosted
  acceptance criteria. The [readiness regression suite](../../scripts/test_check_release_ready.py)
  covers the historical paths and missing or mismatched evidence.
- [#276](https://github.com/MGYamada/Qleisli/issues/276) covers production
  adoption. The [retained cutover validation](../../tests/fixtures/verification_v029/cutover/README.md)
  records the public routes, the 799-pair replay and independent small-system
  checks. [Published v0.2.9 validation](../../tests/fixtures/releases/v0.2.9/publication.json)
  and the stable v0.3.0 receipts cover proof replay, packaging, installation
  and platform checks. The earlier capacity deferrals and [full Soundness
  milestone #202](https://github.com/MGYamada/Qleisli/issues/202) retain their
  separate scope.

The two adopted QLV1 guarantees cover the recorded ordinary root ownership
and classical scope. QS-2026-01, PR-2026-01, RS-2026-01 and EXACT-2026-01
remain pending. The v0.3.1 gate requires a separate approval bound to its
exact requirements commit and digest. [Constitutional ledger](../../governance/guarantees.json) ·
[Next release gate #703](https://github.com/MGYamada/Qleisli/issues/703)

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
