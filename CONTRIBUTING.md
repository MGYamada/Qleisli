# Contributing to Qleisli

Read [AGENTS.md](AGENTS.md) before changing the repository; [CLAUDE.md](CLAUDE.md)
contains identical instructions. Update both together: `scripts/check_docs.py`
enforces byte-for-byte equality and the same size limits. They record the
design-first workflow, quantum safety requirements, specification languages,
and required validation. Compatible 0.y.z maintenance uses PATCH; public
breaking changes use MINOR with a recorded migration and acceptance criteria.
The approved exception for v0.3.5 applies only to
[#1373](https://github.com/MGYamada/Qleisli/issues/1373). The
[migration guide](docs/src/reference/rust-boundary.md#migrating-v03x-classical-values)
explains which classical values now move. The separate
[#276](https://github.com/MGYamada/Qleisli/issues/276) exception applied to v0.2.9.

## License of contributions

Unless a file explicitly states otherwise, Qleisli's own source code,
standard library, examples, tests, scripts, Lean proofs, and documentation are
licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE)
for the project attribution.

By intentionally submitting a contribution for inclusion, you provide it
under Apache-2.0, as described in section 5 of that license, unless the file
explicitly has different terms. Contributions to MIT-licensed QuantumKatas
translations remain MIT. Follow the closed three-source [corpus policy](corpus/POLICY.md);
do not add or replace an input source without an explicit user-approved amendment.
Contribute only
material that you have the right to submit under those terms. Contributors
retain their copyright; this policy does not require an assignment of ownership.

Preserve existing copyright, license, and attribution notices. Identify the
origin and license of any third-party material added to the repository, keep
its required notices, and review compatibility before incorporating it.
Dependencies and corpus inputs retain their own licenses. Do not relabel third-party material
as Qleisli-owned code.

Human-written and AI-assisted contributions follow the same review and
verification requirements. An explanation, author identity, or generation
method is not a certificate of quantum correctness or permission to reuse
third-party material.

## Tracking issues

Use [GitHub Discussions](https://github.com/MGYamada/Qleisli/discussions) for public
reports and proposals. Maintainers record ordinary policy decisions in GitHub
Issues and link them to the relevant discussion, documentation, pull request,
and verification results. Follow the Book's
[rule-of-law governance](docs/src/reference/governance.md) chapter.

When creating a GitHub Issue, a local backlog entry is unnecessary. An existing
GitHub Issue also suffices: no duplicate entry, backlog update or A020 ID is
required. Use the Issue to track the problem, relevant evidence, acceptance
criteria and resolution. The legacy backlog is retired; use Issues for new work.

## Documentation cleanup

Follow the [documentation policy](AGENTS.md#documentation-after-the-v030-cleanup).
The v0.3.0-alpha cleanup retains the imaginary-v1 drafts in `docs/src/`
and deletes `docs-old/`. Write new book chapters in `docs/src/` from
adopted decisions, actual code and proofs. Preserve executable source, proofs,
validation artifacts and notices in their source/fixture locations; consult Git
history for retired prose.

The new book uses an external, version-pinned mdBook CLI. Follow the
[documentation build instructions](docs/src/building.md) for local setup and the
boundary between authored specifications, rendering and Qleisli API documentation.

## Recording changes

The [ratified Constitution and appointment](docs/src/design/ratification.md)
took effect on 2026-10-04 (Asia/Tokyo). Follow the
[authority hierarchy](docs/src/reference/authority.md) for subsequent work.
Binding interpretations require the appointed human Guardian's explicit decision;
formal discharge requires the corresponding checked evidence. CI success is neither.
The initial QS-2026-01, PR-2026-01 and RS-2026-01 interpretations are adopted as
binding pending obligations; cite their scope when assessing a change.
The later human admission of two scoped QLV1 ownership/scope guarantees is
recorded separately in `governance/guarantees/initial-2026-admission.json`.
Edition identifies the constitutional regime; syntax changes use release and
compatibility policy and do not select a new edition.

Use the [language-change issue template](.github/ISSUE_TEMPLATE/language-change.md)
and [PR template](.github/PULL_REQUEST_TEMPLATE.md) for the standard
[constitutional impact analysis](docs/src/reference/authority.md#change-and-impact-review).
Language, typing/effects/ownership, static evaluation, operation/Meaning,
instrument, realization/resource, acceptance and normative changes must address
all three jurisdictions, current production/artifact binding, ledger impact,
semantic transport, proof status and assumptions. Changes outside those
boundaries may explain why there is no constitutional impact. Existing adopted
interpretations cover routine implementation work; only a new constitutional
case or dispute needs a new Guardian judgment. A template is a review aid,
not proof of adequacy or an automatic approval.

Record user-visible changes under `Unreleased` in [CHANGELOG.md](CHANGELOG.md).
Explain compatibility effects, including source syntax, public Rust APIs,
quantum meaning, and supported limits. Changes to normative behavior must
update the English specification and relevant acceptance/rejection evidence
in the same change.

Run the checks appropriate to the affected files and record actual results.
Hosted CI runs eight parallel smoke checks, including on tags and manual
dispatches. See the [schedule and local commands](.github/ci/README.md).
Run `bash scripts/validate_local.sh full "$BASE_SHA"` for full validation
from a clean checkout against a reviewed commit. The remaining enforcement
work in Issue #141
must connect interpreted obligations, proofs and current production artifacts.
Use `python3 scripts/test_ci_profiles.py` locally.
For release preparation, check the exact source, packages, installed quickstart,
archive inventories, licenses and full local validation before tagging. Distinguish
paper arguments, finite tests, Lean results, and remaining proof obligations.
Include the registry README and API doctests in that validation. Local release
preparation alone does not authorize an upload; the 0.2.1 upload was separately
authorized by the user on 2026-09-30, subject to rechecking.

## Tags and releases

GitHub Immutable Releases are enabled for this repository from 2026-12-14. A
published release's assets cannot be modified or deleted, and its tag name can
never be used again, even after the release is deleted. Releases up to v0.3.2
are not covered, and their tags stay unsigned annotated tags.

The signing rule applied to v0.3.3. Its published annotated tag
`8c83f7121f12e8a7a008fce841c2421e8ccc8d0e` was unsigned
([#1274](https://github.com/MGYamada/Qleisli/issues/1274)). Preserve the
published tag and assets. The `protect-release-tags` ruleset rejects updates
and deletions of `v*` tags. Correct a mistake in a new version.

Signing, pushing and publication each require separate authorization.
Use a trusted checkout and Git configuration. Confirm that the fetch and
push URLs of `origin` and the GitHub CLI target the release repository.
Set `TAG` to the reviewed version tag and `COMMIT` to the full reviewed
commit ID. Obtain the authorized release signing key independently of
the candidate and check its validity and revocation status.

### Record the authorized signer

Before preparing a new release, review `release/$TAG-signer.txt` separately.
It must contain one OpenSSH public key or the full uppercase fingerprint
of the OpenPGP signing key. Publish that record's immutable link and the
approved fingerprint with the release notes. Set `CRITERIA_COMMIT` to
the full reviewed ancestor ID obtained independently of the candidate.
Set the repository variable `QLEISLI_RELEASE_CRITERIA` to that same ID
for the SSH tag job. A missing record, an unapproved signer or a failed
tag check blocks publication. An OpenPGP release also requires configuring
the reviewed keyring and fingerprint in that job before switching formats.

After the independent release readiness review authenticates the owner's
decision, set `APPROVAL_COMMIT` to the full reviewed commit containing
`release/$TAG-requirements-approval.json`. Pin the same ID in the repository
variable `QLEISLI_RELEASE_APPROVAL` for the tag job. The approval can follow
the candidate. It must be distinct from the tagged revision and from the
reviewed requirements base. Fetch both commits before signing. The tag
check reads the approved requirements by that base and digest and requires
the recorded `candidate` to equal `COMMIT`. An older approval inside the
tagged tree cannot select the candidate. This local comparison does not
authenticate the original human decision.

The new gate applies to future releases. The immutable v0.3.4 tag predates
this record and the required changelog heading. Its signature alone cannot
supply independent evidence of key authorization.

### Rust notices for binary packages

After changing the locked dependencies, run `cargo fetch --locked` and
`python3 scripts/rust_notices.py --write`. Review the declarations, license
texts and attributions in `release/RUST-NOTICES.txt` alongside `Cargo.lock`.
The inventory includes every locked registry crate across the supported
targets, including build dependencies. The generator checks each archive
against its locked digest before reading the original files. Run
`python3 scripts/rust_notices.py` without `--write` to verify the result.
The three-host packaging rehearsal requires that check. Keep any additional
third-party attribution required for other components.

### Before pushing

After signing approval, create the signed tag using the maintainer's
registered GitHub signing key. For SSH, configure `gpg.format ssh`,
`user.signingkey` and `gpg.ssh.allowedSignersFile`. Set `PUBLIC_KEY` to
the **one authorized OpenSSH public key** file for this release. For
OpenPGP, replace the `set --` line below with
`set -- --openpgp-fingerprint "$FINGERPRINT"`. Supply the full fingerprint
of the actual signing key or signing subkey in the trusted local keyring.

```sh
set -eu
git tag -s "$TAG" -m "Qleisli $TAG" "$COMMIT"
git tag -v "$TAG"
set -- --ssh-key "$PUBLIC_KEY"
TAG_OBJECT=$(python3 scripts/check_release_tag.py "$TAG" "$COMMIT" --criteria-commit "$CRITERIA_COMMIT" --approval-commit "$APPROVAL_COMMIT" "$@")
printf '%s\n' "$TAG_OBJECT"
```

Stop on failure. Retain the verified tag object ID with the release review.
The check binds the authorized signature to the tag name and direct commit.
After push approval, push only that object with
`git push origin "$TAG_OBJECT:refs/tags/$TAG"`.

### Before creating the draft and again before publishing

Use the same signer arguments and the recorded pre-push `TAG_OBJECT`.
Run this check at both steps. It verifies the local signature again and
compares the exact tag object with the one advertised by `origin`. Two
different tags can point to the same commit.

```sh
python3 scripts/check_release_tag.py "$TAG" "$COMMIT" --criteria-commit "$CRITERIA_COMMIT" --approval-commit "$APPROVAL_COMMIT" "$@" --remote-object "$TAG_OBJECT"
```

Require the successful tag run for the same object. For the three-host
package layout, review [the guide template](release/INSTALL.md.in) against
the actual publication policy. Update the Book and the template together
if additional records become available. Generate the guide in a fresh
staging directory containing the three final packages before computing
`SHA256SUMS`.

```sh
python3 scripts/render_install.py "${TAG#v}" "$COMMIT" "$STAGING"
```

Stop if the check fails. Create the approved draft for the existing tag
with `gh release create "$TAG" --draft --verify-tag --notes-file NOTES`.
Avoid `--target`, which can create an unsigned lightweight tag. Attach all
approved assets and compare each reported SHA-256 `digest` with the local
file and the release checksums. Confirm the draft and its assets using
`gh release view "$TAG" --json tagName,isDraft,assets`. Repeat the remote
check immediately before a separately approved publication with
`gh release edit "$TAG" --draft=false`.

## Version and source-binding maintenance

Preview all product-version edits and exact-source review requirements with:

```sh
python3 scripts/maintain_release.py --version 0.3.0-alpha --report /tmp/release-plan.json
```

Cargo is authoritative when `--version` is omitted. The plan covers Cargo/lock,
both Lake packages, Python metadata/runtime, std Qargo, the research Cargo
package and current installation snippets. Stable and prerelease selectors
such as `0.3.0-alpha` are supported; dependency and publication-history versions
are never rewritten.
Apply with `--write --refresh-registry` to run the existing complete registry
build/audit/replay, followed by source, metadata, docs and edition checks.
The report retains the exact proposed diffs, hashes and command outcomes.

The [GMP boundary review](rinf-gmp/README.md) binds the complete backend
manifest. Even a version-only edit requires D7 reapproval. Check the exact
diff, reopen the review with `python3 scripts/check_gmp_boundary.py --write-digests`
and record the named reviewer's approval for those exact inputs before running
`python3 scripts/check_gmp_boundary.py` again.

Pass `--inventory-base COMMIT` with the full commit ID that contains the
recorded source bytes when planning against an older checked inventory.
The report compares those files to the recorded hashes before showing their
diffs. It lists source additions, removals and signature changes together
when the inventory needs an explicit review.
The plan also shows the current VM29 development version and surface binding
updates. Version-only changes can carry forward that binding from the checked
inventory. Other surface changes require a separate coverage review.
Existing source drift requires inspection and explicit `--review-source PATH`;
matching public signatures alone never approve implementation changes. New
public surfaces require an inventory and [VM29 coverage](tests/fixtures/verification_v029/README.md)
review. A failed audit leaves a failed report; it does not certify the edits.
Release prose and milestone decisions still require editorial review.

Corpus `--report` files are atomically checkpointed after every completed case.
`status: incomplete` or `failed` never means acceptance, even if some rows passed.
Failures retain case/stage, diagnostics and available input identities; each new
run replaces a stale success before starting validation.

## Executable verification kernel

Production acceptance belongs to the Mathlib-free
[lean-kernel](lean-kernel/README.md); Rust retains frontend and untrusted
backend work. Broader backend migration to Lean 4 is a long-term goal without
a selected release, as recorded in [ROADMAP.md](ROADMAP.md#long-term-goal-backend-implementation-in-lean-4).
That executable package depends on Lean 4.35.0 Init/Std only; Mathlib remains in
the separate proof/model package. Follow the package's build, compiled audit,
proof replay and native differential checks when changing its code. Development
Python checks require Python 3.11 or later; Rust's minimum remains 1.85.0.
Record the actual theorem scope and residual native/transport assumptions.

## Community development from v0.5

Qleisli currently develops through an individual-led effort with public source
and checks. The adopted roadmap
plans broader community development from v0.5 onward, anchored in the
Qleisli Soundness Theorem.
Contributions and review can begin before that milestone.

During 0.4.x, prepare reproducible contributor setup, bounded issues, proof/code
review requirements, maintainer responsibilities and release/security reporting
procedures. At v0.5.0, publish the theorem, its coverage and assumptions, review
results and reproduction commands. Thereafter expand participation in the
kernel, source tooling, algorithms, examples and documentation through those
processes. These are planned deliverables; no additional maintainer roles or
completed external reviews are claimed. Existing licensing and corpus policy
continue to apply.

## Standard-library contributions

Until v0.5.0, do not expand `stdlib` as a general rule; add algorithms to
`corpus` under its existing source/license policy. From v0.5.0, grow the library
as a mathlib-style open-source effort with shared mathematical conventions and
reviewed contributions. Read [STDLIB.md](STDLIB.md) and compare its existing reference implementations
with their source and independent evidence.

Specify the meaning/phase, encoding, owner transitions, entry/access premises,
scratch return, approximation and resource model before selecting an optimized
implementation. Show source checks, semantic tests, actual-IR proofs, source
preservation and specification review as distinct scoped results. Keep general
borrow syntax and final parameterized APIs in the language specification process.
The retired template/pilot prose is no longer required by CI. Planned `qlippy`
tooling issues no semantic acceptance evidence.
Follow the existing reuse/adoption and compatibility rules rather than treating
corpus frequency or a successful linter as standard adoption.

Runtime tests require a freshly built native checker. Run `(cd lean-kernel &&
lake build && lake env lean -DwarningAsError=true Audit.lean)`, then export
`QLEISLI_KERNEL` as the absolute path to its `.lake/build/bin/qleisli-kernel`.
The explicitly approved v0.2.9 exception removes Rust acceptance; Cargo builds
and API documentation still need only Rust. Missing checker tests unset the
variable in child processes so they cannot fall back to a development checkout.
