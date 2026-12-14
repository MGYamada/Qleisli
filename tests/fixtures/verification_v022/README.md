# VM-22: frozen verification boundaries

The maintained current view is plain line-oriented JSON. The
[canonical codec](../../../scripts/current_metadata.py) accepts exactly one text
per value: one entry per line, nested containers compact up to 480 UTF-8 bytes;
source rows stay on one line and are sorted by path, and the `corpus` and
`comparison` `pinned_files` tables are sorted by key. A re-pin is a one-line
diff, and re-pins of rows at least one line apart merge without conflicts.
Rewrite a hand edit with `python3 scripts/current_metadata.py --write`. Version
and source synchronization (`scripts/maintain_release.py`) writes through the
same codec; there is no legacy-path fallback. The conversion from XZ moved six
`rinf-gmp/` source rows into path order and sorted the keys of the two
`pinned_files` tables; every other decoded value is identical.
Historical reports, original snapshots, released records and their old
path/hash mentions remain byte-identical. The prior views remain in Git: gzip at
[871b1e47](https://github.com/MGYamada/Qleisli/tree/871b1e479b6e8dd08baf0af724fa7da0421e6775/tests/fixtures/verification_v022)
and XZ at [f5a9268f](https://github.com/MGYamada/Qleisli/tree/f5a9268fa392af651c817b0ae321813a6d51c4fc/tests/fixtures/verification_v022).

The test-selection check (#1178) updates the current comparison script
pins for the instrument host, sized QFT, sized QPE readout and VM-22 baseline.
A successful Cargo invocation also needs a positive test count. Their commands,
timeouts, cases, original bytes, expected results and historical logs are
unchanged.

The baseline timeout-diagnostic repair refreshes only the current
`scripts/test_verification_baseline.py` comparison-source pin. Its invocation
helper now retains bounded stdout/stderr before re-raising a timeout. Independent
oracle functions, source cases, requests, commands and success assertions are
unchanged, as are the 60-second deadline and per-stream 1 MiB limit. Historical
artifacts and results are not rebaselined; fresh native CI remains required.

The v0.3.1 comparison checks that the current CLI reports the default
`R_infty` coefficient paradigm when it verifies both the historical and
current artifacts. The comparison-source pin records this assertion.

The #58 prelude integration reviews fourteen changed frontend source pins and
adds the ordinary export resolver and `stdlib/src/prelude.qli`. The two new
lexer tokens describe only the leading module header. The public AST records
module opt-out and import visibility; qualified references and fallible lexical
lookup retain original targets, public effects and source/export dependencies.
The small current native conformance cases compare complete instruments and
independent exact gate meanings rather than issued receipt-ID equality.
This source inventory change adds no language primitive, Raw/Lean constructor,
native acceptance route or budget. Historical packets, comparison artifacts and
requests and both protected scoped guarantees retain their original identities.

The single-file documentation budget repair reviews the project loader's
current source pin. It charges the already captured selecting manifest before
source reading, retaining the public API, legacy policy and initial overflow
refusal. Both Rust versions pass all five capacity tests and strict Clippy;
seven actual CLI observations retain successful Markdown while rejecting the
two prior aggregate-budget counterexamples. No native acceptance or Lean
definition, serialized comparison artifact, request or historical result changes.

The current native-protocol consumer repair deliberately updates only the
`tests/hierarchical_host.rs` comparison-source pin after reviewing its changed
fault test. Current reply context must no longer mask missing/duplicate payload
obligations; the conditional refusal remains, with real native controls for both
APIs. Both Rust versions pass the two diagnostic and three selected instrument
tests and strict target Clippy. Other hierarchy tests receive no credit in that
selection. Original serialized comparison artifacts, requests, historical
reports, production definitions and capacity constants are unchanged.

Implemented for unreleased 0.2.2 on 2026-09-30. Rust remains the production
authority. These development fixtures add no public format, dependency,
acceptance rule or proof. The original baseline comparisons use at most three qubits.

[current inventory](inventory.json) freezes 232 public enum constructors (including
all 19 `RawOp` forms), public signatures and capacity constants in 155 reviewed
source snapshots at that checkpoint, including VM-23 arithmetic and the VM-24 finite component.
Thirty-six coverage groups give producers, consumers, obligations,
replacement packets and executable positive/negative references. Eighteen boundary
contracts distinguish validity from independent semantic requests and retain
types, ordered ports, effects, phases, source/evidence binding and limits.
Twenty-eight capacity scopes distinguish acceptance, transport and execution,
including module-wide grouped-import prefix and documentation copy budgets.
Capacity references exercise representative successes/failures; frozen constants
and guards retain the remaining endpoints without new maximum-size corpus runs.
Source hashes also cover private guards; changing or adding checking code requires
reviewing the inventory and relevant comparisons. This is a source inventory,
not a Rust parser or a proof of coverage/correctness.

The reviewed continuation adds bounded Rust sized source/CLI preparation,
independent initialization-trace validation, named QPE/provider/instrument
checking and exact finite/H discharge. Execution and fresh-shot sampling stay
outside acceptance, interpreting retained actual definitions and preserving
conditional residual/reference states. Native/decoder/Rust correspondence,
general source preservation and future production replacement remain separate.
Reviewed source/API snapshots and small-system harnesses are updated explicitly;
the original 106-source capture and behavioral fixtures remain historical in
`validation.json`. No comparison artifact is rebaselined.

The user-selected v0.2.3 edition update separately reviews frontend configuration:
every filesystem source tree explicitly declares edition 2026 in `Qargo.toml`.
The new manifest reader is inventoried under source configuration, including its
65,536-byte read limit; it introduces no IR acceptance rule or transfer of
authority. The Python version-only change and Rust documentation/configuration
source hashes are refreshed deliberately. Existing public type/IR declarations,
source capacities, frozen comparison bytes, historical reports and external-disabled
schemas are retained. See [Issue 96](https://github.com/MGYamada/Qleisli/issues/96)
and the edition contract.
The [registry review](registry-edition-v023-validation.json) rebuilds/audits both
Lean packages, replays the runtime kernel and exports actual theorem types.
It refreshes only the two package-version source pins; theorem types, domains,
IDs and disabled external entries are unchanged.
The later 0.2.3 corpus extension adds six cases and six semantic faults without
changing this packet's 36-case/12-fault baseline. Its original manifest bytes
are retained in [corpus-manifest.json](corpus-manifest.json) and
[corpus-semantic-faults.json](corpus-semantic-faults.json), with their original
hashes. Current manifests must retain that exact prefix and all original source
pins. Added cases have their own first-source and numerical reports in
[the 0.2.3 session](../../../corpus/authoring/v023-small/session.json).
No behavior or comparison artifact is regenerated.

The v0.2.5 internal refactoring reviews eleven
changed private-body/version hashes and adds eight private modules. Shared CLI
execution, frontend flattening state, finite numerical state/circuit execution,
explicit QIRF field maps and native hierarchy response handling retain published
behavior and capacities. Original artifact/request bytes, comparison harness
pins, corpus census and historical reports are unchanged.
The later Lean refactoring refreshes thirty-two kernel source-body pins and adds
eight bounded-capacity/transport modules. Existing public types, legacy rewrite
names, actual result/work behavior and all original comparison bytes remain.
Source/import and compiled-origin policy explicitly cover each transport child;
registry identity includes its complete source. Universal equality and native
comparisons record the
review without enabling schemas or claiming later migration gates.
The v0.2.2 review repairs explicitly refresh thirteen checking-source snapshots
and two current harness pins, then add eight regression/source pins. Public
declarations and capacities are unchanged except for the additive root
signature/effect preflight method. The new
[review records](../review_v022/README.md) cover capture diagnostics, commuting
QFT candidates, generic/concrete source comparisons and small corpus execution.
Original comparison artifacts, requests, corpus-prefix pins and historical
reports retain their bytes and identities.
The [VM-23 continuation](../verification_v023/README.md) inventories its arithmetic,
reference-data and matrix/capacity proof modules and refreshes the kernel root
and test import hashes. Existing Rust acceptance APIs, capacity constants and
all original comparison bytes remain unchanged. Its separate registry report
rebuilds actual theorem/source identities; no schema or production authority
is enabled.
The [current checkpoint](../authoring_sessions/measured-qpe-v021/checkpoint.md)
separates producer compaction, checker accounting, component proofs and execution.

The coefficient domains remain separate. Finite matrices use exact
`Z[ζ8,1/2]`, with four independent dyadics in ordered basis
`(1, sqrt(2), i, i*sqrt(2))`; entries are row-major, output rows/input columns.
Register field zero is the low bit. Global phase and zero-width owners matter.
The experimental word slice uses modulus 256; the paired T case explicitly
embeds R8 exponent 1 as 32/256. Wider hierarchical dyadic profiles acquire no
implicit finite embedding.

- `finite/`: H, T, Unit scalar, Toffoli, raw-only QuantumIf on Unit and broad
  raw compute/use/uncompute with a target. Each has QIRF1/2 bytes and an
  independently fixed matrix request plus its wrong-global-phase request.
  Rust tests reject aliases, missing Unit owners, changed axes/token/type/domain
  and exhausted work. A separate Python oracle evolves complete complex columns
  and explicitly prepares/uncomputes scratch; it supports only this small slice.
- `source/`: actual emitted artifacts for the six retained simple corpus
  additions and Bell/feedback. The report retains original source paths,
  diagnostics, numerical distributions and ordinary IR decisions. Their
  `request_checked:false` remains explicit; source preservation is unproved.
  Four ownership/effect rejections are replayed. Corpus pins, first attempts,
  notices and the existing 36-case/12-fault report remain intact.
- `native/`: five word artifact/request pairs with independently computed
  decisions, including phase, forged claim, domain and count faults.
- `hierarchy/`: a one-bit H request and phase, zero-repeat leaf and cycle faults.
  The native pass and Rust host freshly check them together; required Rust finite
  premises remain. This conditional path issues no production hierarchy evidence.

[validation.json](validation.json) records performed comparisons and binary
hashes. Full finite/observing Lean replacement is **not implemented**. Parity
in a component slice is not a composed Soundness theorem. Native packaging was
reviewed as explicit source build, audited prebuilt binaries or an optional
bundle; none is selected for production dual checking and Rust-only installation
is preserved.

Run from the repository root with Python 3.11 or later:

```sh
cargo build --bin qleisli
python3 scripts/check_verification_inventory.py
python3 scripts/test_check_verification_inventory.py
python3 scripts/test_test_verification_baseline.py
python3 scripts/test_verification_baseline.py target/debug/qleisli
# Optional, after separately building/auditing the existing kernel:
python3 scripts/test_verification_baseline.py target/debug/qleisli --kernel lean-kernel/.lake/build/bin/qleisli-kernel
```

CI never refreshes snapshots. Explicit capture (`--capture` for source/native/
hierarchy or `QLEISLI_VM22_CAPTURE=<directory>` for the Rust finite test) is a
review operation, not acceptance evidence; review independent requests and
update individual inventory hashes deliberately. Write a new report with
`--report=<path>`; retain historical records. VM-23 starts arithmetic migration
against this baseline under the [staged plan](https://github.com/MGYamada/Qleisli/issues/276).

Local harness code is Apache-2.0. Katas-derived SWAP/Fredkin artifacts retain
Copyright (c) Microsoft Corporation and their
[MIT terms](../../../corpus/upstream/quantum_katas/LICENSE); original translations
and notices remain in corpus. These local fixtures add no external corpus source.

The 2026-10-01 bug repairs (#92/#93/#95) deliberately refresh the sized-source
implementation and two Rust regression-harness pins, and add the private
primitive catalog to the same source group. Public APIs and capacities are
unchanged. Comparison request/artifact bytes, original decisions and historical
reports are unchanged; new tests cover scope metadata, primitive omissions and
source diagnostics. The VM-23 scalar proof extension changes proof source only.

The later v0.2.4 repairs (#116–#119) refresh five frontend/source/CLI snapshots
and two sized regression harness pins. Manifest metadata now rejects symlinks
and non-files before opening; Linux retains the descriptor walk with a targeted
procfs capability error. Direct sized bindings obey module visibility, and
`check` rejects the execution-only basis flag. Public Rust shapes, capacities,
frozen artifact/request bytes and earlier reports remain unchanged. Separate
[validation](../issue_fixes_v024/validation.json) records the actual local scope.

The [0.2.3 review packet](../review_v023/README.md) refreshes five current source
body pins for additive phase/identity aliases and the equivalent bundled QFT
source. Public Rust/IR/Lean declarations and capacities are unchanged. Original
36-case/12-fault comparison sources, bytes and reports remain frozen; later
active corpus improvements preserve first attempts in their own sessions.

The 2026-10-02 selection of v0.2.6 refreshes the Python host and crate-root
source pins for synchronized `__version__` and version-pinned documentation URLs. Public APIs, checking bodies,
capacities, frozen comparison artifacts/requests and historical results are
unchanged. The new six corpus cases and their first sources are recorded
separately in [the v0.2.6 session](../../../corpus/authoring/v026-small/README.md).

The [VM-26 component](../verification_v026/README.md) explicitly refreshes the
kernel/transport/proof import roots, reviewed runtime/proof helpers and tests,
and inventories observation, matrix-free and retained-branch components. The
current census is
recorded by inventory.json. Original public enum surfaces, capacity constants,
comparison bytes, corpus prefixes and historical reports remain unchanged.
The new component adds no production authority or enabled external schema.

The [VM-27 native slice](../verification_v027/README.md) explicitly refreshes
reviewed QIRF/request/H checker, transport, compatible host and version-only
source pins, and inventories four new native modules. Native-only reports are
additive; existing sealed handles remain independently rebuilt. Native response
version 3 is fail-closed, and native versus legacy work counts are separate.
Original public enum families, capacities, comparison artifact/request bytes,
corpus prefixes and historical reports remain unchanged.

The subsequent [VM-27 semantics/decoder extension](../verification_v027/README.md)
reviews seven current checker/import/test-helper sources, inventories two
mathematical bridges, and refreshes the two whole-hierarchy execution harness
pins for native-only acceptance and named-QPE comparisons. It aligns existing
QIRF wire integer bounds; no public Rust shape or capacity changes. Original
comparison artifact/request bytes and previous validation snapshots remain
unchanged. Complete analytic reader-to-operator closure remains open.

The 0.2.8 selection refreshes four current-source pins: Python's version and
Rust crate/parser/interop documentation links. Public surfaces, checking bodies,
capacities, original corpus prefixes and comparison bytes remain unchanged.
[Validation](../releases/v0.2.8/validation.json) records the local checks.

The [VM28 continuation](../verification_v028/README.md) adds an explicit ordinary
CLI/QIRF dual boundary and five checking/transport source modules. Its source
review refreshes the changed CLI/module roots without modifying the frozen
VM22 artifacts or original packaging-options record. Optional fresh audited
bundles are selected only for the new opt-in path; Rust authority remains.
