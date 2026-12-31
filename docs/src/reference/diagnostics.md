# Diagnostics and recovery

A **diagnostic** reports one failed check on a source program, a project or an
artifact. It identifies the premise that failed and explains the local rule.
Where a correction exists that preserves the intended semantics, the
diagnostic describes it. An author starts from the rejected expression and its
diagnostic, revises the program, and submits it to the same checker.

A diagnostic describes a failed check. It is not evidence. An accepted handle,
a realization claim or a resource claim requires its own successful check on
the source or artifact that the claim names.

This chapter covers the diagnostics of the `qleisli` CLI for edition 2026. It
describes the two routes that produce them, their JSON form and their codes.
It also gives the guidance that each language boundary offers.

The [inference and discovery boundary](architecture.md#inference-and-explicit-discovery)
explains how to find the canonical rule behind a predictable classical mistake.

## Routes

The CLI checks source through two routes. The table shows which commands
take each one. Both routes use the common checker. They differ in the codes
and the locations that they report.

| Route | Commands |
| --- | --- |
| **Project route** | `qleisli check`, `run`, `sample` and `emit-ir` on a source root |
| **Selected-entry route** | `qleisli check`, `run`, `sample` and `emit-proposal` with `--entry=MODULE::FUNCTION` and `--module=NAME=PATH` |

The sections below state each difference where it applies. A consumer that
handles both routes must not assume that one route has the fields or the codes
of the other.

## The result envelope

A tool that runs a command reads its outcome from one JSON object, the result
envelope. With `--format=json`, a command writes one `qleisli.result`
version-1 object:

| Field | Value |
| --- | --- |
| `format` | `"qleisli.result"` |
| `version` | `1` |
| `command` | The command name |
| `outcome` | `"ok"` or `"error"` |
| `diagnostics` | An array of diagnostic records |
| `result` | The command's result, or `null` when `outcome` is `"error"` |
| `work` | Present with [`--work`](work.md#checking-the-budget) on source commands. Contains per-entry and shared counters. |

Rules:

- When `outcome` is `"error"`, the first entry of `diagnostics` is the error
  that stopped the command. On the project route, warnings from manifests
  captured before the error follow that entry.
- When `outcome` is `"ok"` on the project route, `diagnostics` holds the
  warnings of the run, each with severity `"warning"`. It may be empty.
- On the project route, the process exits with status 2 for the code `usage`
  and with status 1 for every other error.

## The diagnostic record

Each entry of the `diagnostics` array is a diagnostic record. A diagnostic
record has these fields:

| Field | Value |
| --- | --- |
| `code` | A stable category. [Codes](#codes) lists them. |
| `severity` | `"error"` or `"warning"` |
| `message` | Explanatory text for the author |
| `primary` | The [location](#locations) of the failure, or `null` |
| `related` | An array of related notes |

A record may also carry `counterexample`, `ownership_boundary` or
`control_flow_boundary`, as [Refinements](#refinements) describes.

Use `code` and the structured fields for automation. Render `message` for the
author. The text output and the JSON output of a command describe the same
failed rule.

Rules:

- When the callee's checked public effect exceeds the effect required by a
  call, the project-route `effect` diagnostic may carry one related note. Its
  `location` points to the callee's declaration name.
- A project-route `limit` diagnostic during recursive expansion may carry
  one note with the message `recursive expansion started at this call`.
  Its `location` points to the outer call in local source when available.
  The primary diagnostic describes the failed check.
- On both source routes, using a moved classical binding gives
  `ownership` at the offending name. A related note, `classical value
  moved here`, points to the earlier use that moved it. If several arms
  moved the same binding, the note identifies the first such arm in
  source order. This diagnostic has no quantum `ownership_boundary`.
  In Rust, `DiagnosticWithRelated::declaration` carries that location for
  project checks. Selected-source `Error::move_span()` retains the byte
  range even for in-memory source. `Error::move_location()` also gives
  the path and coordinates when loaded from a source file. The compact
  error text used by analysis commands includes both module byte ranges.
- For a source syntax error, `test`, `profile` and `debug` include the
  original file, line and column in both the text and JSON message.
- Other project-route source diagnostics have an empty `related` array.
- `interop --input=qli` loads and checks the project's source, then checks
  the concrete entry and its dependencies for every action, including
  `interop check`. Use `qleisli check .` to check all concrete roots.
  The interop JSON envelope includes the same related locations on source errors.
- An artifact diagnostic, such as one from `verify-ir`, has `primary` equal to
  `null`. Its `related` array holds one note whose `message` is
  `json_pointer: ` followed by the pointer into the artifact, and whose
  `location` is `null`.
- A selected-entry diagnostic can carry up to two related notes. The array
  is empty when none applies. A JSON pointer note, when present, comes
  first and has the same form as the artifact note above.
- When a selected hierarchy's `coefficient_domain` refusal cannot identify
  a single phase, `primary` is `null`. A note with the message
  `selected specialization declared here` gives the selected declaration's
  [location](#locations) as context. It follows the pointer note if present.

Text errors and warnings escape control characters in paths and message text as
`\u{...}`. When the specialization has a path and coordinates, the CLI prints
the context note on the next line in the form
`path:line:column: note: selected specialization declared here`.

### Portable artifact verification

`emit-ir` and `interop emit-ir --input=qli` cannot preserve a separate
typed checking frame. A record or enum in a helper can require that frame
even when `main` returns `Bit`. Other examples include `clean` and `dirty`
workspaces and `with_computed` on a `Q<Bits<n>>` register. A computed
operation on a product can use a different route. The refusal identifies
a source use and suggests `interop emit-qasm` when the terminal OpenQASM
export succeeds. The experimental CUDA-Q and `interop emit-llq` file
routes require portable QIRF. See the [transport boundary](production-boundary.md#ordinary-inputresult-requests).

For `verify-ir`, `format` identifies malformed UTF-8, JSON, or schema in a
QIRF artifact or caller request. `invalid_ir` identifies a failed structural
check after decoding, such as an out-of-range dependency or a dependency
cycle. A failed semantic requirement is `contract`, including a checked
workspace restoration failure. The checker reports `limit` when a size or
work bound prevents it from completing the check.

The version-1 JSON diagnostics for both `verify-ir` and project commands
use `project` for a missing or incompatible checker or an unusable reply.
This includes an incorrect header or request digest, a truncated frame,
the wrong context, an invalid work count or request flag, and disagreement
between the reply and the process status. A replayed reply for a different
stream request also fails the digest check. These failures give no decision
about the input. A correctly framed refusal bound to the request keeps its
usual code on each route.

This distinction also applies to `interop emit-qasm --resources` and to
engineering comparisons. For Rust clients, use
`interop::export_openqasm3_classified(program, true)` for checked resources.
`OpenQasmExportError::Project` carries a checker or transport failure.
`OpenQasmExportError::Export` carries the original export diagnostic.
The existing `export_openqasm3_with_resources` function retains the four
`InteropErrorKind` categories, including its historical `InvalidIr` mapping
for an unusable reply. Neither function returns partial output on failure.

These diagnostic codes describe the failure shown to the caller. The typed
admission outcome identifies whether the checker issued a refusal for the
exact request or whether setup or transport failed.

## Choosing a source root

When the chosen directory declares a nested source root, a missing
module can exist under that root. The loader can suggest
`qleisli run . --qrate` or `qleisli test . --qrate` using the captured
manifest and modules. For a named entry use the source directory itself,
for example `qleisli profile ./src --entry=util::g`. The hint does not
retry the command or change the selected modules.

## Local qrate graph inputs

The frozen graph API requires schema 2 and edition 2026. Each selected
manifest has exactly `name`, `version` and `edition` in `[qrate]`. Each of
`[source]`, `[tests]` and `[docs]` contains only a string `root`. All three
roots participate in capture, even when only source modules are compiled.
Nested manifests in these roots must declare no dependencies. Directory
dependencies select `Qlirgo.toml` ahead of an identical `Qargo.toml`.
An explicit root selection preserves the caller's manifest label in the
request ID. Selecting an identical copy leaves the checked subject unchanged.

Graph diagnostics map primary spans and embedded call sites back to the
original modules. When two origin keys would have the same display path,
`origins()` distinguishes `owner::module#import:item` and
`owner::module#reference:path`. Unambiguous keys retain their original form.

## Locations

A location names the original source bytes of the failure. Its fields depend on
the route.

| Field | Project route | Selected-entry route |
| --- | --- | --- |
| `path` | The file, relative to the source root, with `/` separators | The file, or `null` |
| `module` | Absent | The module name, or `null` |
| `start`, `end` | The half-open byte span in the original source | The same |
| `line`, `column` | One-based coordinates of `start` | The same, when the location has coordinates |

Rules:

- `line` and `column` count Unicode scalar values. A CRLF pair counts as one
  line break.
- On the project route, a file of the bundled standard library has a `path`
  that begins with `std://`.
- The project route does not report a location whose file has no label
  relative to the source root. The record then has `primary` equal to `null`
  and the code `project`.
- On the selected-entry route, the loader computes coordinates from the original
  retained bytes. A missing manifest names the manifest path that was searched.
  When a failure supplies only a module name, `path` comes from its `--module`
  binding if available. Unavailable coordinates are omitted.

## Source-bound edits

A review tool can propose an edit to one captured source file. This is a
separate contract for tools. The CLI result envelope and diagnostic record
above stay unchanged. Explanations, line numbers and examples alone never
authorize a write.

Consider `src/lib.qli` with the following bytes and no trailing newline.

```text
use std::gate::z; use std::gate::x; unitary fn flip(q:Q<Bit>)->Q<Bit>{x(q)}
```

If the private import of `z` is unused, removing just its declaration
leaves the space before the second import in place.

```json
{
  "format": "qleisli.source-edit",
  "version": 1,
  "path": "src/lib.qli",
  "source_sha256": "sha256:84ee6e24024d52d74d8cf4002e8840af2fee614dd58936dc2db153b4d21ed0b9",
  "start": 0,
  "end": 17,
  "replacement": "",
  "applicability": "machine_applicable"
}
```

Each edit is a closed JSON object. Require all eight fields exactly once
with the types shown. Require this format and integer version. Reject
unknown fields, duplicate keys and unsupported values.

- `path` names a captured regular `.qli` file relative to the owning qrate.
  Use `/` between nonempty components. Refuse absolute paths, drive prefixes,
  `.`, `..`, backslashes, NUL, symlinks and paths outside that capture.
- `source_sha256` is `sha256:` followed by the 64 lowercase hexadecimal
  digits of the SHA-256 digest of the entire original file. Preserve the
  original UTF-8 bytes, including the exact line endings.
- `start` and `end` are integers with `0 ≤ start < end ≤ file size` in
  bytes. Replace the half-open range `[start, end)` with the UTF-8 encoding
  of `replacement`. An empty string deletes that range. Neither boundary
  may split a Unicode scalar value or a CRLF pair.
- `review_only` requires human revision. Reserve `machine_applicable` for
  mechanically established intent. The initial repairs cover an unused
  standalone private import and a double negation of a simple classical
  `Bit` binding such as `not not b`. Preserve comments. Refuse conflicting
  advice or ambiguous resolution. Changes to quantum operations, ownership,
  measurement, cleanup, effects or contracts always require human revision.

Preview reads the captured file without changing it. For a batch, require
one path and one digest, reject duplicate or overlapping ranges and use
the original offsets for every edit. Reject the whole batch on failure.

Application requires an explicit request for a particular finding. Bind it
to the same qrate, inputs, tool and lint policy. Recompute the repair from
the current resolved source and require exact agreement with the preview.
Validate the candidate with the ordinary checker and lint rules. Recheck
the file identity and contents immediately before replacing the file.
Refuse stale input, unsupported repairs and any validation failure without
writing. After applying, rerun the ordinary checks and lint on the resulting
input and report their outcomes. Only the ordinary checker can issue an
accepted handle for the revised input.

## Codes

The `code` of a record is its stable category. The common checker classifies
each source failure. The project route maps that
class to its closed version-1 vocabulary. The selected-entry route reports the
class with three spellings merged.

| Common checker class | Project route `code` | Selected-entry route `code` |
| --- | --- | --- |
| `name` | `unknown_name` | `name` |
| `binding` | `ownership` | `name` |
| `shadow` | `type_mismatch` | `name` |
| `cycle` | `recursive_call` | `cycle` |
| `arity` | `arity` | `arity` |
| `static-arity` | `arity` | `static` |
| `type` | `type_mismatch` | `type` |
| `size` | `type_mismatch` | `size` |
| `static` | `type_mismatch` | `static` |
| `ownership` | `ownership` | `ownership` |
| `effect` | `effect` | `effect` |
| `access` | `capability` | `access` |
| `contract` | `contract` | `contract` |
| `unsupported` | `unsupported` | `unsupported` |
| `limit` | `limit` | `limit` |
| Any other class | `project` | The class, unchanged |

The project route also reports these codes outside the common checker:

| Code | Failure |
| --- | --- |
| `parse` | The source does not match the grammar |
| `project` | A missing or incompatible manifest, edition or source file, or a native setup or transport failure |
| `invalid_entry` | A missing or unsuitable entry function |
| `invalid_ir` | IR that fails a structural check, or that the native checker rejects |
| `simulation` | The reference simulator refuses the program, for example because it is not closed |
| `usage` | An invalid command line |

Rules:

- The project route reports a native setup or transport failure, such as a
  missing checker executable, with the code `project`.
- A selected entry reports `io` for a missing checker executable or an
  unusable reply. This applies to Raw and hierarchy, including explicit
  coefficient checks. Examples include a wrong header or request digest,
  a truncated or extra frame, a different context, a missing or duplicate
  obligation and a process status inconsistent with the decision.
  A complete refusal bound to the request with exit status 1 keeps its
  code, including `format` for a malformed request. Transport timeouts
  and byte ceilings retain `limit`.
- Target operations may report `unsupported` and `limit`. The command and the
  reported profile identify the target restriction.

> **Implementation note.** `source_error` in `src/frontend/compile/mod.rs`
> holds the project-route mapping, and `v1_code` in `src/bin/qleisli/json.rs`
> maps setup failures. The conversion from the common checker's error in
> `src/frontend/specialize.rs` merges the three spellings of the
> selected-entry route.

## Refinements

A record can say more than its code and its message. Three optional fields
refine a record where the checker identifies the source rule or a concrete
witness.

| Field | Content | Routes |
| --- | --- | --- |
| `counterexample` | `input_column` and `output_row`, the coordinates of one entry where an exact equation fails | Project route and artifact diagnostics |
| `ownership_boundary` | `boundary` is `"affine_to_linear"`; `reason` and `applies_to` are as below | Both |
| `control_flow_boundary` | `boundary` is `"classical_quantum_control"`; `reason` is as below | Both |

The `message` of a record with a `counterexample` gives the basis labels and
the exact coefficients.

| Field | `reason` values |
| --- | --- |
| `ownership_boundary` | `unresolved_disposal`, `implicit_quantum_disposal`, `clean_workspace_return`, `dirty_workspace_return`, `computed_workspace_return` |
| `control_flow_boundary` | `if_condition`, `qif_control`, `match_selector`, `qmatch_selector`, `for_carry`, `qfor_carry` |

In an `ownership_boundary`, the value of `applies_to` depends on the reason.
It is `"if_live_quantum_owner"` for the reason `unresolved_disposal`, because
the checker inferred no argument type. It is `"live_quantum_owner"` for every
other reason.

## Guidance by boundary

The code, the command, the location and the message together identify a
failure. The guidance describes the corrections that are available. The table
groups the guidance by language boundary. For each boundary, it gives the
project-route code first, and the selected-entry code where it differs.

| Boundary and codes | Guidance |
| --- | --- |
| Source form (`parse`) | Show the recognizable local grammar and the original byte span. The guidance for an invented statement such as `qlet` or `qreturn` can point to ordinary `let` and to the tail expression of the block. A rewritten example undergoes the name, type, effect and ownership checks like any other source. |
| Project and names (`project`, `unknown_name` or `name`, `invalid_entry`) | State which manifest, edition, entry or binding is missing or incompatible. Resolve the declared source identity and use the canonical primitive or checked library path. A derived operation is defined in checked `.qli`. |
| Interface and calls (`type_mismatch` or `type`, `arity`, `recursive_call` or `cycle`) | Identify the required and the supplied interface where available. Regroup a quantum product only when its leaf types and order agree. Thread existing owners through the corrected call or carry. Calls must meet the applicable finite termination rules. |
| Classical move (`ownership`) | Read a copyable field before moving the record or have the consuming helper return it. See [migrating v0.3.x classical values](rust-boundary.md#migrating-v03x-classical-values). |
| Ownership and access (`ownership`, `capability` or `access`) | Identify the live or consumed owner, or the access obligation. Use the owner that the consuming operation returns, or check the premise of the documented access mode and then supply that mode. Preserve linear accounting even for a zero-width owner. An unresolved disposal spelling gets conditional guidance about a live quantum owner. |
| Workspace return (`ownership`, `contract`) | Explain the missing return role or the checked restoration equation. Return the clean scratch at zero, restore dirty scratch including its relationship with the reference, or return the owners that `with_computed` requires for checked uncomputation. |
| Effects and observation (`effect`, `type_mismatch` or `type`) | State the effect of the body or of the callee, and the assertion that it exceeds. For ordinary control on a measurement result, use explicit observation in an `observe` context. For coherent control, retain the quantum selector, the checked arms and the phase. |
| Exact equations (`contract`, `invalid_ir`) | Identify the rejected equation. Where the check yields a concrete witness, show exact coefficients and label input and output in the declared basis order. Investigate phase, axis order and the dependencies of the checked artifact. |
| Realization eligibility (`unsupported`, `limit`) | Name the requested target and the failed premise where known. Retain the closed instance and the available source origin. An unsupported synthesis profile or an insufficient target width describes a restriction on realization. |
| Work and resources (`limit`) | Identify the bound, for example source capacity, exact checking work, or a gate or workspace budget for a target artifact. Use the command and the profile to distinguish these scopes. A checked resource count applies to the artifact that was counted. |

An outer construct may add guidance to a diagnostic. It keeps the original
cause and location.

### Locating exact work limits

When a native response reports only `limit`, the diagnostic names the
checker mode and the exact work allowance sent with the request. The
allowance tells you how much work was available. The response does not
identify the resource that ran out or how much work the checker performed.

When the checker or the frontend specifically reports exhaustion of the
shared exact work budget, project checking can also show the units already
charged and up to three local declarations with the largest charges.
A declaration's charge includes nested calls. A failed request without a
returned work count contributes no additional units to this breakdown.
Other stages can also spend work, so the displayed charges need not add up
to the project total.

Use the module, line and column next to each name to inspect a helper, even
when the last check was in `main`. If the limit surfaced in bundled code,
the message retains that location and the primary span points to the
largest charged local declaration when available. A large charge identifies
a contributor to the shared budget. It does not establish that the declaration
is invalid.

See [parser and control guidance](source-text.md#parser-guidance-for-surface-syntax),
[effect assertions](source-text.md#ordinary-function-effects-and-assertions),
[ownership and workspace examples](rust-boundary.md#conditional-teaching-diagnostics)
and [realization diagnostics](realization.md#current-production-status-and-diagnostics).
The [primitive boundary](primitive-boundary.md) and
[qrate contracts](packages-and-artifacts.md) give the corresponding source and
compatibility rules.

## Conformance cases

The index in `tests/fixtures/authoring_sessions/README.md` points to the
preserved first sources and their diagnostics. Regression tests exercise the
sources and their corrected variants. The suite checks codes and positions in
addition to the wording.

| Retained case or obligation | Conformance checks |
| --- | --- |
| Invented quantum statements and malformed `qif`, `qmatch` or `qfor` headers | `tests/parser.rs` and `tests/cli_json.rs` check the recognized local grammar and the original locations. |
| Ordinary and coherent conditions, selectors and carries | `tests/cli_json.rs` checks boundary reasons and rechecks legitimate corrections with explicit observation or returned owners. |
| Classical use after move | `tests/cli_json.rs` and `tests/rust_boundary_diagnostics.rs` check the original and offending spans through helper calls, public reexports and both source routes. |
| Moved or duplicate owners, unresolved disposal and missing workspace return | `tests/authoring_ergonomics.rs`, `tests/exclusive_access.rs`, `tests/rust_boundary_diagnostics.rs` and `tests/cli_json.rs` verify linear ownership, disposal conditions, and clean, dirty and computed return roles. |
| False effect assertions, ordinary inspection of owners and wrong register shape | `tests/body_effects.rs`, `tests/repair_diagnostics.rs` and `tests/cli_json.rs` check the effect cause, the ordered types and the source location. |
| Phase or permutation counterexample and numerical residue | `tests/cli_json.rs` checks exact labels and coordinates. With `tests/sim.rs`, it checks bounded exact-zero annotations and preservation of numeric outcomes. |
| Source limits, target resource capacity and unsupported realizations | `tests/repair_diagnostics.rs`, `tests/interop.rs` and `tests/cli_json.rs` check source and target limits and locate refusals in the original specialization. |
| Primitive paths and qrate edition | `tests/repair_diagnostics.rs` rechecks canonical replacements, and `tests/editions.rs` checks explicit manifest selection and refusal of unsupported editions. |
| Selected-entry locations and setup failures | `tests/selected_source_cli.rs` and `tests/checked_operations.rs` check the selected-entry location fields and the `io` code. |

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
