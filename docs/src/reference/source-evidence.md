# Source evidence obligations

The Source Evidence Checker uses the existing Lean verifier and versioned
typed request. Stage 1 specifies the obligations and exercises diagnostic
handoff with a bounded fixture. Stage 2 implements immutable evidence
transport in the supported routes below. Stage 3 independently compares
source judgments in the [finite project fragment](#stage-3-finite-project-fragment).
Stage 4 checks [ordered occurrence intervals](#stage-4-structural-lowering)
against that subject. Stage 5 compares [usage and executable access](#stage-5-usage-and-executable-access)
for the original declarations and those intervals. The
[production boundary](production-boundary.md) governs admission. The later
stages establish correspondence between original `.qli` and a checked
artifact under the supported source interpretation.

## Subject and scope

A source claim identifies the edition, qrate and dependency closure, exact
original source bytes and paths, original declarations, closed instantiations,
claimed contracts and supported profile. Each concrete claim identifies the
exact retained typed Raw or QIRF artifact, any execution view, request bytes and
selector. Evidence binds to the same subject and to each prerequisite
declaration, provider and Meaning. The request's digest identifies its exact
bytes. A separate derivation establishes the source judgment.

The ordinary and runtime root checkers validate each `identity.sources`
index against the original source table before marking rows as used.
An out-of-range index at this check yields `invalid_ir`. A malformed
request must not trigger a runtime panic, even on a path that rejects it.

The ordinary root, mixed runtime root and version-5 source context use stage 2 identity
transport. The view binds the original QIRF and typed request bytes. The
compared graph includes the exact source table and dependency evidence. The
mixed request names the selected declaration and ordered Basis and Nat actuals.
The version-5 request also retains original call and branch positions,
provider identities, and grouped Meaning references. Native rechecking and
nested OpenQASM placement recheck the same view. These source boundaries
require the two digests and the artifact evidence DAG.

The required set is the union of the rows below that apply to the declared
source and profile. It is derived from the original declarations, declared
contracts and closed subjects, independently of the producer's choice of
lowering route. A supported source claim with several projections has the same
source obligations on each projection. Keep the mode-specific artifact checks
and each independently supplied request. The [common source judgment](source-text.md)
applies to every original declaration and body, including unused declarations,
both arms and zero-iteration bodies. Check each closed instance that the
contract requires. Only the supported dynamic obligations depend on active
execution. For example, an exclusively zero-iteration site can have no emitted
control interval after the original source call has been checked.

## Artifact evidence DAG

The `artifact-evidence-dag-v1` record follows the typed fields. Its first
array has one row per original program. Each row contains the sorted
dependency node IDs, including repeated uses. A dependency node ID is the
number of programs plus the original evidence entry index. The complete
typed view retains the call order separately.

Its second array has one row per original evidence entry. Each row names
the implementation program, the circuit target program or the literal
Meaning kind, and the ordered original source row indices. Lean derives both
arrays from the artifact used by its existing acyclicity and reachability
checks. Rust retains the original dependency rows alongside the decoded
programs and receipts. The byte identities and full typed view cover
source text, exact program bodies and Meaning tables.

The original-source obligation DAG also requires evidence for each applicable
contract occurrence. The obligation rules below define that evidence.

For an accepted version-5 Qmatch request, Lean binds each pending obligation
in the checked scope to the corresponding row of the original source duty
queue and a unique discharge. This binding uses the original QIRF and typed
request bytes of the successful native execution packet.

## Closed obligation set

| Tag | Required evidence and source judgment | Existing checks and outstanding connection |
| --- | --- | --- |
| `identity` | Exact original sources, declaration and occurrence identities, dependency/provider and Meaning origins, artifact/request bytes and scope | Native binds its typed request and retained views. The complete original-source-to-request binding is stage 2. |
| `source_judgment` | Grammar, imports, original typing and static obligations for every body, including dormant sites | The common frontend checks original bodies. Independent coverage of that judgment is a source-evidence obligation. |
| `specialization` | Complete ordered static bindings, constrained natural computations, original declarations, instances and actual call occurrences | Bounded producer checking and selected source replays cover particular closed forms. Replay of every required substitution and its origin is pending. |
| `lowering` | Original operand and result positions, evaluation order, selection/fold decisions and an exhaustive mapping to actual ordered artifact events | Matching replays exist for named finite source fragments. A valid artifact also needs the separate source correspondence. |
| `ownership` | Original consumption, flow, complete type trees, ordered input/output owners, joins and explicit drop/finish if admitted | Lean checks the actual artifact and bounded original source bindings where those modes require them. Owner-flow correspondence across all admitted projections is pending. |
| `effect` | Original declared and inferred effects and their refinement through calls, branches and elaboration | Native checks its typed artifact's effect. Each source result needs evidence that the original call and clause justify it. |
| `capability` | Bound original provider, closed `Op` arguments, access and each required inverse/control obligation and ordered sector | Independent encoded and sector requests check bounded actual ports. Each protection claim requires a source-provider and occurrence binding. |
| `meaning` | Original independent specification source, typed signature, ordered ports and exact equation for the actual implementation, with dependencies | Finite leaf, encoded, nominal-carrier and supported `qmatch` component checks cover their requested equations. Record missing source relations even when the equation holds. |
| `phase_order` | Exact phase, basis/axis order, argument and result order, tuple association, and reference-sensitive effect of the lowering | Exact finite and checked component views retain these distinctions. Composition across source transformations is stage 8. |
| `observation` | Original consuming `measure_z` or admitted `Observe`, ordered outcomes, branch and feed-forward ownership, and exact requested instrument behavior | Runtime and instrument requests check their bounded original roots and scopes. General source `Observe` correspondence requires a separate check. |
| `workspace` | Original initialization, ownership and exact clean or dirty restoration equation for every live input and applicable reference | Computed, encoded, sector and placement profiles have separate checks, each with explicit restoration scope. |
| `bounds` | Chosen profile and exact widths/types, static limits, recorded work and independent transport and execution limits | Exceeded budgets refuse that bounded obligation. Source work, exact work, execution resources, target PR and quantitative RS require distinct evidence. |

## Profiles and refusals

| Subject | Artifact scope | Source evidence coverage |
| --- | --- | --- |
| Finite project | Finite Raw/QIRF root, closed body artifacts, optional ordinary/runtime, checked-operation and independent contract requests | Cover the original project and all required closed bodies. Apply the root and scoped result checks independently. Full source coverage requires an independent correspondence check. |
| Selected Raw | Actual selected original definition and closed arguments, emitted Raw/QIRF plus native result, sector and supported component requests | The complete original selected subject includes inactive source obligations, full ordered ports and occurrence-specific intervals. Unsupported projections stay unavailable. |
| Selected hierarchy | Source-bound proposed graph, named instantiations, child dependencies, checked ordered finite leaves and the requested hierarchy scope | Check the same original claims at the correct graph nodes. Pending hierarchy and engineering results retain their narrower scopes. Caller and child obligations require their own source evidence. |
| Direct Raw or foreign input | Its explicit artifact, importer/adapter and independent contract or target request | Artifact-only policy for this checker. Any foreign-source or target correspondence uses its own stated contract and evidence. |

Keep three classes of limit separate. Logical shape includes complete type
trees and distinct `Unit`, `Bit`, `Bits<0>` and `Bits<1>`. The finite project
checks a closed basis width with `u32` dimensions and bounds its type trees to
depth 64 and 4,096 nodes. Each ordered Raw/QIRF quantum port has an explicit
wire list and a `u8` width. The structural regression checks 100 ordered wires.
Selected Raw and structural hierarchy share a separate limit of 16 live wires
across call frames. Explicit basis tables retain their twelve-bit limit. See
the [type capacities](type-model.md#capacities) and
[primitive limits](primitive-boundary.md).

Dense exact profiles keep the six-bit baseline and the narrower limits of
individual checks. Gate B qualified seven-bit exact pure leaves. Gate C added
qualifying eight-bit pure-leaf requests. The matrix reader admits dimensions of
up to 256. A qualifying square eight-bit pure-leaf request in execution
scope under `--qirf-contract` can use 40,000,000
shared exact-work units. That allowance requires one full-width circuit and
an unchanged output order. Observing
contract reconstruction has a seven-quantum-bit limit. Exact sectors, computed
workspaces, engineering comparisons and exact-zero presentation retain their
six-bit limits. Use the limits of the exact requested profile.
Dense capacity and symbolic-family validity each require their own evidence.

Transport profiles enforce their own byte and time limits. For example, the
existing QLV3 envelope is limited to 64 MiB, native comparisons constrain
individual QIRF and request fields to 16 MiB, and Rust has distinct finite and
hierarchical response ceilings. Validator bounds include a 20,000,000-unit
default exact-work budget. Frontend, graph, simulation and realized-resource
limits have their own budgets. Use the budget of the exact requested profile.
[Execution envelopes](execution-view.md) and the
[native transport API](production-boundary.md) document the implemented bounds.

The internal refusal class is one of `unsupported_profile`, `missing_evidence`,
`invalid_evidence`, and `resource_limit`. Unsupported covers a profile for
which the judgment is unavailable. Missing covers absent prerequisites within
a supported profile. Invalid covers supplied evidence that fails identity,
typing, coverage or its required equation. Limit covers a concrete exhausted
budget. Choose the applicable profile and scope first, then check obligations
in the listed tag order and occurrences in retained source order. An exhausted
stage returns its limit, without inspecting later obligations. Invalid reply
syntax or a different reply request digest is a protocol failure. A locator
for a different snapshot or artifact has unusable optional provenance.

Keep the original native diagnostic code and available reason/details. A
semantic equation refusal retains `contract` or its existing specialized
workspace code. A malformed evidence identity inside the checked payload can
retain `invalid_ir`. Capacity uses `limit`, and a host-declared unsupported
route retains `unsupported`. The ordinary native reply vocabulary and the
project/selected infrastructure mappings follow
[native framing](execution-view.md#the-native-reply) and
[diagnostics](diagnostics.md).

## Internal diagnostic handoff

A typed refusal binds the request, original snapshot and actual artifact. Its
optional locator identifies the failed obligation and a stable occurrence key
within the request, with an instantiation identity and an event within that
instance. Provenance must bind the same subject. Only an unambiguous occurrence
maps to an original path and valid nonempty UTF-8 byte span. Source coordinates
are derived using the existing original-byte diagnostic helper. Follow
immediate caller links only when each source call site is unique and its
callee instantiation matches the current frame. Report the failure-anchored
prefix in innermost-first order and stop at the first unresolved edge or bound.
Keep code and detail when optional provenance cannot be used. Rust presents
Lean's refusal using structured keys.

When the independently checked ordinary root, mixed runtime root or
version-5 source context disagrees with a well-framed view, Lean adds a
locator to the existing `decoded_view` refusal. The ordinary reply digest
identifies the complete QLR1 request. The locator identifies the
`invalid_evidence` class and the `identity` obligation at the request level.
Its occurrence field is `-`. The [native reply](execution-view.md#the-native-reply)
defines the seven fields shared by the source locators.

The extension carries SHA-256 digests of the original typed request, QIRF
artifact and source table. The source table digest starts with
`qleisli.source-evidence-snapshot-v1` and a NUL. It then includes each module
and original source in table order. Each UTF-8 field starts with its
little-endian 32-bit byte length.

Rust discards the optional locator if the artifact or unique source table
cannot corroborate it. Malformed extension fields and mismatched request
digests fail as protocol errors. This reply has a 365-byte wire limit,
including the common header and full request digest.

When a version-5 Qmatch selection leaves a required Meaning obligation
uncovered after native reconciliation, Lean keeps the existing `contract`
refusal. The optional locator uses the first uncovered row in original queue
order. The row identifies the original invocation and duty. A colon-separated
field records the queue row, source table row and half-open UTF-8 byte range.
The range covers the first checked token of the original obligation.
A row with no candidate reports `missing_evidence`, and a row with unusable
candidates reports `invalid_evidence`. Rust keeps the diagnostic if the supplied
source span cannot be corroborated. The version-5 reply ceiling is 402 bytes,
including the common header and full request digest.

An unsupported version-5 readout can also carry a locator after `contract`.
Its class is `unsupported_source`, its obligation is `readout` and its final
field is `sourceRow:startByte:endByte` with a half-open UTF-8 byte range.
The Meaning locator uses `meaning` and prefixes that field with the queue
row and a colon. A version-5 `limit` refusal can name the exhausted
allowance. The line `exact_work` identifies the selected entry and
`source_work` identifies the original source checks. The next two lines
give the amount already charged and the next amount requested. The
checker refuses that debit without spending it. Arithmetic capacity
overflow carries only `exact_capacity`. See the
[native reply fields](execution-view.md#the-native-reply) for the limits
and scopes.

The version-5 transport regression starts from an accepted Qmatch case and adds
an uncovered `checked_op` in an unused original declaration. Rust invokes Lean
with that source and the existing typed request. It keeps the native locator
for the corroborating subject, preserves the same refusal without a locator
for an absent or stale artifact, and reports a protocol error for different
typed request bytes.

The stage 1 diagnostic test uses an edition-2026 `.qli` project from
`tests/fixtures/source_evidence_v031/`. The current CLI must emit the exact
retained `main.qirf`. For 0.3.2 through 0.3.5, the versioned fixture supplies
`main.qlr` and `refusal.txt` for the same project and QIRF. Only the product
version in the request and the bound request digest in the reply change.
The Lean fixture reads the matching ordinary request, checks that its
caller-scoped payload contains that QIRF, and
runs native acceptance on the exact request. It then encodes a synthetic
later-stage Meaning refusal for those bytes. The refusal's line encoding and
limits serve this diagnostic experiment.

The fixture source digest is SHA-256 of `qleisli.stage1-fixture-source-v1`
followed by a NUL and the ordered `main.qli`, `bridge.qli`, `leaf.qli` and
`Qlirgo.toml` entries. Each entry contains the path and file bytes, each prefixed
with its byte length as a little-endian `u32`. Lean and Rust independently
recompute those bytes and the digests of the request and artifact. The native
kernel CI job compares the Lean fixture output against `refusal.txt`. The
Rust tests consume that exact refusal with the bounded occurrence table.

The leaf failure in instance 5 resolves through intermediate instance 3 to the
second `forward` in `main.qli`. Instance 4 shares the leaf declaration and the
intermediate call span, with its own caller link to the first `forward`. The
Unicode comment preceding the failure exercises byte spans and displayed
columns.

| Bounded case | Required observation |
| --- | --- |
| Valid finite or selected instance | List all applicable tags with the same original identity, complete type tree and exact independently checked artifact/request. |
| Typed hierarchy with independent finite leaves | List obligations at root, caller and leaves. Report missing child evidence even when the root artifact is valid. |
| Dormant declaration, untaken arm or zero-iteration fold | Keep original source judgments and type/effect/provider obligations. Record explicitly when an emitted interval is absent under the profile. |
| Swapped request, sources, provider or exact artifact | Refuse mismatched input evidence. A mismatched reply uses the protocol-error path. |
| Omitted required evidence, bad equation and exhausted budget | Distinguish missing, invalid and limit refusals and keep the original code and failure reason. |
| Logical wide source or unavailable dense profile | Diagnose the actual profile or budget. Use the recorded limits for the bounded dense checks. |
| Cross-file refusal with two calls to one callee | Recover the selected occurrence and its immediate caller chain, preserving exact source coordinates. |
| Missing, stale, invalid or ambiguous optional provenance | Preserve refusal details and retain only an anchored, unambiguous prefix. Invalid framing is a protocol error. |

## Stage 2 regression coverage

With the matching audited native checker selected, the ordinary-root,
runtime-root and version-5 Qmatch Rust tests submit a retained view to Lean.
Lean reconstructs the expected view from the checked artifact and typed
request and compares the encoded bytes. The regression cases exercise these
specific boundaries.

| Check | Covered cases |
| --- | --- |
| Framing and byte identity | An exact view passes. Re-encoding the same artifact or request changes its identity. An old view or unknown evidence version is refused, as are views with a missing required field or an extra field. |
| Inputs and dependencies | Changes to intermediate source text, provider and Meaning order, contract entries, source links and dependency uses are refused even with the original typed request or a refreshed byte digest. |
| Native refusal transport | The request-bound locator survives with the matching source and artifact. Absent, stale or ambiguous provenance leaves the original refusal intact. A malformed reply or wrong request identity yields a protocol error. |

The first two rows are exercised by the Rust test modules
`interchange::native::ordinary_root::tests`,
`interchange::native::runtime_root::tests` and
`interchange::native::qmatch::tests`. The third also uses the production
locator decoder tests and the `source_evidence_diagnostics` integration
suite. All three routes retain the existing native mode's acceptance check.

## Stage 3 finite project fragment

The internal Lean comparison `Protocol.SourceJudgment.check` accepts an
independent subject and a proposed list of typed rows. The subject binds the
exact manifest, ordered source paths and UTF-8 text, entry and full QLR1
request. The kernel first rechecks the selected finite decision, including
the QLV3 edition, original QLV1, graph, caller view and alias indices.
The decoded source table must equal the independently supplied table.
The comparison does not rely on producer AST flags or digest equality.

The initial `finite-project-judgments-v1` profile has these limits.

- One schema-2 qrate with the exact minimal edition 2026 manifest from the
  [study](https://github.com/MGYamada/Qleisli/tree/main/tests/fixtures/authoring_sessions/source-judgments-v033/attempt-05).
  Each module has a simple identifier and disables the implicit prelude.
  The public entry is `observe fn main() -> Bit` in module `main`. Only
  ordinary `--qirf-native+R_infty` caller requests without a separate QLV1
  contract request qualify.
- Functions and public dependency targets reached by imports use the
  existing generic type checker. Ports retain symbolic owner, ordinary
  value, tuple and basis trees. Nonrecursive bodies admit literals, moves,
  grouping, calls, bindings, sequencing, basis preparation and ordinary
  and static conditionals under the existing rules. Both arms are visited.
  The structural extension retains static fold bounds, index,
  carry pattern, initializer and body. Source rows cover record construction,
  projection, enum variants, matches and workspace and access binders.
  Coherent selections retain the
  original selector, target, arm tokens and control duties.
  Whole-catalogue inference checks effect bounds, references and visibility.
- Static headers admit Nat and `Op<Bit>` with independent `Applicable`,
  `Adjointable` and `Controllable` premises. The existing
  symbolic call checker transfers the original natural premises in caller
  scope. This fragment requires nonnegative constant normalized Nat
  actuals and direct named, nongeneric unitary bit providers. Calls retain
  their original token slices, scope, resolved target and mixed formal
  ordinals. Application requirements retain their origins. The comparison
  retains direct `Op<Bit, Turn>` reference obligations for stage 6.
  The executable subset is described below.
- At most eight modules, 64 functions, 64 auxiliary declarations and 65 expression levels.
  The sum of UTF-8 path and content sizes plus one per module and one for
  the project is at most 16,384. Reserve 128 work units per such unit from
  the native remainder before checking the catalogue and operation duties.
  The lexical, type, arithmetic and native limits apply independently.

Two additional profiles bind typed execution requests for projects with
the same entry and source limits. `finite-ordinary-project-judgments-v1`
uses `--ordinary-root-check+R_infty` for nominal intermediates.
`finite-workspace-project-judgments-v1` uses
`--qmatch-source-v5-check+R_infty` for workspace scopes. Each checks
the project selection and exact original module and entry against the
typed request. A failed typed request cannot fall back to caller scope.

The comparison regenerates the import rows, every declaration signature,
preorder child paths and byte spans, resolved applications and operation
premises. A strict ordered omission yields `missing`. Reordering, duplication,
substitution and an altered port tree yield `invalid`. A stale subject fails
identity checking. Unsupported profiles cannot issue a judgment.

The complete example lists 31 rows by hand. Omitting its unused declaration
or its unselected static arm leaves every envelope byte and surviving row
unchanged. Lean proves that such an omission fails. Tests also change the
original source to violate a natural premise, scope, visibility or effect.
The internal result carries the actual parsing and inference evidence.
It does not issue an execution handle. The judgment excludes the mapping
from occurrences to emitted intervals, ownership and access evidence,
mandatory admission and general source preservation.

## Stage 4 structural lowering

The internal `Protocol.StructuralLowering.check` comparison for
`finite-structural-lowering-v1` consumes a stage 3 subject, its complete
source evidence and a proposed ordered event list. It repeats the actual
native caller and source checks. It then walks the parsed bodies against
the checked graph. Each operation must match the next instruction in the
current program and branch. A successful root consumes every instruction
and covers every program and evidence entry.

An event identifies a declaration, its original byte span and child path,
its closed Nat and named operation arguments, loop coordinates and its
immediate caller event when present. A program index and a path of branch
offsets and choices identify a block. Intervals count instructions from
zero and exclude the end. Input and output positions distinguish quantum
tokens from classical identifiers. An inline call contains its body
interval. A shared provider has a distinct occurrence for every application.

| Constructor | Required correspondence |
| --- | --- |
| Moves, bindings and tuples | Resolve original names and visit operands left to right. Split parameter, let and fold patterns by the checked component types. An ordinary Unit takes no port, a quantum Unit takes one and a nested tuple retains all its leaves in order. |
| Named calls | Check the original resolved target, token slice and mixed static ordinals. Bind each argument to the corresponding original parameter. Visit the body even for an empty interval. |
| Operation formals | Match the exact one-bit contract step, evidence index, provider name, source rows and ports. Include the original dependency modules and consulted reexports, even for an imported identity with no emitted instruction. Order each provider's source indices by module name, independently of the artifact's first-use order. Traverse the implementation and circuit specification separately at each use. |
| Static selection and fold | Evaluate the written predicate or bounds with the closed natural bindings. Keep both arms in the source judgment. Check just the selected interval and every half-open iteration, including an unchanged carry for an empty range. |
| Coherent selection | For a Bit selector, check the join, controlled actions and split. The supported labels are zero then one, with an identity provider or the primitive H in each arm. Check control polarity, target basis and step ranges even for an empty arm. Identity arms can preserve a zero-width target. |
| Ordinary conditional | Match the condition, both blocks and the exact ordered merge of a single quantum or classical result. |
| Primitive operations | Match unit packing and finishing, one-bit literal basis preparation, H, CNOT, join, discard, bit constants, scalar eighth phases and Z measurement on the supported direct forms. |
| Transforms | Check control polarity, target axes, contract index, reverse flag and both provider program bodies. A directly inlined scalar adjoint requires the exact inverse phase and the original named phase body. |
| Temporary access | Replace the suspended owner's token with the returned token for a whole-owner primitive. H requires `excl`. A scalar phase also permits `ctrl`. |
| Nominal values | In the typed ordinary profile, follow the operands of the supported single-Bit record constructor and field projection through inlined helpers. Resolve a field against its actual receiver, including a returned record. |
| Workspace | In the typed workspace profile, check the one-Bit data and scratch binders, H use and logical operation. Clean uses the actual certified-compute operation. Dirty uses the actual join, unitary application and split. |

The comparison admits up to 64 programs, 64 evidence entries, 96 nested
expression and call levels and 64 iterations per fold. It allows at most
512 visits, events and instructions combined. Each consumes 4,096 units
from the work left after stage 3. Each provider's original dependency
traversal has a 512-step cap and draws on the same allowance,
rounded up to a multiple of 4,096. The original native and catalogue
limits also apply. Unsupported forms and exhausted budgets refuse.

The [two caller examples](https://github.com/MGYamada/Qleisli/tree/main/tests/fixtures/authoring_sessions/structural-lowering-v034)
exercise 29 and 21 hand-listed events. Substituting the loop bound, static
argument or arm assignments in every copy of the source can preserve a
valid native program and valid source judgments. It fails the structural
check. Dropping a genuine event yields missing evidence. Duplicating,
reordering or changing one yields invalid evidence.

On a mismatch, the diagnostic context contains only the initial events
that agree with the independently checked intervals. Earlier failures
supply no links. The comparison issues no execution handle and enables
no public stack trace. Stage 5 separately checks ownership and capability.
Exact Meaning, observation and full preservation require separate proofs.

## Stage 5 usage and executable access

`Protocol.SourceUsage.check` takes the original subject and proposed
`finite-source-usage-v1` evidence. It repeats the native, source and
structural checks, then compares four ordered groups of rows.

1. Each original declaration has its identity, optional written effect
   and principal effect. Inference closes over dependencies of the
   original bodies, including helpers with no separate emitted program.
   `check_effects` proves that every declaration's row occurs, the principal
   effect is within its written bound, and it is no greater than any lawful
   assignment to the same original effect equations. A private `observe`
   helper implementing H can have principal effect `unitary`.
   `check_unitary_sources` proves that a unitary annotation requires
   unitary direct effects throughout its reachable source dependencies.
   Public calls across module boundaries respect the visible declared bound.
2. Every original body has ordered bindings, copies, moves, suspensions
   and returns. The key includes the declaration, name and binding location.
   Built-in classical scalars and recursively copyable tuples copy. Nominal
   records and enums move even at width zero. A copyable field read preserves
   a live record. Moving a noncopyable field consumes its whole root.
   Both arms start with the same bindings. A move on either arm makes
   the binding unavailable after the join. Quantum owners must agree and
   cannot be dropped. Static folds use an explicit carry. A captured affine
   move requires a closed range of at most one iteration in this profile.
3. Every operation demand keeps its original tokens, mixed formal identity,
   actual suppliers and required paths. Applying an inverse requires the
   adjoint path. Applying a controlled value requires the control path.
   A closed provider must have a checked unary source implementation,
   limited here to identity, H, scalar eighth phase and direct chains to
   those leaves. Unselected code also needs evidence. Neither a unitary
   effect nor a mathematical Meaning supplies executable access.
   A call in a fold retains the invoking specialization's static arguments.
   Each local index must match its separate iteration coordinate.
4. Each active occurrence refers to one structural event. Input paths
   start with the argument ordinal and output paths start at the
   result root. Descending a tuple adds a component ordinal. Each quantum
   leaf carries the original basis and the actual token. In particular,
   `Q<Unit>` contributes one leaf and zero axes. A controlled scalar has
   a control and a target owner, and retains its exact phase.

   The checker reads the instructions in the actual branch interval and
   checks their effects against the original caller and callee. Active
   providers bind the formal demand and the original supplier to the
   corresponding evidence index and implementation and specification
   programs. Clean and dirty events additionally carry **pending**
   restoration premises. Typing alone cannot establish clean release on
   every input or restoration of a dirty owner correlated with a reference.

The profile caps source rows at 1,024, operation demands at 256, and
original expression visits and ownership actions together at 2,048.
Given `S` source rows and `E` structural events, it reserves
`512 * 4096 + 1024 * (S + 1) + 4096 * (E + 1)` work units from the
stage 3 remainder, including the full stage 4 allowance. Each original
visit or action consumes 4,096 units from that budget. Invalid, duplicated or
reordered rows fail. A strict ordered omission reports missing evidence.

The [source sessions](https://github.com/MGYamada/Qleisli/tree/main/tests/fixtures/authoring_sessions/source-usage-v035)
exercise the original native requests. Changing `observe fn drop1` to
`unitary fn drop1` in every source copy leaves the emitted Observe program
unchanged. Independent source inference rejects its explicit discard.
The [affine helper](https://github.com/MGYamada/Qleisli/tree/main/tests/fixtures/authoring_sessions/affine-ownership-v035)
has a pre-fix negative caller whose native and structural checks succeed.
Stage 5 rejects the field read through the moved binding.

This internal comparison issues no execution handle and adds no operation,
register-view syntax or automatic cleanup rule. Its scope excludes mandatory
source admission and the source-preservation theorem.

## Exact Meaning and operation contracts

The internal [stage 6 comparison](https://github.com/MGYamada/Qleisli/blob/main/lean-kernel/Protocol/SourceContracts.lean)
uses `Protocol.SourceContracts.check` with `finite-source-contracts-v1`.
It takes an original subject and a coefficient domain selected by the caller.
It reruns stage 5, including native acceptance of the exact request, before
constructing its own ordered list of obligations.

The [example](https://github.com/MGYamada/Qleisli/tree/main/tests/fixtures/authoring_sessions/source-meaning-v036)
declares a reference separately from the implementation.

```qli
unitary fn expected(q: Q<Bit>) -> Q<Bit> { global_phase_eighth(q) }
meaning Turn: Bit = reference(expected);
unitary fn actual(q: Q<Bit>) -> Q<Bit> { global_phase_eighth(q) }

unitary fn guarded[const U: Op<Bit, Turn>](c: Q<Bit>, q: Q<Bit>) -> (Q<Bit>, Q<Bit>)
requires Controllable(U) {
    controlled(U)(c, q)
}
```

- **Source.** Keep the open formal premise, then check every named
  substitution, including inactive ones. Match the original formal ordinal,
  declaration, reference provider, supplier and binding path at each use.
  Compare both bodies through their source equations, including unary
  forwarding chains. Calling `guarded[actual]` requires control access.
- **Contract.** Form the exact identity-encoded interface from ordered
  input and output spaces. The supported source recipes are identity, H
  and the positive eighth turn. The comparison also handles the supplied
  adjoint, controlled selection, coherent selection between a checked
  identity and H, and CNOT. Check the actual dependency, implementation,
  specification and the selected original steps with their live owner
  tokens. Reconstruct the full operator independently for each selected
  program, then require equality of every entry. A reference system of
  any finite dimension can be adjoined by tensoring both sides with its
  identity. The equality includes global phase.
- **Order.** Axis zero is the selector. A unit target contributes a
  separate zero-width port with axes `[]`. Its phase is a one-by-one
  matrix. Under control this gives the diagonal `(1, exp(iπ/4))`, so
  dropping that phase changes the operation even though the target
  has no axes.
- **Coefficients.** The original request keeps its `R_infty` selector.
  The evidence independently uses `R_infty` or its narrower `R_3`
  check. Every row supplies canonical `rinfty-sparse-v1` coefficients
  in row-major order. A sixteenth root fails the narrower check.
  Both modes compare with the same exact source equations. Floating
  estimates and agreement up to phase have no acceptance role.

The profile reserves the whole stage 5 allowance plus 32,768 work units
per Meaning premise and per selected program. It caps these counts at
64 and 128 respectively and checks at most 16 coefficients of up to 256
bytes per row. It declines unsupported targets, workspace operations and
general Meaning compositions. Missing premises, omitted programs, stale
providers, swapped axes and failed equations reject. This comparison
returns internal evidence only. It leaves observation, general source
preservation and mandatory admission to their separate stages.

## History

The [Stage 3 comparison](https://github.com/MGYamada/Qleisli/issues/630)
feeds the occurrence mapping (#631) and the
[usage and access comparison](https://github.com/MGYamada/Qleisli/issues/632).
The [stage 6 comparison](https://github.com/MGYamada/Qleisli/issues/633)
builds on stage 5 to check Meaning and operation contracts.
Separate follow-ups cover mandatory admission (#636) and source preservation (#356).

[Stage 1](https://github.com/MGYamada/Qleisli/issues/628) and the
[nine-stage decision](https://github.com/MGYamada/Qleisli/issues/627) define
this contract. The logical-width work is tracked in
[#619](https://github.com/MGYamada/Qleisli/issues/619) and the dense profile
in [#620](https://github.com/MGYamada/Qleisli/issues/620). Classification
convergence is tracked in [#275](https://github.com/MGYamada/Qleisli/issues/275),
[#304](https://github.com/MGYamada/Qleisli/issues/304), and
[#625](https://github.com/MGYamada/Qleisli/issues/625).

Immutable binding begins in [stage 2](https://github.com/MGYamada/Qleisli/issues/629).
[Stage 4](https://github.com/MGYamada/Qleisli/issues/631) supplies the
occurrence-specific lowering provenance. [Stage 8](https://github.com/MGYamada/Qleisli/issues/635)
proves the checked correspondence on its stated fragment. The mandatory
source-evidence gate is [stage 9](https://github.com/MGYamada/Qleisli/issues/636).
Public rendering is scheduled in [#702](https://github.com/MGYamada/Qleisli/issues/702).
The artifact architecture retains v0.3.x `Op` and `Observe`. Canonical Core,
symbolic family verification, Core Soundness and source-preservation ownership
are tracked in [#382](https://github.com/MGYamada/Qleisli/issues/382),
[#624](https://github.com/MGYamada/Qleisli/issues/624),
[#202](https://github.com/MGYamada/Qleisli/issues/202) and
[#356](https://github.com/MGYamada/Qleisli/issues/356).
