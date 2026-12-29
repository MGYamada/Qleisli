# Lean source policy and review

The [source auditor](SourceAudit.lean) is a build tool outside the
[executable package](../lean-kernel/README.md). It uses the parser, trusted
extensions and command elaborator of Lean 4.35.0 at
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The Python
[driver](check_lean_kernel.py) checks the package layout, exact Lake
configuration, lockfile and toolchain, builds the auditor and schedules a
fresh private module tree. Lean makes every syntax and import decision.
The [coverage helper](lean_coverage.py) only supports textual engineering
inventories. It has no authority to allow a Lean command or dependency.

From the repository root with Python 3.11+ and the pinned toolchain installed,
run the regressions, source review and independent compiled checks on the
same checkout.

```sh
out=$(mktemp -d)
python3 scripts/test_lean_source_audit.py
python3 scripts/test_ci_lean_build.py
python3 scripts/check_lean_kernel.py --report "$out/lean.json"
cd lean-kernel
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh QleisliKernel
lake env leanchecker --fresh Main
```

The read-only `check-source-audit` job independently runs the parser
regressions, small real Lake builds and complete private source audit.
It retains `parser.log`, `lake.log` and `lean.json` in `lean-source-audit`.
A failing check fails the job. The full report records
the exact source and policy hashes, explicit imports, toolchain revision and
command count for each checked module, or the first error. Reports and build
outputs never authorize a later run.

## Initial inventory

The review baseline is `d352d28d9b1318d1f4f6d08675af522bdf2f8fe4`.
It contains 472 pure kernel modules, 80 transport modules and 186 test
modules including `Tests.lean`. These contain 19,016 commands. The auditor
also reads the header of the separate [compiled audit](../lean-kernel/Audit.lean)
and 32 Mathlib reference headers. The counts describe this baseline only.

The [inventory](lean-syntax.txt) lists the 340 full parser node kinds
encountered, one per line in sorted order. Each remaining word on a line is
an allowed immediate atom of that kind. The list includes 44 command nodes,
92 term nodes, 100 tactic nodes and 104 other nodes including notation,
binders, literals, attributes, termination and parser grouping. There is
no prefix permission for a command, tactic or namespace. The parser supplies
the grammar. The tree walk checks every child, including every choice,
interpolated expression, nested command, local declaration and tactic.
Only literal and documentation payloads carry arbitrary text. Names are
Lean identifiers, with an additional restriction on references to primitive
proof escapes and parser descriptors.

Every identifier component reserves `_unsafe_rec`, `_redArg` and `_boxed`
for the compiler. The compiled audit also rejects a project declaration
recognized by Lean's `Compiler.isUnsafeRecName?`. A compiler `PANIC` on
either output stream fails the checked Lake build or package validation,
even when Lake exits successfully.

Before elaboration the auditor resolves global references using the
current command context. It rejects `autoParam`, `Lean.Syntax`, `Lean.TSyntax`,
their constructors and Lean builders whose signatures use these types.
Declaration names and leading-dot constructors have a different resolution
context. The source and compiled audits also inspect declaration types and
values for automatic parameters with a project-defined tactic. This check
does not authorize arbitrary tactic execution.

| Surface | Scope of review |
| --- | --- |
| Modules | Parse ordinary headers first, including escaped components. Check every edge and require every kernel file to be reachable. A test import cannot rescue a disconnected production module. Both harnesses import the same test roots. No executable import may reach either harness or a test. |
| Dependencies | Exact Init and Std modules in `libraryImports`, plus two Lean JSON modules for transport. The six Lean imports in `auditImports` are reserved for the compiled audit. The external complex reference headers have a separate direction check and are never loaded. |
| Commands | Definitions, abbreviations, instances, structures, inductives, theorems, examples, private and mutual declarations, scope, name management and the listed diagnostics. No project syntax, parser registration, macros, elaborators, initializers, arbitrary evaluation or simplification hooks. |
| Terms and proofs | Listed core and Std notation and tactics. Only `decide +kernel` and `simp_all (config := { failIfUnchanged := true })` may supply nonempty tactic configuration. Native proof shortcuts and unreviewed nested syntax fail. |
| Attributes and deriving | Argument-free `simp` and `match_pattern`. Deriving is limited to `BEq`, `DecidableEq`, `Repr`, `ReflBEq` and `LawfulBEq`. |
| Options | `maxRecDepth` of 2048, 10000 or 100000, `maxHeartbeats` of 800000 or 2000000, `cbv.maxSteps` of 2000000, `genSizeOf false` and `Elab.async false`. Package defaults disable automatic implicit variables and make warnings fatal. Documentation stays in the default mode. |
| Tests | `#guard` evaluates a checked Boolean in the build. Only `Tests.lean` may wrap `#print axioms` in `#guard_msgs`. File inclusion is restricted to named fixtures at the reviewed test-module depth. |

## Order and trust

`Parser.parseHeader` supplies the graph before any candidate module is
loaded. Each module runs in a new process with a private import directory,
the pinned sysroot and no candidate plugins. Its header must still agree
with the graph. `Parser.parseCommand` uses the preceding checked command's
environment, namespace, open declarations and options. A rejected tree
never reaches `elabCommandTopLevel`. The driver rejects errors, warnings,
recovery, missing syntax, stalled parses, early termination, unread input,
failed asynchronous elaboration and input changes during the run.

The toolchain, source auditor, policy and build scripts require independent
review. Keep untrusted builds isolated. A syntax policy cannot sandbox
arbitrary metaprograms or establish
native compiler correctness. Preserve the compiled audit of imports, private
and generated declarations, axioms and runtime replacements. Independently
replay `leanchecker --fresh QleisliKernel` and `leanchecker --fresh Main`.
These engineering checks leave the two admitted QLV1 claims, their premises
and the outstanding QS, PR, RS and exactness obligations unchanged.

## Checked builds

Local builds, the schema registry, staged native bundles and paired builds
run a fresh source review before the stock Lake build. Staged builds compare
the exact source and policy bytes with their original checkout. They check
the reference headers there and require the same project graph in the
staging directory. The paired build selects the reviewed copy of the Lean
toolchain for both the source review and the native build. Every declared
test fixture must appear in the checked `include_str` syntax. A changed
source, policy, fixture or manifest fails the check. Native bundles and
paired builds retain the compiled audit and both fresh replays.

Every live schema registry operation includes the auditor, syntax inventory,
both Python drivers and all declared test fixtures in its source identity.
The historical guarantee checker separately verifies a materialized Lean
4.30 identity against the authenticated archive and reviewed registry.
It requires their complete original source closure and rejects added policy
files or fixtures. The live registry cannot use that historical inventory.

The hosted library and ordinary CLI jobs each start from a cold checkout.
The [CI driver](ci_lean_build.py) calls the pinned
[Lake workspace builder](SourceBuild.lean) with the audited frontend for
that invocation. Lake discovers and schedules the modules, runs the C
compiler, links the native checker and records the commands. The frontend
accepts only the pinned ordinary module invocation, validates its paths,
options and package, rejects plugins and checks every source command before
elaboration. The transitive import artifacts must be the exact private
module paths from the checked graph. Each imported module must already
have a completed audit receipt. The frontend forwards Lean's ordinary
informational messages to Lake, including `#check` and `#print axioms`.
It writes the module, reference data and C using Lean's serializers and
code generator.
No auditor module, fixture, test harness or build helper enters the native
link. The toolchain installation and the package's Lake configuration stay
unchanged.

Each frontend call creates a unique attempt record before elaboration and
records its count and fixture paths only on success. Both phases of the
library job require complete, distinct coverage. The first checks the
closures of `QleisliKernel.Interference` and `Protocol.Qirf`. The family proof
replay uses a private copy of those checked imports while Lake finishes the
remaining modules. The job joins both results and requires the compiled
audit. The native job requires the exact object closure of `Main`, preserves
the actual compile and link commands and checks the selected binary again
after the stock Lake and compiled audit commands.

Every phase requires stock `lake --no-build build` to recognize its targets.
The native job also checks `Tests.lean` against its freshly produced modules,
and the independent source audit checks it in its own build. The library job
checks its header only.
A warm build directory, missing or repeated invocation, changed bootstrap
output, unexpected target, failed command or failed replay stops the job.
The reports distinguish completed, failed and unstarted calls. They are
diagnostic records only. No job authorizes compilation with a report or
binary from another job. For an unqualified toolchain change, keep the
independent source audit followed by a stock Lake build until the small
comparison and full cold review both pass.

## Reviewing differences and changes

The [regressions](test_lean_source_audit.py) retain the reviewed migration
decisions. The initial comparison covered twelve cases. Both policies agreed
on ordinary declarations, nested interpolation, evaluation and unsafe
declarations. The eight differences concerned one inert string and seven
previously unreviewed constructs.
Literal text inside an interpolated string can contain an inert forbidden
word. The structural policy checks its expressions separately. The structural
policy also rejects previously unlisted attributes, options, deriving
handlers, declarations, mixed tactic configurations and file access.
Inspect new differences and the complete module report before approving a change.
Keep a failing source under an isolated test alongside a valid counterpart.

For each new spelling or Lean upgrade, inspect the real parser output at the
reported file and span. Check the parser, macro expansion, elaborator and any
handler in the pinned dependency sources, including their nested syntax,
options, side effects and generated declarations. Revisit header forms,
implicit imports, option defaults, grammar and atoms even for unchanged kind
names. Review a minimal explicit diff to the inventory and the extra checks
in `SourceAudit.lean`. Never regenerate policy as part of a build. Update the
pin and revision together when applicable. Require a reviewed positive case,
a rejection before elaboration, the complete module run, compiled audit and
both fresh replays.
