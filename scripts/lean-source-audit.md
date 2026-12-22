# Lean source policy and review

The [source auditor](SourceAudit.lean) is a build tool outside the
[executable package](../lean-kernel/README.md). It uses the parser, trusted
extensions and command elaborator of Lean 4.35.0 at
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The Python
[driver](lean_source_audit.py) checks package layout and Lake metadata, builds
the tool and schedules a fresh private module tree. No audit code, metadata
or generated object is linked into the checker.

From the repository root with Python 3.11+ and the pinned toolchain installed,
run the comparison and both audits on the same checkout.

```sh
out=$(mktemp -d)
python3 scripts/check_lean_kernel.py
python3 scripts/test_lean_source_audit.py --comparison "$out/comparison.json"
python3 scripts/lean_source_audit.py --report "$out/lean.json"
```

The read-only `check-source-audit` job runs independently of the existing
build and preserves `python.log`, `comparison.json` and `lean.json` together in
`lean-source-audit`. A failing check fails the job. The full report records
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
review. Keep untrusted builds isolated, including the legacy build during
comparison. A syntax policy cannot sandbox arbitrary metaprograms or establish
native compiler correctness. Preserve the compiled audit of imports, private
and generated declarations, axioms and runtime replacements. Independently
replay `leanchecker --fresh QleisliKernel` and `leanchecker --fresh Main`.
These engineering checks leave the two admitted QLV1 claims, their premises
and the outstanding QS, PR, RS and exactness obligations unchanged.

## Reviewing differences and changes

The [comparison cases](test_lean_source_audit.py) pin both decisions.
Literal text inside an interpolated string can contain an inert forbidden
word. The structural policy checks its expressions separately. The structural
policy also rejects previously unlisted attributes, options, deriving
handlers, declarations, mixed tactic configurations and file access.
Inspect new differences and the full module report before switching gates.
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
