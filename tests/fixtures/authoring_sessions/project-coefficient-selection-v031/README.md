# Project coefficient selection

The same edition-2026 project is checked before and after exposing the exact
coefficient selector. The first invocation succeeded with the flag omitted.
Both explicit choices returned a usage diagnostic. The candidate returns the
same distribution for all three invocations and reports the domain confirmed
by Lean. The omitted flag and explicit `R_infty` report `R_infty`. The
explicit `R_3` invocation reports `R_3`.

The interoperability probe reuses the original Bell OpenQASM artifact.
`interop check` reports the domain selected by Lean under both the default
and an explicit `R_3` setting. Their traces record fresh native decisions
for the selected domains.
