# Finite source judgments

This informed study for [#630](https://github.com/MGYamada/Qleisli/issues/630)
started from the source judgment contract, the existing static-parameter
examples and the limits of the finite verifier. It is a one-qubit checking
experiment. The active tests separately supply a complete derivation and
compare checked bytes. These observations measure neither unaided model
performance nor general source preservation.

The [record](session.json) preserves the five projects in order. The first
worked with the implicit prelude, but its emitted source table omitted the
entry module. The second removed the prelude and tried an open quantum
entry. The actual [diagnostic](check-02.json) requires a closed classical
result. Explicit zero preparation repaired the entry. The third program
retained just the imported module in QIRF. The fourth routed the provider
through a local declaration, retaining both original rows. The fifth added
`n <= 1` alongside `Applicable(U)`. Both final runs measured zero and one
with probability approximately one half each.

The local development CLI reported version 0.3.2. Initial attempts used
the working tree based on `aba8c3642` during the #278 repair. The timestamped
observations repeated each command on its saved project with the binaries
of `c1ffd338c` before integrating the new comparison. The initial and repeated
JSON outcomes agree after replacing the checkout prefix with `$REPO`.
Historical commands and outputs are inert.

The fifth [QIRF](project.qirf) and [QLV3 packet](caller.qlv3.hex) retain
the complete original carrier, compared view, caller and alias indices from
the CLI's finite check. Only the outer product field is regenerated for the
local version. The final two modules include an unused nested pair and the
unselected arm of a static conditional. Tests list these occurrences even
though neither affects the observed distribution. The Lean checker consumes
the actual bytes before comparing the source judgments.
