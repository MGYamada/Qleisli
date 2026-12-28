# Bell-pair callers for experimental qRAII

This informed study used the qRAII source, examples and tests at
`3885fa067` on 2026-12-28. The author had read the two supported profiles
before constructing the cases. This is a curated repair history. Source
hashes and the manifest were assembled after the trials. The timestamps
are the write times of the original per-attempt logs. Observation paths
omit the checkout prefix.

Each named input is a separate `main.qli` with the same
[edition manifest](../../../../experimental/raii/phase/Qlirgo.toml).
The [session](session.json) retains the twelve inputs at each attempt,
plus representative early `clean` controls for the unary and nested cases.
The first diagnostic rejected a reserved name. The second attempt exposed
the unary alias restriction and separate failures with explicit workspace
scopes. The final inputs preserve all open local owners.

[Offline replay](../../../../experimental/raii/generalization/README.md)
checks the third attempt. Its comparison programs expose the scratch as
an explicit input and output. No stored command is executed.
