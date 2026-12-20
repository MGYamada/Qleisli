# Captured local qrate graph

This [informed study](session.json) replays the original public
[qlirgo graph corpus](https://github.com/MGYamada/qlirgo/blob/2c82b53cdeecb3a2580db54bfa06acf06ff17bca/tests/fixtures/qrate-graph.json)
for [qlirgo #178](https://github.com/MGYamada/qlirgo/issues/178).
The source texts are the first positive fixture.
The [app manifest](attempt-01/app/Qlirgo.toml) selects the gates library.
The [gates manifest](attempt-01/gates/Qlirgo.toml) selects the
[algebra qrate](attempt-01/algebra/Qlirgo.toml). Empty tests and docs roots have no
entries in the in-memory input table.

The baseline single-project checks use the retained source roots with
the ordinary development checker. The [algebra check](check-algebra.json)
succeeds. Its machine-specific checker path is represented by
`<QLEISLI_KERNEL>`. The [gates check](check-gates.json) refuses the
external marker at byte 8 and the [app check](check-app.json) refuses
it at byte 4. This is the unmodified single-project grammar.

The [graph tests](../../../local_qrates.rs) take the same original bytes.
The graph API checks the full collection with both aliases and reports the
two paths to the same nominal declaration. A local module called
`gates` remains separate. Negative controls change the declared path,
remove an alias, substitute the linked std, inject an internal module key,
and make an unreachable member. A documentation edit changes only the
request identity. A module edit also changes the semantic ID of every
ancestor. Run `cargo test --locked --test local_qrates` with the matching
`QLEISLI_KERNEL` to include the ordinary native check.
