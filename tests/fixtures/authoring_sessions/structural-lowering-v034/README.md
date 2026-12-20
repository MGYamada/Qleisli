# Structural lowering and shared calls

This [informed study](session.json) for [#631](https://github.com/MGYamada/Qleisli/issues/631)
uses the stage 3 provider and a new two-qubit entry. Both original requests
were captured from the finite caller stream by forwarding each frame to
the selected native checker unchanged. The initial recording helper failed
its [empty stream probe](capture-01.json). The ordinary run and the corrected
recording run returned identical results. The records describe a checking
experiment with known syntax and a preselected profile.

- [Attempt 1](attempt-01/main.qli) calls the same operation provider twice,
  then executes two loop iterations and both kinds of coherent selection.
  The [run](run-01.json) observed equal probabilities. Its [QIRF](project.qirf)
  and [QLV3 caller](caller.qlv3.hex) have one evidence entry with separate
  implementation and specification programs. The 29 structural events include
  two calls at bytes 495 and 533. Both visits of the provider lead back to
  those original positions through different parent indices.
- [Attempt 2](attempt-02/main.qli) called an unavailable prelude function.
  The [diagnostic](run-02.json) identifies the unresolved name at byte 639.
- [Attempt 3](attempt-03/main.qli) uses a pair of independent gates,
  the inactive arm of the previous specialization, a zero-iteration fold
  and an ordinary conditional. Its [run](run-03.json) observed a probability
  of about 0.25 for one. The [QIRF](branches.qirf) and [caller](branches.qlv3.hex)
  exercise 21 events. The two branches have separate local offsets.

The [leaf](attempt-01/leaf.qli) and [manifest](attempt-01/Qlirgo.toml) are
identical across the three snapshots. The examples retain all original
bytes. The outer QLR1 product field is constructed for the local checker.
The Lean regressions change all copies of the source text in a packet,
including the separate checked view, while leaving its operations untouched.
The original native and source checks succeed for those substitutions.
The structural comparison rejects the altered loop count, static argument
and coherent assignments. The tests also supply incorrect event records
against the unmodified bytes.

With the selected native checker, run `cargo test --locked --test source_snapshots`
from the repository root. In `lean-kernel`, run `lake build`,
`lake env lean -DwarningAsError=true Tests.lean` and
`lake env lean -DwarningAsError=true Audit.lean`. The simulation is
an observation. It carries no structural or source-preservation authority.
