# Source usage, access and effects

This [informed study](session.json) for [#632](https://github.com/MGYamada/Qleisli/issues/632)
used the stage 4 example, existing access and workspace tests and the
[shared Ticket project](../affine-ownership-v035/attempt-01/main.qli).
It records the first sources and actual results of the development CLI at
the recorded baseline. The author knew the syntax and the proposed cases.

## Original attempts

1. [Direct scalar](attempt-01/main.qli) encountered a
   [provider diagnostic](run-01.json) on `global_phase_eighth` at bytes
   596–615 of the source. The span excludes the final byte position.
2. [Named scalar](attempt-02/main.qli) introduced a unitary wrapper and
   a controlled call through an operation parameter. The combined program
   with both workspace forms received a [native contract refusal](run-02.json).
3. [Isolated operations](attempt-03/main.qli) retained the wrappers and
   access calls and removed the two workspace scopes. The
   [run](run-03.json) returned one with probability about 0.146447.
4. [Ticket with a provider](attempt-04/main.qli) applied a named Hadamard
   operation before measuring. The [run](run-04.json) returned both bits
   with equal probability. The entry still used a typed ordinary request.
5. [Isolated workspace](attempt-05/main.qli) applied H to the data under
   each of the two scopes. The [run](run-05.json) returned zero.

## Native inputs

For each positive case a second `qleisli run` used a local recorder that
forwarded every request and reply unchanged to and from the same native
checker. The exit status and output matched the original run. The recorded
QLV3 envelopes contain the original QLV1 artifact and any typed request,
including the final newlines. The session records SHA-256 for the complete
outer QLR1 requests with their historical product, mode and 20,000,000 work
budget. The checker tests construct the outer request for the current product.

| Project | Native subject | What to check |
| --- | --- | --- |
| Attempt 3 | [Caller](caller.qlv3.hex) and [QIRF](project.qirf) | Two evidence entries identify `scalar` on Unit and `turn` on Bit. The direct, inverse and controlled uses of `turn` share the same provider. |
| [Ticket](../affine-ownership-v035/attempt-01/main.qli) | [Ordinary execution](affine.qlv3.hex) and [QIRF](affine.qirf) | The [run](run-affine.json) returns zero. The [counterexample](../affine-ownership-v035/counterexample/main.qli) reads `t.valid` after moving `t` in the inlined helper. Both fields contain the same measured bit. |
| Attempt 5 | [Basis execution](workspace.qlv3.hex) and [QIRF](workspace.qirf) | The v5 request locates the clean computation and the dirty join, action and split. Their separate restoration obligations remain explicit. |

The same recorder captured the [moved-from input](affine-moved.qlv3.hex)
from the baseline CLI before the v0.3.5 ownership change. The baseline
checker accepted both Ticket requests. Only two source copies and the
corresponding artifact digest differ between the frames. The instructions
and typed request agree byte for byte. The new source check must detect
the invalid move even in the presence of this valid lowered computation.

In attempt 3, `wider` has a unitary body under an `observe` bound.
The separate `drop1` helper explicitly discards its input. Changing its
bound to `unitary` would conflict with its body even though the root
would still have the correct `observe` effect. The scalar on `Q<Unit>`
contributes a relative phase of π/4 between two Hadamards on the control.
The later controlled operation preserves its measurement probabilities.
The expected probability of one is (2 − √2)/4.

Run `python3 scripts/test_check_authoring_sessions.py` for record integrity
and `cargo test --locked --test source_snapshots` with the selected checker
for freshly compiled subjects and numerical observations. The saved bytes
grant no execution authority. Agreement on these inputs establishes no
general source preservation, workspace restoration or soundness theorem.
