# Qleisli #1085–#1088

These snapshots reproduce the source and edition manifests submitted in
[#1085](https://github.com/MGYamada/Qleisli/issues/1085),
[#1086](https://github.com/MGYamada/Qleisli/issues/1086),
[#1087](https://github.com/MGYamada/Qleisli/issues/1087) and
[#1088](https://github.com/MGYamada/Qleisli/issues/1088).
The captured JSON comes from the pre-fix v0.3.2 candidate on macOS arm64,
using its paired native verifier at the recorded baseline commit.

Attempts 1–3 cover unrelated recursion, project-mode fine phases and the
native readout refusal. Attempts 4–6 cover applied-operation access,
an unmarked quantum argument and a static loop without a carry.
`tests/cli_json.rs` replays the sources with the current CLI and verifier.
