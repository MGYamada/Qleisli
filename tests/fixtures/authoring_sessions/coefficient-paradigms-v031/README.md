# Exact phase coefficient baseline

The [original authoring context](context.md) records the initial expectations.

The first three [sources](attempt-01/) reached the retired `std::observe`
import diagnostic in all nine checks. The [second attempt](attempt-02/)
removes both retired import declarations and calls the same primitives
directly. [The session manifest](session.json) binds the two snapshots and
all 18 observations.

| Exact phase | Project check | Selected Raw | Selected hierarchy |
| --- | --- | --- | --- |
| `phase[1,3]` | Accept | Accept | Accept |
| `phase[2,4]` | Accept | Accept | Accept |
| `phase[1,4]` | Refuse | Refuse | Accept |

The first two phases denote the same eighth root. For the primitive
sixteenth root, the project refuses a phase outside the exact eighth-turn
grid, and selected Raw reports a need for explicit target support. The
hierarchy accepts the one-qubit unitary using the existing composition
contract with producer consistency. The two selected entry points exercise
different profile contracts. Explicit selection and acceptance of an R₃ or
R∞ coefficient domain remain [Issue #309](https://github.com/MGYamada/Qleisli/issues/309)
work.

The Rust CLI was built with `cargo build --offline --locked --bin qleisli`
from `c10ae87119f5d7ce3ad5bd9b594d7a50f9b801ad`. Its SHA-256 was
`8f2d83eea45f15de0b388aaf6ed34c7737c049e2da013cdc53dad893620f3e48`.
The explicit native checker came from the
[#830 CI artifact](https://github.com/MGYamada/Qleisli/actions/runs/47081782571/artifacts/15712907070).
Its CI merge commit `9010daf97da589a56a19ecc6ddcd48106c71c147` and the
final main commit have tree `f13d889950317ea6f570eaf02cb587818c7cc590`.
The archive, its audited native manifest, and the manifest's source and
payload hashes were verified before extraction. The checker SHA-256 was
`23e80515335af2d08ce3df8b06e46a2075960ce5437bcc39df7ebdd2b59e2e42`.
Recorded commands and temporary paths are inert history.

## Project manifests

| Source | First attempt | Import repair |
| --- | --- | --- |
| Eighth root | [Manifest](attempt-01/eighth/Qlirgo.toml) | [Manifest](attempt-02/eighth/Qlirgo.toml) |
| Reduced eighth root | [Manifest](attempt-01/reduced-eighth/Qlirgo.toml) | [Manifest](attempt-02/reduced-eighth/Qlirgo.toml) |
| Sixteenth root | [Manifest](attempt-01/sixteenth/Qlirgo.toml) | [Manifest](attempt-02/sixteenth/Qlirgo.toml) |
