# Native CI timing observations for v0.3.6

[Issue #223](https://github.com/MGYamada/Qleisli/issues/223) separates
routine feedback from proof maintenance. The regular jobs and the opt-in
driver experiment measure different work. Keep the standalone default and
the existing proof, release and manual checks.

## Ordinary pull requests

The last job to finish was `check-qleisli` on all five complete first
attempts below. The median feedback time was 1,132 seconds. The longest
step in that job on every run was `native-runtime`. Within it,
`python3 scripts/ci_lean_build.py native` took 602.3 to 928.4 seconds.
That command combines the audited Lean build and compilation. Its time
cannot be attributed to driver startup, source auditing alone or any
one proof. The paired regression drivers run outside these smoke jobs.

All times are seconds. Queue is the interval from workflow creation to
the first job start. Feedback ends when the last active job finishes.
Runner time sums active job durations and includes overlapping work.
Native and support are steps inside the last job. Build is inside native.
The support interval includes packaging and the maintained-source audit.

| PR and run | Queue | Feedback | Runner | Last job | Native | Build | Support |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [#1496](https://github.com/MGYamada/Qleisli/actions/runs/52302189319/attempts/1) | 3 | 1,437 | 3,485 | 1,434 | 948 | 928.4 | 293 |
| [#1498](https://github.com/MGYamada/Qleisli/actions/runs/52499424529/attempts/1) | 3 | 1,001 | 3,416 | 998 | 628 | 613.0 | 223 |
| [#1499](https://github.com/MGYamada/Qleisli/actions/runs/52546905801/attempts/1) | 3 | 1,132 | 3,364 | 1,129 | 724 | 692.5 | 226 |
| [#1500](https://github.com/MGYamada/Qleisli/actions/runs/52649130978/attempts/1) | 4 | 1,296 | 3,637 | 1,292 | 814 | 781.7 | 284 |
| [#1501](https://github.com/MGYamada/Qleisli/actions/runs/52669092420/attempts/1) | 3 | 1,015 | 3,289 | 1,011 | 626 | 602.3 | 219 |

The [first attempt for #1497](https://github.com/MGYamada/Qleisli/actions/runs/52418851996/attempts/1)
had a cancelled `rust-msrv` job. Retain that exclusion even if another
attempt succeeds. #1498 changed only the design, roadmap and changelog.
#1499 included kernel changes. All five runs selected the normal support
profile. There was no observed cache classification. These runs establish
a baseline only. They do not compare equivalent cold and warm builds.

## Recheck the measurements

Use the [workflow measurement procedure](README.md#measuring-the-hosted-shadow-workflow)
with the indicated attempt. Check the artifact name, run, author commit,
merge commit, attempt and archive digest before reading its JSON. Use
`ci-selection.json` with `measure_ci.py --smoke`. Check the binding
of `native-runtime-check-qleisli` against the same merge commit. Compare
its `lean-source-audit.json` bytes with `results.json` and require the
same checker digest, successful phase calls and complete command plan.
The first two runs audited 19,345 commands across 743 modules. The last
three audited 19,392 commands across 743 modules. The workload for the
new source contracts is larger.

| PR | Merge commit tested | Artifact | ID | Archive SHA-256 |
| --- | --- | --- | ---: | --- |
| #1496 | `b50b541714c352961565b7a65e0faad8053373d2` | preflight | 18051988451 | `d152f97f72ab10c09d08e651e983fa542c2d34cc63ddad39cc967678459d5ca5` |
| #1496 | `b50b541714c352961565b7a65e0faad8053373d2` | native runtime | 18053432762 | `3f580ae008e8cbf329fa863351264bf2163aaeb7821410e999253b912807c088` |
| #1498 | `b472285851741b8cde1baffb15d5575e7cc6e278` | preflight | 18134668198 | `402cf1a19a24a9e9f1f9c73fae1e1c6361fa3b844f9f244cce425114ac408e1b` |
| #1498 | `b472285851741b8cde1baffb15d5575e7cc6e278` | native runtime | 18135264964 | `d15daf59f94a0c02fd92f4cbe77b13d68ef40053f2923b6a09ee9a0692bd749a` |
| #1499 | `a19ba666cf3f4758fd24b4bcdadc4a98cc4f5b7f` | preflight | 18155497864 | `1e7228058363e55e4a11e8c78173872810d06a019cb1908ad50e3490430c6b4a` |
| #1499 | `a19ba666cf3f4758fd24b4bcdadc4a98cc4f5b7f` | native runtime | 18156956240 | `2b430ae44fddac62d0da011f88fe92b007d9b8727839cc5d9ce3887713e9db9d` |
| #1500 | `f82f98cde82b3cd214956005c210b5894736297c` | preflight | 18197334690 | `afbef82ef484931d8ca83a1dab2b783203e3fd77e7d9cc47a36ae33c73f5fb78` |
| #1500 | `f82f98cde82b3cd214956005c210b5894736297c` | native runtime | 18198443973 | `d3b997101d8e77a8bbd009513cf4c23cfb052b083a86cd2d2156f8cb88225e83` |
| #1501 | `a9277613e92c474eb5ad3041c393c32cc45a0608` | preflight | 18207187832 | `f0ca29431a66787c7ba7be2ccb19b40dcb2aef9e2581d868d61558708e51033f` |
| #1501 | `a9277613e92c474eb5ad3041c393c32cc45a0608` | native runtime | 18207132324 | `b8f7d4a357995b52b1e7b2d7b211572927f8a49735859a82fc109da185bcf2f3` |

## Local paired driver experiment

At `280f770e5bca4fb4da22cd4008ecbb1206b67951` on macOS arm64, run the
[overlapping setup](README.md#overlapping-the-two-builds-locally) with
four workers, Lean 4.35.0, Rust 1.99.1 and the small-qubit workload.
Both arms used the same prebuilt kernel and warmed offline Cargo inputs,
with stripping disabled for both debug profiles. Each standalone client had a new
target. The shared arm used a fresh target for its dependency build and
six clients. Host and library setup preceded the paired intervals.
The first pair overlapped other builds. The next two ran consecutively
after those builds finished. Preserve all three observations separately.

| Conditions | First | Standalone (s) | Shared (s) | Shared setup (s) | Cargo setup (s) | Lean compile and link (s) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Concurrent builds | Shared | 178.75 | 199.71 | 91.36 | 23.51 | 26.97 |
| No other project builds | Standalone | 75.05 | 77.78 | 32.78 | 12.11 | 9.10 |
| No other project builds | Shared | 91.81 | 71.99 | 26.32 | 12.86 | 10.11 |

Shared elapsed time includes setup. Setup includes the input checks.
The Cargo preparation can overlap Lean compilation. Adding the columns
would double count some work. The setup command produces no oracle result.

Reopening each report and its trace files confirmed 11 matching driver
pairs and 6,731 primary oracle comparisons per arm, including the six
independent Rust clients and their dependency checks. The earlier
[hosted observations](https://github.com/MGYamada/Qleisli/issues/223)
used 6,724 comparisons. Do not pool the different workloads. These local
runs provide no repeatable case for switching the hosted default.

## Hosted comparisons on 2026-12-22

### Two arms on one runner

The [source change](https://github.com/MGYamada/Qleisli/compare/7ea82e98d6ce371028228fb52bb992b29c09714a...6c2d75a07b7d4353fad6c57f6dbfeb7eb95932f8)
and the [changelog change](https://github.com/MGYamada/Qleisli/compare/6c2d75a07b7d4353fad6c57f6dbfeb7eb95932f8...0ff8667f92acbccfbe0e7b35b6a0730a6178e701)
used the historical 0.3.4 inputs and four workers. All ten attempt-one
driver archives matched their GitHub digests. The
[cancelled run](https://github.com/MGYamada/Qleisli/actions/runs/51090227198)
retained only a host record. The table lists the other nine runs in order.

Driver times include setup. Support times cover the separate maintained
source check with release defaults or `opt-level=0`. The registry column
describes the support build. Cold started empty. Primed had the same
47 files in each arm. Times are in seconds.

| Run | Change | Registry | First driver | CPU model | Standalone | Shared | Support default | Support opt0 |
| --- | --- | --- | --- | --- | ---: | ---: | ---: | ---: |
| [51064671505](https://github.com/MGYamada/Qleisli/actions/runs/51064671505) | source-proof | cold | standalone | 6975P-C | 133.44 | 102.30 | 213.48 | 82.07 |
| [51068668938](https://github.com/MGYamada/Qleisli/actions/runs/51068668938) | source-proof | cold | shared | 7763 | 189.76 | 139.78 | 270.74 | 120.30 |
| [51074209693](https://github.com/MGYamada/Qleisli/actions/runs/51074209693) | source-proof | primed | standalone | 6973P-C | 131.17 | 99.95 | 204.10 | 82.00 |
| [51078121070](https://github.com/MGYamada/Qleisli/actions/runs/51078121070) | source-proof | primed | shared | 7763 | 191.66 | 141.09 | 275.43 | 121.31 |
| [51084137460](https://github.com/MGYamada/Qleisli/actions/runs/51084137460) | source-proof | cold | shared | 7763 | 191.84 | 141.71 | 274.51 | 122.41 |
| [51128624910](https://github.com/MGYamada/Qleisli/actions/runs/51128624910) | source-proof | cold | standalone | 9V45 | 144.82 | 100.34 | 207.49 | 87.34 |
| [51145199131](https://github.com/MGYamada/Qleisli/actions/runs/51145199131) | descriptive | cold | standalone | 7763 | 187.04 | 137.92 | 267.11 | 118.21 |
| [51154119243](https://github.com/MGYamada/Qleisli/actions/runs/51154119243) | descriptive | cold | shared | 9V74 | 191.01 | 143.50 | 279.28 | 140.76 |
| [51160864985](https://github.com/MGYamada/Qleisli/actions/runs/51160864985) | descriptive | primed | shared | 8573C | 174.76 | 133.89 | 274.29 | 105.90 |

Rechecking the archived traces with the [original driver reader](https://github.com/MGYamada/Qleisli/blob/6c2d75a07b7d4353fad6c57f6dbfeb7eb95932f8/scripts/shadow_native_drivers.py)
gave 11 matching selectors and 6,731 primary oracle comparisons per arm
on every completed run. The original generated sources, process streams,
exit codes and oracle observations matched. Both support observations
matched after checking the original workspace locks, reconstructing
the linked manifests and checking metadata and build logs. The archives
do not supply the executables for a new replay.

On these runs, the shared driver took 23.3–30.7% less time within each
pair, with a median reduction of 26.1%. None of the opposite-order
runs matched on commit, case, registry and complete runner identity
together. No manual-kernel result is available in this sample.
The [current exact driver](../../scripts/test_lean_exact.py) uses a
different work-limit constructor. Equal counts do not establish equal
source, workload or performance.

### Whole smoke workflow

Four additional runs on `6c2d75a07b7d4353fad6c57f6dbfeb7eb95932f8`
kept the same smoke checks. Each run's preflight, experiment and native
runtime archives matched the published digests. The native report
bound the same kernel bytes. The support package and the checked
observations agreed after accounting for each run's identity and tool
paths. This comparison supplies no installed qualification.

Times are in seconds. CPU describes the `check-qleisli` job. Initial
queue and the macOS job's own queue are separate. Qleisli end and
feedback are measured from workflow creation. Runner time is summed.
The preflight records do not establish matching dependency cache states.

| Run | Profile | CPU model | Initial queue | Support | Qleisli end | macOS queue | Feedback | Runner |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [51132823122](https://github.com/MGYamada/Qleisli/actions/runs/51132823122) | baseline | 9V45 | 5 | 197 | 801 | 131 | 801 | 2418 |
| [51135924133](https://github.com/MGYamada/Qleisli/actions/runs/51135924133) | opt0 | 9V45 | 5 | 82 | 654 | 691 | 887 | 2145 |
| [51139318568](https://github.com/MGYamada/Qleisli/actions/runs/51139318568) | opt0 | 6975P-C | 4 | 83 | 665 | 5 | 665 | 2061 |
| [51141806455](https://github.com/MGYamada/Qleisli/actions/runs/51141806455) | baseline | 9V74 | 4 | 224 | 915 | 626 | 915 | 2413 |

Only the first two `check-qleisli` jobs had the same recorded CPU,
architecture, memory limit, image and logical CPU count. Support time
fell from 197 to 82 seconds and the job finished 147 seconds earlier.
The second run waited 691 seconds for `macos-source`, which finished
last. Workflow feedback took 86 seconds longer. The reverse order used
different hosts. Keep both optional settings out of the routine defaults
pending repeatable results on matched hosts and coverage of the other cases.
