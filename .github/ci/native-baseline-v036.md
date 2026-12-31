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

## Hosted comparisons on 2026-12-30 and 31

### Two orders on one host

Each [manual dispatch](README.md#measuring-the-hosted-shadow-workflow)
below ran the two arms, then repeated them in the opposite order with
new build targets. The [source and proof change](https://github.com/MGYamada/Qleisli/compare/9a7202402feeb29976b62b360e4f9bc9336882a8...6bf9a15cf18868590f986b54fc835b740967582f)
and the [descriptive change](https://github.com/MGYamada/Qleisli/compare/a56f0b90059974f89b05ff5b1b26b778eb99fed8...6bf9a15cf18868590f986b54fc835b740967582f)
share the same head. The [manual kernel runs](https://github.com/MGYamada/Qleisli/compare/9a7202402feeb29976b62b360e4f9bc9336882a8...e81251d97b76a9130bd2c26656f637d6aa90e690)
use the same comparison base as the source change and a later head.
All ran the 0.3.5 development manifests with four workers.

Each run shared the host and the newly built kernel across both passes.
The extra replay step used `leanchecker --fresh` on `QleisliKernel` and
`Main` and checked both reduction fixtures. A dash means the step was
skipped. All times are seconds. Feedback and runner time include setup,
all four arms and evidence retention. These jobs exercise a subset of
the full release checks.

| Run | Change | Support registry | CPU | Queue | Extra replay | Feedback | Runner |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: |
| [52727493435](https://github.com/MGYamada/Qleisli/actions/runs/52727493435/attempts/1) | source-proof | cold | 9V45 | 4 | — | 2183 | 2179 |
| [52727506490](https://github.com/MGYamada/Qleisli/actions/runs/52727506490/attempts/1) | source-proof | primed | 6975P-C | 6 | — | 2189 | 2183 |
| [52727625506](https://github.com/MGYamada/Qleisli/actions/runs/52727625506/attempts/1) | descriptive | cold | 9V74 | 5 | — | 2484 | 2479 |
| [52727629410](https://github.com/MGYamada/Qleisli/actions/runs/52727629410/attempts/1) | descriptive | primed | 9V45 | 4 | — | 2254 | 2250 |
| [52905735019](https://github.com/MGYamada/Qleisli/actions/runs/52905735019/attempts/1) | manual-kernel | cold | 8370C | 38 | 482 | 3468 | 3430 |
| [52905745388](https://github.com/MGYamada/Qleisli/actions/runs/52905745388/attempts/1) | manual-kernel | primed | 7763 | 41 | 474 | 3656 | 3615 |

The first arm in each pass sets both build orders. Standalone uses the
ordinary drivers and the default support build. Shared uses one driver
bundle and a separate support build at `opt-level=0`. Driver times include
preparation. The support times include the maintained-source check.
The offline driver clients always used prefetched archives. Cold and
primed refer only to the initial support registry, with zero or 47 files
respectively. Each support build had its own Cargo home. The second
pass could benefit from warm operating system caches.

| Run | Pass | First | Standalone | Shared | Default support | Support opt0 |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| 52727493435 | 1 | standalone | 135.71 | 100.08 | 229.06 | 90.32 |
| 52727493435 | 2 | shared | 132.18 | 101.75 | 215.06 | 88.12 |
| 52727506490 | 1 | shared | 133.63 | 102.21 | 220.82 | 86.72 |
| 52727506490 | 2 | standalone | 131.57 | 101.08 | 220.72 | 87.23 |
| 52727625506 | 1 | shared | 150.67 | 114.30 | 225.04 | 112.78 |
| 52727625506 | 2 | standalone | 155.57 | 117.93 | 228.49 | 112.87 |
| 52727629410 | 1 | standalone | 142.11 | 102.79 | 214.84 | 86.78 |
| 52727629410 | 2 | shared | 139.67 | 97.99 | 225.53 | 91.56 |
| 52905735019 | 1 | standalone | 182.71 | 135.36 | 282.80 | 105.58 |
| 52905735019 | 2 | shared | 179.82 | 134.04 | 281.49 | 106.64 |
| 52905745388 | 1 | shared | 192.17 | 140.35 | 287.14 | 123.53 |
| 52905745388 | 2 | standalone | 197.83 | 142.56 | 293.00 | 127.47 |

The [order check](../../scripts/check_shadow_orders.py) and a second
read of the archives agreed on the process observations for all eleven
selectors, with 6,731 primary oracle comparisons in each arm. Rechecking
the four original locks, linked manifests, metadata, build logs and
standard-library records gave matching support observations within
each revision after accounting for the verified run and tool identities.
The two revisions carry distinct support package identities. The
archives retain traces and audit records. The counts describe repeated
bounded tests and add no theorem coverage.

Shared drivers finished sooner in all twelve passes. On `6bf9a15cf`
the reductions were 23.0–29.8% for drivers and 49.9–60.7% for support
with opt0. On `e81251d97` they were 25.5–27.9% and 56.5–62.7%
respectively. Each percentage compares two arms of one pass using
the standalone or default time as the denominator. The two passes
on each runner are correlated. The regular smoke job does not run
this driver workload.

The primed inventory matched across the four arms of each dispatch.
Both primed runs on the first revision recorded SHA-256
`56f4431ceb857b754f4f5cf9ad5dd8c21af57bd37c7696e4e2d08d12f3f8286c`.
The manual primed run recorded
`0417c2dedd7ea4a521ae443ba93b504dccc426f6654d4e63093786dc5136465c`.
The equal file counts alone cannot establish identical inputs across
revisions. Keep the groups separate.

The earlier [cold](https://github.com/MGYamada/Qleisli/actions/runs/52727660774/attempts/1)
and [primed](https://github.com/MGYamada/Qleisli/actions/runs/52727665988/attempts/1)
manual runs on `6bf9a15cf` completed both kernel replays. Each exceeded
the original hour during the reverse order. Both lack
`support-reverse/comparison.json` and `both-orders.json`. Exclude both
runs in their entirety. The complete manual runs above used the
[90-minute limit](../workflows/native-driver-shadow.yml) for that
combination only.

### Whole smoke runs at one revision

The four dispatches below ran at
[`1cf210877`](https://github.com/MGYamada/Qleisli/commit/1cf210877131995b79b6046b1f808a34b3fe53dd).
The requested profiles were baseline, opt0, opt0 and baseline.
All selected smoke with the `source-and-qptl` proof lane. The optional
driver comparison runs separately. Each checked the same kernel
and support package bytes and yielded the same normalized audit
observations. The dependency cache state was unavailable.

All times are seconds. Queue measures workflow creation to first start.
The macOS queue measures job creation to start for `macos-source`.
Qleisli end and feedback start at workflow creation. Runner time sums
the jobs that ran. CPU identifies the `check-qleisli` job.

| Run | Profile | CPU | Queue | Support | Qleisli end | macOS queue | Feedback | Runner | Last job |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| [52729183322](https://github.com/MGYamada/Qleisli/actions/runs/52729183322/attempts/1) | baseline | 8573C | 5 | 293 | 1336 | 18 | 1336 | 3341 | check-qleisli |
| [52732748294](https://github.com/MGYamada/Qleisli/actions/runs/52732748294/attempts/1) | opt0 | 9V45 | 5 | 82 | 918 | 560 | 918 | 3119 | check-qleisli |
| [52735281964](https://github.com/MGYamada/Qleisli/actions/runs/52735281964/attempts/1) | opt0 | 8573C | 4 | 95 | 999 | 939 | 1139 | 3288 | macos-source |
| [52905440372](https://github.com/MGYamada/Qleisli/actions/runs/52905440372/attempts/1) | baseline | 7763 | 4 | 287 | 1457 | 3 | 1457 | 3874 | check-qleisli |

The closest pair used 8573C CPUs, the same image and four logical CPUs,
with reported memory limits differing by 4,096 bytes. Support took 198
seconds less with opt0. The Qleisli job ended 337 seconds earlier.
The macOS job waited 939 seconds and finished last, leaving a feedback
difference of 197 seconds and a runner-time difference of 53 seconds.
No opposite settings matched on every recorded host field. Changes in
other steps, the unobserved cache state and the queue times prevent
attributing those differences to opt0 alone.

Keep standalone drivers, default support optimization and the existing
proof and release triggers. The comparisons establish neither a
repeatable full-workflow gain across the change categories nor permission
to reuse a build, skip a test or replace fresh proof replay.

### First-attempt archives

Each entry matched the GitHub artifact digest before inspection.
The two interrupted runs are included here to preserve the exclusions.
The archive IDs refer to the original retention windows.

| Run | Archive | Artifact ID | SHA-256 |
| --- | --- | ---: | --- |
| 52727493435 | driver | 18233112787 | 4e09c45d38e5f9e876a95ae73537a7e16fedff982987c395f0884c1b9da022d8 |
| 52727493435 | runtime | 18232221363 | 978e7839a7849400156658fa92b632b8811a55ef9002a50d7656ff573dcc062d |
| 52727506490 | driver | 18231879492 | 07df146a68f7748d04ea5367b65465fc011dfc5fb60e367a0e6848b5d22c3f05 |
| 52727506490 | runtime | 18232507337 | a88149ea5170dc426903ab99ef01d0b40b3f4813b33490c1bfc99dc286c40b90 |
| 52727625506 | driver | 18232574875 | 115d5e39ecfd8c079872da4f9f98ad246db336bd3f89ded19dbf80047abe7321 |
| 52727625506 | runtime | 18230824546 | e945163bfe63ca5a9dc9c95d0d63b03b593a80e68c78f06cfcbdfa75e0726f5c |
| 52727629410 | driver | 18232863802 | ddfc425d7113eb690d125d884be12491391cc5aad32e75da164969c5f8bd318a |
| 52727629410 | runtime | 18232012616 | 6bf8a74c1449d3539f7366618112affc2ef176249a7821f47ea046406c178b0b |
| 52905735019 | driver | 18308720823 | 0fb185232e5dc4b544f88c67a18c64e245cb908313f6e86c72a3819f756ed9b8 |
| 52905735019 | runtime | 18305459063 | 2f01329940b4cb1c371a77adbaab01095ce2ffcb6682ae333466633932ea56ea |
| 52905745388 | driver | 18308411550 | 5d87ce210d0c3b9a640a2d138ba54143a08ad6b6b2906e48d66e8798e0477814 |
| 52905745388 | runtime | 18307075825 | f2a55cbce39c3915a1f90be2faae55d4c8220dd5114248b0d2edf60361c9ef80 |
| 52727660774 | driver | 18235202810 | deaeaaf4027da66c9cb3154aa4b9093e86fe5f0740d533a6d440df9d56d84247 |
| 52727660774 | runtime | 18232562580 | df45845aafbabd1e5032ee7aea5f4ae2e75af729d97ad209a25e9a8d952b71f2 |
| 52727665988 | driver | 18233878841 | b16b3ac4a9b05305066621c944c32f367b251860daa885e4490393ea41ddcda8 |
| 52727665988 | runtime | 18232377422 | 13075147c0b807b9b49df788ca9592035d2b841edefd5225af9b6fea014db3da |
| 52729183322 | ci-preflight | 18232350571 | 149697d3aff02f61b4bb63b66c2299ac453f29a56aca7374f64a66e48e2d4f6b |
| 52729183322 | native-runtime-check-qleisli | 18233181919 | f32c4f157ce10b72a548ae672a6d60d5393ccccbb77f0defb9a15880e6874fa9 |
| 52729183322 | support-experiment | 18233785236 | abb9d9344fdb8244f65baca383053d458354e6e6a70aadb061c41130c2d9e47e |
| 52732748294 | ci-preflight | 18232683801 | 1a5bcf2157a18f9b4c35c3970a3f5d885201d563ab5313e60ad16f190e11712f |
| 52732748294 | native-runtime-check-qleisli | 18233916597 | 845f646a0bc63c55c4d3874c5805b0cfb67b455e5ffe6a17160faa9de63df606 |
| 52732748294 | support-experiment | 18233959465 | 9060304067e5aedc3e3f5eb401abde407c7ca9e22826354231e174d27d41f324 |
| 52735281964 | ci-preflight | 18234807393 | d675be05a0c5b458768f456ed442fa09178b75ddd3124933124dae027b69dbb0 |
| 52735281964 | native-runtime-check-qleisli | 18235766035 | 00475d8a97adb048f675500e99f47435e1760fa08478fd404a39ab4e1f8e0c2e |
| 52735281964 | support-experiment | 18236355176 | 013c4b52e77d46668cb9603f4a257337675759dbcb4447c320955f76abdd699c |
| 52905440372 | ci-preflight | 18305906059 | c6778b41907ec11e628ab625b7b60e17504573a9d68731922b449fad05daa39c |
| 52905440372 | native-runtime-check-qleisli | 18305308930 | cfb282c261ef933c4b6e7d9edfc3602b4f8c59751e52ba511e2b248e97327dd6 |
| 52905440372 | support-experiment | 18306696338 | 466453ab7ca4df5848680a32313b1a11b86015ef9b231a4d68b5c910685c3e94 |

## Original manifest inputs on 2026-12-31

At `96ae12457450a66b8768c8f8b573bec3ad817707` the
[original-input comparison](README.md#comparing-original-regression-inputs)
ran on Apple Silicon with Lean 4.35.0, Rust 1.99.1, four workers and the
standalone arm first. All eleven suites matched across arms on a fresh
run. The six Rust client dependency builds used six target directories
in the standalone arm and one in the shared arm.

| Suite | Independent comparisons per arm |
| --- | ---: |
| Interference | 1,260 |
| Exact | 81 |
| Finite | 121 |
| Raw | 90 |
| Raw completion | 84 |
| Observation | 156 |
| Branch function | 69 |
| QFT | 3,180 |
| QFT semantic (`--small --semantic`) | 2,580 |
| QFT graph | 744 |
| QPE | 4,080 |
| **Total** | **12,445** |

The first comparison failed. Both arms finished all suites but six Rust
standard error streams differed. They included SDK discovery and
`rust-objcopy` warnings. The fresh run used the pinned rustup toolchain
through its normal shims with host SDK access. No diagnostic was filtered.
Keep both raw report digests.

| Record | SHA-256 |
| --- | --- |
| Manifest | 8edc7080899d3861953b8f03ebdcacb3f6b046830fa471185f8e4e6427a407fe |
| Native checker | 53c7d478c438eb208295aa695a0aab3371092ba47ba1cc6af31a8cbb0c48815e |
| First refusal | 6d32f61c759d1c648e7376fdad5efdd3979c6796955524065721fb246be61ba6 |
| Fresh match | 2cfe701a06b0d07a35adf5d9e98dcfb9b05e95264314a8abb89a13e977db69d8 |

The other 61 groups are outside this trace comparison. The counts
describe the original inputs and carry no timing or release credit.

### Full local manifest on a separate unpublished build

The local 0.3.6 source was `ef27f91aa1f628a4eaae6f1860a5ac1a79850d97`.
It used the same manifest and driver implementation as the original-input
comparison above. The native checker had SHA-256
`05c8062d94bdcb70f4616cfea9bcda13c3458141f49b56c38403538bd7c6010a`.
Each complete trial used four workers, the same pinned tools and a new
output directory.

| Trial | Groups passed | Result record SHA-256 |
| --- | ---: | --- |
| Standalone | 72/72 | `981182d51bb0fa15dea06a67d24f61c98c6afa789f2ff6ead43fb2b46a6b6f83` |
| First shared | 71/72 | `d764d9bf1e89cbee0849ba6395903cede2f71a56e66289c5d61f93c3763ece00` |
| Isolated `engineering-pure` | 1/1 | `34bd88cbc0dbbb6e7a230822fdc548310f17d6bde99dfa2411b9c11a4e613f8d` |
| Fresh shared | 72/72 | `911faaf730c2c569c53a5f10182b56c1827a40bfd334940f0b175af28cf99e2b` |

The first shared run failed in `engineering-pure`. The historical-format
negative test expected exit 1. Its CLI child received SIGKILL with empty
output. The cause remains unknown. The isolated check passed its three
commands. The fresh shared trial ran every command again. Neither the
incomplete run nor the isolated check contributes to the complete result.

Both successful full runs executed 122 commands. The 327 Cargo test
names and groups matched, as did the four additional names in nested
logs. The eleven suites each retained the comparison counts above.
The native validation reports held 549 process observations and 124 corpus
cases. The interop reports held 264 observations. Replacing just the
unique temporary directory prefix in each report reproduced its peer
byte for byte in both directions. Paths appeared in 200 commands and
three standard output records. No exit codes or standard error streams
differed. This check is separate from the eleven exact trace comparisons.

The default interop tests skipped optional PyQIR and LLVQM. An additional
local run with both tools passed all 17 tests, covering 294 observations.
The external OpenQASM and QIR suite passed four tests with LLVM 18.1.8.
These local checks give no hosted timing, release or proof qualification.

### Original inputs on a GitHub runner

[Attempt 1, job 163914853161](https://github.com/MGYamada/Qleisli/actions/runs/52943373803/job/163914853161)
tested `700aae9a2a0c7729b30cf85c11ab634d7274bea9` on Ubuntu
with four workers. The 232-path diff against
`9a7202402feeb29976b62b360e4f9bc9336882a8` selected the
source/proof comparison. The product version was 0.3.5.
The shared driver ran first in each comparison. Each standalone arm
used six separate Rust dependency targets and each shared arm used one.

After the small-system and primed support experiments, the job ran the
eleven original suites in both modes. A second reading of the archives
checked the native build record, manifest, generated driver source,
process traces and independent oracle records. The two modes agreed
within each comparison. The original suite counts match the local table
above. There were 12,445 primary oracle comparisons per arm on the
manifest inputs and 6,731 per arm on the smaller inputs. The two sets
overlap. The support reports also agreed after checking the four original
workspace locks, linked manifests, metadata, build logs, native runtime
and standard-library bindings separately.

| Checked record | Artifact ID | SHA-256 |
| --- | ---: | --- |
| Driver archive | 18322514936 | 962400dc786c5e831d5b420b318a9a9fd307dd296072243eb2de87a8c481729a |
| Runtime archive | 18322247549 | de8be2e0a1a73c971ac7c2b50da3b1e09a73b56d3b03f4c739c4d3bcb8e1d77c |
| `driver-coverage/comparison.json` | 18322514936 | 53b151edbf4893a9a32ea98f2efa2cf4ac1862fef68739037ded294ec399cba7 |
| `driver-shadow/comparison.json` | 18322514936 | 8422ebad15cc743914b6b16c140d09db5e2b70e07d99da135eb8314303578985 |

The 61 omitted groups remain explicit. Neither the reverse-order pass
nor the extra manual kernel replay ran in this dispatch. Exclude the
entire run from timing comparisons and release qualification.

## Whole smoke dispatches with an isolated support registry

Twelve completed runs tested [the same 0.3.5 tree](https://github.com/MGYamada/Qleisli/commit/ec8023ec12dba8c044bcda73c24014f4decd8eb6)
on the experimental branch. Each first attempt ran ten jobs successfully.
Only `deploy-pages` was skipped. The source base
`9a7202402feeb29976b62b360e4f9bc9336882a8` gave a 231-path full
diff. The docs base `61ca780b53bfc481365e0c988423d944d9bc03ae`
changed only `CHANGELOG.md`. These are reference diffs at the same
head. Every completed dispatch used the same workload and
ran `smoke` with `source-and-qptl`.

The three completed blocks cover cold and primed source runs and
primed docs runs. Each block ran both settings in both orders, one
workflow at a time.
Baseline uses ordinary optimization. The only opt0 override sets the
Cargo release optimization level to zero in the maintained-source audit.
Cold starts that step with an empty Cargo home. Primed starts it offline
with 68 locked archives and 65 index files. No project build output
passes between runs. The states of other caches are unknown.

All times are seconds. Initial queue runs from creation to first start.
Span excludes that initial queue. Feedback includes it. Runner sums
the durations of the active jobs, including overlaps. Mac queue is the
wait of `macos-source`. CPU, native build and audit, registry setup,
support build and audit, and job duration refer to `check-qleisli`.
Setup is included in job and workflow totals. The registry column
identifies the full starting inventory.

| Run | Diff | Home | Setting | CPU | Registry | Queue | Native | Setup | Support | Job | Mac queue | Span | Feedback | Runner | Last |
| --- | --- | --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| [52929085673](https://github.com/MGYamada/Qleisli/actions/runs/52929085673/attempts/1) | source | primed | baseline | 9V45 | 3c41ced1c | 4 | 614 | 2 | 187 | 944 | 3 | 945 | 949 | 3138 | check-qleisli |
| [52931332285](https://github.com/MGYamada/Qleisli/actions/runs/52931332285/attempts/1) | source | primed | opt0 | 6975P-C | 3c41ced1c | 5 | 682 | 2 | 88 | 949 | 4 | 949 | 954 | 3067 | check-qleisli |
| [52933537411](https://github.com/MGYamada/Qleisli/actions/runs/52933537411/attempts/1) | source | primed | opt0 | 8573C | 746da29c2 | 4 | 695 | 3 | 94 | 972 | 3 | 973 | 977 | 3379 | check-qleisli |
| [52935764319](https://github.com/MGYamada/Qleisli/actions/runs/52935764319/attempts/1) | source | primed | baseline | 7763 | 3c41ced1c | 6 | 956 | 2 | 288 | 1467 | 1166 | 1467 | 1473 | 3664 | check-qleisli |
| [52939343167](https://github.com/MGYamada/Qleisli/actions/runs/52939343167/attempts/1) | source | cold | opt0 | 9V45 | empty | 4 | 675 | 0 | 89 | 925 | 3 | 926 | 930 | 3296 | check-qleisli |
| [52941571939](https://github.com/MGYamada/Qleisli/actions/runs/52941571939/attempts/1) | source | cold | baseline | 9V45 | empty | 4 | 631 | 0 | 202 | 992 | 7 | 993 | 997 | 3120 | check-qleisli |
| [52943935292](https://github.com/MGYamada/Qleisli/actions/runs/52943935292/attempts/1) | source | cold | baseline | 6975P-C | empty | 4 | 640 | 1 | 219 | 1024 | 3 | 1024 | 1028 | 3291 | check-qleisli |
| [52946449792](https://github.com/MGYamada/Qleisli/actions/runs/52946449792/attempts/1) | source | cold | opt0 | 9V45 | empty | 5 | 591 | 0 | 76 | 818 | 8 | 818 | 823 | 3123 | check-qleisli |
| [52948422792](https://github.com/MGYamada/Qleisli/actions/runs/52948422792/attempts/1) | docs | primed | opt0 | 7763 | 3c41ced1c | 5 | 952 | 3 | 122 | 1300 | 3 | 1300 | 1305 | 3669 | check-qleisli |
| [52951495895](https://github.com/MGYamada/Qleisli/actions/runs/52951495895/attempts/1) | docs | primed | baseline | 6975P-C | 3c41ced1c | 5 | 640 | 2 | 219 | 1078 | 4 | 1078 | 1083 | 3125 | check-qleisli |
| [52954247192](https://github.com/MGYamada/Qleisli/actions/runs/52954247192/attempts/1) | docs | primed | baseline | 9V74 | 3c41ced1c | 4 | 726 | 3 | 221 | 1127 | 245 | 1127 | 1131 | 3165 | check-qleisli |
| [52956951719](https://github.com/MGYamada/Qleisli/actions/runs/52956951719/attempts/1) | docs | primed | opt0 | 9V74 | 3c41ced1c | 4 | 776 | 2 | 117 | 1084 | 5 | 1084 | 1088 | 3312 | check-qleisli |

### Differences within each block

Across all six baseline runs, registry setup plus the support audit
took 189–290 seconds. Across the six opt0 runs it took 76–125 seconds.
The ranges for workflow feedback overlap (949–1,473 seconds on baseline
and 823–1,305 on opt0), as do those for summed runner time.

Each entry subtracts the baseline median from the opt0 median. There
are two runs per setting. Negative times are shorter. These summaries
include unmatched hosts and index states, so they cannot isolate a
compiler effect. Audit plus setup adds both steps before taking the median.

| Diff and home | Support | Audit plus setup | Job | Mac queue | Span | Feedback | Runner |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| source / primed | -146.5 | -146 | -245 | -581 | -245 | -245.5 | -178 |
| source / cold | -128 | -128.5 | -136.5 | +0.5 | -136.5 | -136 | +4 |
| docs / primed | -100.5 | -100.5 | +89.5 | -120.5 | +89.5 | +89.5 | +345.5 |

The pairs below agree on runner image, architecture, CPU model,
logical CPU count and memory limit in `check-qleisli` within the same
block. All three also matched on the full support registry. Other
jobs, host load and queues can still differ. The sign convention is
the same as above.

| Baseline | opt0 | Same inventory | Native | Audit plus setup | Job | Mac queue | Span | Feedback | Runner |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 52941571939 | 52939343167 | yes | +44 | -113 | -67 | -4 | -67 | -67 | +176 |
| 52941571939 | 52946449792 | yes | -40 | -126 | -174 | +1 | -175 | -174 | +3 |
| 52954247192 | 52956951719 | yes | +50 | -105 | -43 | -240 | -43 | -43 | +147 |

Two cold source comparisons shared the same baseline on a 9V45.
Feedback fell by 67 and 174 seconds. Total runner time rose by 176
and three seconds. In the primed source block no opposite settings
matched on every recorded host
field. The 1,166-second Mac queue in the last baseline overlapped
other work. Subtracting it from total feedback would overstate its
effect.

The primed docs comparison on a 9V74 matched the complete starting
registry and all five recorded host fields. Support with setup fell by
105 seconds, but the native step took 50 seconds longer. Feedback fell
by 43 seconds and runner time rose by 147 seconds. Including the unmatched
hosts in the block reverses the sign of the feedback difference.
No single job timing predicts the total cost.

### What the archives establish

The support registry inventories had the following SHA-256 digests.
The locked archive digest was
`f68afbd5aa6be6c2cd2863176ae59aeafd1c1301efa92c8aaaab91886381ede7`
in every primed run. Only index entries differed among primed inventories.
Equal archive closures alone do not imply equal starting registries.

| Registry | Runs | SHA-256 |
| --- | ---: | --- |
| 3c41ced1c | 7 | 3c41ced1c58dba76cd0a5e7c093c718ee40730871d94c93ca7241fabda7a27e6 |
| 746da29c2 | 1 | 746da29c22dcd9027431f3815d7c7e9f139fe9281842e357792a86c41f53f47b |
| empty | 4 | 44136fa355b3678a1146ad16f7e8649e94fb4fc21fe77e8310c060f61caaff8a |

| Same in each run | SHA-256 |
| --- | --- |
| Native kernel | bb76d76cc4fa3c7344f5139da5ff79a2e837ceb7291992778c1fb980749eba5f |
| Support package | 5803660ea7fea80e378bdb43da90d687355d5aef324ae75a8cb4b2d4ea9d0b02 |
| Normalized observations | 39cd8710cc02731cee92095835c0562288498ffed2a4cb9d6f5e5c8c8195ef70 |

The archive review checked the preflight selection, run and attempt,
job and host, four companion locks, linked manifests, metadata and
build log digests, kernel and support bindings, audit output and
standard-library reference. Accounting for the run and tool identities
left the same observations. The comparison retained the route,
phase-execution, wide-codec and sparse-matrix reports alongside the
support audit and standard-library reference. The 287 route observations
preserve three known `phase4/project-*-R_infty` discrepancies and 15
missing mixed cells in the non-strict report. These gaps remain open.

The [earlier full and manual comparisons](https://github.com/MGYamada/Qleisli/pull/221)
ran 65 native groups and 66 commands. Their execution span excluded
initial queue. The current 72-group, 122-command manifest and the
eleven-driver comparison are both outside this hosted smoke workload.
Neither the historical full profile nor its result-only probe is a
matched control. The earlier manual-kernel experiments above cover
another workload. Keep the standalone driver, normal support build,
proof lanes and release checks. No timing here authorizes a skip, a
release decision or a change of default.

For [#223](https://github.com/MGYamada/Qleisli/issues/223) the
maintainer ended the comparison after twelve complete runs. The
[next dispatch](https://github.com/MGYamada/Qleisli/actions/runs/52959504192)
was cancelled at that request and is excluded in full. There is no
completed cold docs block. The maintainer agreed to proceed with v0.3.6
preparation without requiring a reduction in summed runner time. Keep
the measured costs for any future review of the defaults. The series
establishes no general runner-time saving.

A separate [ordinary push](https://github.com/MGYamada/Qleisli/actions/runs/52931792569/job/163876196865)
reached the 25-minute job limit during command support measurement.
The native step took 991 seconds, the support audit 295 seconds and the
interrupted measurement 59 seconds. The [later push](https://github.com/MGYamada/Qleisli/actions/runs/52943366140/attempts/1)
passed on a different commit. Both are outside these comparisons.

<details>
<summary>Verified archives for each complete first attempt</summary>

The IDs refer to the original GitHub retention windows. Each digest
covers the downloaded ZIP. Runtime is the `check-qleisli` native runtime.

| Run | Archive | Artifact ID | SHA-256 |
| --- | --- | ---: | --- |
| 52929085673 | preflight | 18314188754 | ffc96a4f0e66413b1b083b2149a9c914fab411b62075ae8c86b5081f9f826fde |
| 52929085673 | runtime | 18314753629 | 38b334c9d3737fdf96dcc743bdbf5ea4bf0ece459a799d53343baccd6de24a57 |
| 52929085673 | support | 18315582825 | ba4cfda61f7004d40bf8a72e4fe39a139eb83e25feac5246882d7af6b2a65129 |
| 52931332285 | preflight | 18315828094 | f7dfdf935309bdd4bbf37d5184e4b2d1e0e1eb2cd5dddb61c8cafb2ae65fd529 |
| 52931332285 | runtime | 18316905334 | aa84b2745adc91c1aa43570f31b8a49bf58625c4a0ffbda265de113e1457dbcc |
| 52931332285 | support | 18316338302 | aa43eb865dfa9e47234fdc20307ae9b07ebd3947cdfcabfcc7ecb6808e421d8a |
| 52933537411 | preflight | 18316434209 | cf1152c4097141254afbb3d99c8f409aa9464aee8199e18f5ca5299f5c1d182f |
| 52933537411 | runtime | 18315759787 | 315ba23526ef113bbf28f0a3cf69b5347d4991919e4152f7a3343aacb7e22541 |
| 52933537411 | support | 18317930589 | 263ab606be17af685019d071e46ce3a612c7ac852f110302f543101ca19d1639 |
| 52935764319 | preflight | 18316064786 | 6fe09a1da3aafbf88052d2d5ed03a79affbce73abb98d7c022eedda59d74fd5f |
| 52935764319 | runtime | 18318204173 | a40e6489b3fae412b39afa740066c017bd34dc3d0cb404edf703766eaa52a3b3 |
| 52935764319 | support | 18319131121 | 3c06b3bc0015e73352552f2b84578a02a3cb559642b423f728ecd5a9005696b9 |
| 52939343167 | preflight | 18318637880 | 657abd10ed8016adb0a3990dbbacb1e272c5cb4b845d781379456dbad391c95f |
| 52939343167 | runtime | 18319702002 | 886a6696b667d457ac601aa17cd25ebef286dcf94276a42caf52f56f39a7720f |
| 52939343167 | support | 18318229908 | 7c47cd024e67b4dd5b76daa2ad23f6d2c131edf79016c17c4734009dc101dc51 |
| 52941571939 | preflight | 18319483560 | ffc97eb4ea97ffcef6516a15031ddad840de04e0766dd8a4cb31bdaa82b16eec |
| 52941571939 | runtime | 18320816107 | 58aa8a8e93d2d21a600c5a1c0cbb732bbcd8f6ec43c2d2ba10d2278a039f5f9f |
| 52941571939 | support | 18321950036 | 6812a28172030d6ae1d2c1d08d7db0a2ef321ef62c898f09f5870ed49d57671d |
| 52943935292 | preflight | 18321078027 | 56c2b60c57576f325260863e019c73d1a03cbdc6c4e6e63a08a03c943384b89d |
| 52943935292 | runtime | 18321083077 | 0414c77144772b8bc2302c3b221f25cfff809153ba90914e8ec769b81cb2aaca |
| 52943935292 | support | 18321948385 | c66845d1b1e6eecc492cd1a40846cafe5d087675dd4adca4d5ebd29803beca7e |
| 52946449792 | preflight | 18322033637 | efd6dfc8aebcc6142f0205a0c5f388a5f7156ea3d4e03c2987e7c6888eaa132b |
| 52946449792 | runtime | 18323181193 | 4bb591572077f53ba965ffebd55659c49353d5ea1a9356139f2cb99637ee7c57 |
| 52946449792 | support | 18323040933 | 5bfe8ee7d55102c24d59c3541868a49b80f6bb77370cd3eedc359cfef43c1d85 |
| 52948422792 | preflight | 18323167413 | d129baf6f6fa359a9e7bbb8818685b9e705b1ed4eeed7cc24d9c307242546787 |
| 52948422792 | runtime | 18324456212 | f95bfd04779c5715936ed877c2efcb53be670511439dbbeeb539936d6231b126 |
| 52948422792 | support | 18324216349 | c265f93a4be23f33610bfe784d897879e1583664473a82860f352f6fd96cc57c |
| 52951495895 | preflight | 18323364076 | 47654a924db8662365df7d764a95cd2da9d8f226aa3cd1a67ac9c5516f4307cb |
| 52951495895 | runtime | 18324991712 | 627f36276a6b74c74295ec5bfdbb8cda1278365704a9fcb07ea4d30347adcbf1 |
| 52951495895 | support | 18324854194 | ac5e2cd731d17ff54764010b6c59ab81486d99097431283abcb2df784036ed13 |
| 52954247192 | preflight | 18325622823 | 7581b4657197f161672b909b49aa66edb55ada77572d6bd4a4550a09edf596f4 |
| 52954247192 | runtime | 18325044256 | fd30e9ce427f7023eccfc1e4da536b02f862b9fb20cdb96feae4cbffe345d4e4 |
| 52954247192 | support | 18326820855 | 91a82b6c5b42ad1924d6787090e02e88ed86f13722a85f5fc1de69d7ac27690f |
| 52956951719 | preflight | 18327256108 | ff1085a18c7c1384ab25d148189645e8d568c32991f8dade6049feaf416cbfce |
| 52956951719 | runtime | 18328140270 | 92ebdbfb9cfd80a83cc19c79733bc94db945bcdfa47ae241ff50f56e6bac3f2b |
| 52956951719 | support | 18328170321 | 1c216a733b05b742413f9ab4f43f84d9984b61ce7e3c542342c91a372c986410 |

</details>
