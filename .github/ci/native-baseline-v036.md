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
