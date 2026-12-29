**Removal condition.** Delete this experiment and its dedicated tests when
[Qleisli #1313](https://github.com/MGYamada/Qleisli/issues/1313) passes its
full qualification on a pinned LLVQM release with #112 and #131, including
the two-width source-to-C++ checks, CPU and NVIDIA GPU conformance, failure
diagnostics, regression checks and documentation.

# Experimental CUDA-Q simulator

This source-only experiment carries no compatibility promise. Its numerical
results are outside the trusted boundary and cannot certify a program, target,
resource claim or release. It consumes only files written by `qleisli emit-ir`.

The CLI cannot emit a separate typed checking frame. This excludes
programs that need one for a record or enum, a `clean` or `dirty` workspace
or a `with_computed` oracle on a `Q<Bits<n>>` register, even if `run`
returns a single bit. The same file restriction applies to `interop emit-llq`.
The [export diagnostic](../../docs/src/reference/diagnostics.md#portable-artifact-verification)
points to the responsible source and can suggest a direct OpenQASM export.
This adapter cannot read that alternative format.

## Run from a checkout

Use a matching Qleisli CLI and [native Lean checker](../../README.md) with
edition 2026. Put the CLI on PATH or set `QLEISLI_BIN` to its absolute path.
Set `QLEISLI_KERNEL` for development builds. CUDA-Q is an optional dependency
of this directory alone. From the repository root, use a fresh output path.

```sh
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
py="$work/venv/bin/python"
"$py" -m pip install -r experimental/cudaq/requirements.txt
export PATH="$PWD/target/debug:$PATH"
export QLEISLI_KERNEL="$PWD/lean-kernel/.lake/build/bin/qleisli-kernel"
qleisli emit-ir examples/feedback --output="$work/feedback.qirf"
"$py" experimental/cudaq/simulate.py "$work/feedback.qirf" \
  --target qpp-cpu --shots 4096 --include-shots
```

The experiment uses the existing `qleisli interop check` command on the
same bytes it parses. It never compiles source, imports QASM, evaluates
embedded source strings or calls `qleisli run`. A valid file does not
authenticate its origin. Keep the emission command and original file for
reproduction. An independent native check grants no authority to CUDA-Q.

| Required target | Use | Constraint |
| --- | --- | --- |
| `stim` | Wide Clifford circuits on CPU | Rejects non-Clifford instructions |
| `qpp-cpu` | General circuits on CPU | Dense complex state vector |
| `nvidia` | General circuits on Linux with a supported NVIDIA GPU | Requires the CUDA-Q GPU runtime and sufficient device memory |

Install the [appropriate CUDA-Q runtime](https://nvidia.github.io/cuda-quantum/latest/using/quick_start.html)
for the host. This tool checks the actual backend after explicitly selecting
it. An unavailable or different simulator, unsupported instruction or failed
check stops execution with a diagnostic on stderr and a nonzero exit. There
is no fallback, hardware submission, or dependency from the ordinary CLI.
There is no fixed qubit count limit in the adapter. The emitter, native
work budgets, transport size, SDK, host and device memory still constrain
the circuit. Dense state storage grows exponentially. Start small.

## Read the results

JSON on stdout reports `experimental: true`, `trusted: false`, the selected
`target`, its `simulator`, allocated `qubits`, `copies`, `shots` (default
1024) and `counts`. The keys are bit strings in the declared
[`classical_outputs` order](../../docs/src/reference/type-model.md#bit-order-and-basis-indices).
Preserve leading zeroes. Counts sum to the shot count. With `--include-shots`,
`samples` holds results in CUDA-Q return order and the same rows produce
the counts. The feedback example yields only `00` and `10`, about equally
often. Each result is one observation and conveys no exact probability.

The [fixed kernels](kernels.py) consume numbers derived from checked
finite QIRF2. The implementation tracks live quantum owners, reinitializes
reused axes and merges the selected quantum and classical values after a
branch. It implements zero preparation, basis fanout, joins, splits, wire
permutations, H, X, Z, S, T, supported controls and adjoints, measurement,
discard, reset, classical bit operations and measurement-dependent branches.
Contracts follow the referenced implementation and keep controlled phase.
Checked logical circuits and diagonal computed phases have direct translations.

The supported fragment requires a closed program using at least one qubit.
General basis embeddings, arbitrary permutations, structural workspaces,
some nested controls and coherent `quantum_if` operations can be refused.
All branches must lower successfully. Individual shots and dynamic feedback
use [`cudaq.run`](https://nvidia.github.io/cuda-quantum/latest/using/examples/sample_vs_run.html).
A fixed terminal Clifford measurement on `stim` can use `cudaq.sample` for
aggregate output. The experiment uses neither dense result enumeration nor
integer serialization of wide bit strings.

## Reproduce the width study

```sh
"$py" experimental/cudaq/cases.py --ghz 100 "$work/inputs"
"$py" experimental/cudaq/simulate.py "$work/inputs/ghz100.qirf" \
  --target stim --copies 100 --shots 2048 > "$work/wide.json"
"$py" experimental/cudaq/qualify.py --target stim
```

The generator writes a test project and invokes the real emitter. The
simulator receives just that file. `--copies` defaults to one. Each copy
uses disjoint slots of a single CUDA-Q register. Public results are
concatenated in copy order within each shot. The GHZ study requires every
copy to be prepared before the first measurement. One hundred independent
GHZ(100) states exercise 10,000 simultaneous qubits. They do not establish
global entanglement across 10,000 qubits.

The study tests 1, 10 and 100 copies of one file. Each 100-bit block must
be constant. Over 2,048 shots, both each block's one frequency and each pair's
disagreement frequency must be within 0.10 of one half. Add
`--search-to 10000` to probe increasing single-project widths, then narrow
the interval between success and an emitter refusal. The search can take
several minutes. Its result concerns this generator and toolchain only.

## Tests and removal

```sh
"$py" -m unittest discover -s experimental/cudaq -v
```

The tests require the CPU simulators and a working native checker. Set
`QLEISLI_TEST_NVIDIA=1` to require GPU tests as well. The tests compare
small circuits with independent expectations and the existing CLI. They
check unsupported branches before execution and exercise invalid files,
target mismatch, copy correlation and individual shot order. See
[measured results](RESULTS.md) for the recorded scope.

On qualification of #1313, remove this directory and its entry in the
[experimental index](../README.md). The standard language, checker,
simulation commands, packaging and dependencies need no rollback.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
