# Qleisli Python connections

Copyright 2026 Qleisli Project Contributors. Licensed under Apache-2.0.

This development host package calls the separately installed Qleisli 0.3.2 Rust
executable built from the same checkout. The version denotes this development
checkout; Rust and Python registry publications are separate.
It does not embed Rust or require an LLVM installation. Install a local wheel,
then select `Client(executable="/path/to/qleisli", edition="2026")`.
You can also select the executable with `QLEISLI_BIN`. The client resolves its
selection to an absolute path at construction. The default `qleisli` and
other bare names use the process's executable search path and emit a runtime
warning. Each directory in that search path is part of the trust decision.
An explicit path selects the intended installation directly. The constitutional
edition is always an explicit constructor argument. Prebuilt all-in-one
platform wheels are not provided yet.

```python
from qleisli import Client

client = Client(executable="target/debug/qleisli", edition="2026",
                lean_kernel="/path/to/qleisli-kernel")
program = client.from_openqasm('''OPENQASM 3.0;
include "stdgates.inc";
qubit[2] q; bit[2] c; reset q;
h q[0]; cx q[0], q[1]; c = measure q;
''')
print(program.run())
print(program.sample(shots=8, seed=0))
print(program.to_qir())
```

Use `compile_project(path)` for a `.qli` project and `from_ir(bytes)` for a
QIRF artifact. A source project's explicit manifest edition must agree with
the client. Source checking uses the captured manifest and an
`--expect-edition=2026` assertion; this never overrides the manifest. Raw and
foreign inputs instead receive the explicit `--edition=2026` selection.
Missing, floating and unsupported editions reject. `Client.edition` is
read-only, and every `Program` retains its own immutable edition for subsequent
fresh checks. Host objects remain untrusted data, not acceptance receipts.
The `qleisli.result` v1 envelope and field types are unchanged. For a paired
installation, omit `lean_kernel`. The updated `Program.check()` accepts
`checker_identity` values `unpinned` and `package-bound-sha256-v1`. The latter
reports that the bundled checker matched the CLI's embedded byte count and
SHA-256. It does not authenticate the publisher. The client rejects unknown
identity values. Clients that only understand `unpinned` must be updated
before using a paired CLI that reports the new value.

`from_qir(text_or_bitcode)` requires the optional `qir` extra
(PyQIR 0.12.5, MIT, with its LLVM dependency notices). It supports the declared
QIR 2.0 Base terminal subset, not arbitrary LLVM or adaptive programs. The
reader runs in a separate process and never executes imported code. All inputs
then pass the native Lean verifier. `QleisliError.diagnostics` retains structured Rust
diagnostics. Result bit lists keep declared output order; probabilities are
numerical diagnostics and samples are local simulations, not device results.

The client checks the 1 MiB input limit before starting the reader. On Linux
the child sets both address-space limits (`RLIMIT_AS`) to at most 512 MiB
before importing PyQIR, retaining any stricter inherited bound. Failure to
set the limit stops translation. The budget includes Python, LLVM and mapped
libraries. It does not change the client's limits. On other platforms the
reader sets no memory limit. The client timeout applies on all platforms.
LLVM parses, verifies and formats the module before the reader checks
structural limits such as 17 functions, 64 blocks and 8,192 instructions.

On POSIX systems the host resolves `ps` through `os.defpath` and invokes its
absolute path to reclaim its private process session, including native checkers
in separate process groups. The
per-process `timeout` is followed by a cleanup window of at most two seconds
for descendant discovery and stopping. Successful and failed calls also reclaim
descendants; unavailable process inspection is an explicit connection failure.
This contains ordinary descendants, not programs deliberately escaping their
session. Non-POSIX systems currently reclaim the direct child only; complete
process-tree containment there requires a platform job API.

`python -m qleisli INPUT --edition=2026 --input=qasm|qir|qirf|qli --action=check|run|sample|emit-qasm|emit-qir|emit-ir`
provides a JSON command-line host. Sampling requires `--shots` and `--seed`.
Each operation rechecks the actual artifact. Mutating a Python object or its
serialized IR cannot create a trusted evidence handle.

To select an independently built and audited Lean kernel, use
`Client(executable="target/debug/qleisli", edition="2026", lean_kernel="/path/to/qleisli-kernel")`
or add `--lean-kernel=/path/to/qleisli-kernel` to the Python CLI. Every input path
(including QIR text/bitcode) and every subsequent `Program` method then requires
fresh native acceptance. Missing executables, rejection and malformed responses fail;
there is no fallback. Output IR is the exact checked artifact, and execution or
foreign emission uses its reconstructed program. A source build without an
explicit checker path requires `QLEISLI_KERNEL`. Cargo and the Python
wheel do not install or download the checker. A prebuilt native bundle needs no
Lean development installation. Missing and incompatible product versions reject.

For a checkout, install into a virtual environment (QIR support is optional):

```sh
cargo build --bin qleisli
(cd lean-kernel && lake build)
export QLEISLI_KERNEL="$PWD/lean-kernel/.lake/build/bin/qleisli-kernel"
python3 -m venv /tmp/qleisli-python
/tmp/qleisli-python/bin/pip install --only-binary=pyqir './python[qir]'
```

This builds only the pure Python host wheel; the separate Cargo step builds the
Rust executable. `--only-binary=pyqir` fails explicitly on platforms without a
reader wheel, instead of attempting a local LLVM build. Omit `[qir]` when only
OpenQASM/QIRF and QIR output are needed. PyQIR retains its own MIT license and
bundled LLVM/transitive notices; none of that binary code is included in this
host wheel.
