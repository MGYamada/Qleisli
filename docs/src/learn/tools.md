# Working with the tools

You have typed `qleisli check` and `qleisli run` in every lesson and read
only the last lines of their output. This lesson goes through the commands
one at a time on a single small program. At the end you will know what each
command reports, and which questions the report leaves for the next part of
the book.

The [command support matrix](../reference/command-support.md) shows when
one example can also run by name, in QLT or in a documentation test, and
which part of it you can profile.

## A program to work on

Replace `bit-lab/main.qli` with a coin flip. The lines that begin with `//!`
and `///` are documentation comments.

```qli
//! A coin that the caller reads once.

/// Prepares an equal superposition and measures it.
observe fn main() -> Bit {
    let q = h(init0());
    measure_z(q)
}
```

## Read the check report

Run `qleisli check bit-lab` and read every line this time.

```text
checked source: bit-lab
native checks: IR structure, ownership, interface, classical scope and decoded execution view; 1 concrete local roots, 24 bundled roots
checker: /path/to/qleisli-kernel
checker identity: unpinned
native decisions: 76; native requests checked: 2
entry request checked: false
source preservation: not proved
```

The counts depend on your program and on the bundled standard library.

| Line | What it tells you |
| --- | --- |
| `checked source` | The project directory that the command read. |
| `native checks` | The checks that the native verifier ran, and the number of functions it checked. One is yours. The others belong to the standard library. |
| `checker` | The path of the native verifier that made the decisions. This example uses a development build and `QLEISLI_KERNEL`. |
| `checker identity` | `unpinned` gives no package byte check. A paired CLI reports `package-bound-sha256-v1` when the sibling verifier matches its embedded size and SHA-256. This does not authenticate the publisher. |
| `native decisions` | The number of times the verifier accepted something during this check. Repeated decisions count each time. |
| `entry request checked` | `false` means the verifier checked `main` without a separate request. A request asks the verifier to check one more stated property of an artifact. Without one, the decision covers the checks on the `native checks` line. |
| `source preservation` | `not proved` means the checks cover the program that the compiler handed to the verifier. They do not prove that it matches your source. |

The report is careful about what it claims. Two of its lines say what the
check did not establish. The
[production boundary](../reference/production-boundary.md#cli-success-reports)
defines every field.

Notice the word `checker` in the report. The lessons have said "the checker"
for whatever accepted or rejected your program. Two programs share that
work. The `qleisli` command checks your source and prints the diagnostics
you have repaired. The native verifier decides acceptance, and the report's
`checker` line names it.

## Run and sample

`qleisli run bit-lab` prints the distribution of the result.

```text
0: 5.000000000000e-1
1: 5.000000000000e-1
```

`run` computes these probabilities from a simulation of the whole program.
`sample` draws individual results. It needs the number of shots and
a seed, and the same seed gives the same shots. How many ones do you
expect in eight shots?

```sh
qleisli sample bit-lab --shots=8 --seed=0
```

```text
1
0
0
1
0
0
0
1
```

Count the ones in this sample. Compare their **frequency**, the share
of shots that returned one, with the probability from `run`.

\\[
  \begin{aligned}
    P(1) &= \tfrac12 = 0.5,\\
    \text{Frequency of 1} &= \tfrac38 = 0.375.
  \end{aligned}
\\]

You expect four ones on average over many such samples. A single
sample of eight can give three.

## Give the result to another program

`check`, `run` and `sample` accept `--format=json`. A script can then read
the result without parsing text.

```sh
qleisli run bit-lab --format=json
```

```json
{"format":"qleisli.result","version":1,"command":"run","outcome":"ok","diagnostics":[],"result":{"distribution":[{"bits":[false],"probability":0.5000000000000001},{"bits":[true],"probability":0.5000000000000001}]}}
```

A rejected program gives the same envelope with its diagnostics in the
`diagnostics` list. Put the ownership mistake from
[the second lesson](ownership.md) back and run `qleisli check bit-lab
--format=json` to see one. Restore the coin flip afterwards.

## Render the documentation

`qleisli doc` takes one source file and prints its documentation comments
as Markdown, with the signature of each function.

```sh
qleisli doc bit-lab/main.qli
```

The output begins with the module comment and continues with one section
for each function. Below its title it prints this line.

```text
Source documentation only; no type, ownership or contract verification is implied.
```

`doc` reads comments and signatures. It does not check the program, so it
needs no verifier.

## Keep the checked program

The compiler translates your source into an **intermediate representation**
(IR), a lower-level form of the program that the verifier checks. `emit-ir`
writes that form to a file.

```sh
qleisli emit-ir bit-lab --output=coin.qirf
```

```text
emitted checked IR: coin.qirf
native checks: IR structure, ownership, interface, classical scope and decoded execution view
checker: /path/to/qleisli-kernel
checker identity: unpinned
artifact root request checked: false
source preservation: not proved
```

Open `coin.qirf` in an editor. It is a short JSON file that lists the
preparation, the Hadamard and the measurement. `verify-ir` checks such a
file on its own, without the source. A file has no manifest, so you name the
edition on the command line.

```sh
qleisli verify-ir coin.qirf --edition=2026
```

The verifier accepts the file and prints the same checks. Try changing the
gate name `"h"` in the file to `"hh"` and run `verify-ir` again.

```text
invalid_ir: Lean native checker rejected the artifact/request; no fallback
```

The verifier decides from the bytes in front of it. It does not matter who
wrote them.

## Export a circuit

The `interop` commands exchange programs with other formats. They are
experimental test features and are not suitable for real quantum hardware.

```sh
qleisli interop emit-qasm bit-lab --input=qli
```

The command prints a JSON result. Its `text` field holds an OpenQASM 3
program with a reset, an `h` gate and a measurement. `qleisli --help` lists
every command and option.

### Export a QIRF file to LLVQM

The experimental Rust exporter reads finite QIRF and writes LLQ 1 source
for the [LLVQM Lean DSL](https://github.com/llvqm/llvqm-project).
From a Qleisli checkout, try the Bell pair with two fresh paths.

```sh
qleisli emit-ir examples/bell --output=bell.qirf
qleisli interop emit-llq bell.qirf --input=qirf --edition=2026 --output=bell.llq
```

The second command checks the QIRF bytes with the native Lean verifier
and returns the circuit in JSON under `result.text`. With `--output`, it
also writes the same UTF-8 bytes to the specified path. If the file already
exists, the command reports an error and leaves it untouched. Use `-` as
the input path to read QIRF from standard input.

The generated entry point returns the two visible bits in QIRF order.

```text
llq 1

def circuit : Circuit (Vector Bool 2) := do
  let q0 ← qubit
  let q1 ← qubit
  applyGate .h [q0]
  applyGate .cx [q0, q1]
  measureAll #v[q0, q1]

#run circuit
```

Install LLVQM separately to compile and run this file. **Only compile
trusted `.llq` files.** LLVQM runs Lean commands even during `verify`.
If you have files from the earlier line-based exporter, rerun the export
on the original QIRF inputs. Both syntaxes start with `llq 1`.

```sh
llvqm verify bell.llq
llvqm compile bell.llq -o bell.llqir
llvqm run bell.llqir
llvqm export bell.llqir --to qasm
```

LLVQM selects `#run circuit` by default. You can also pass `--entry circuit`
when compiling the source. See the [export limits](../reference/realization.md#experimental-llq-1-export)
before trying other circuits.

## What did the check establish?

You have seen the same few lines after every command.

- A separate executable makes the decisions.
- It checks a form of the program that is not your source.
- The report says which statements about `main` the verifier compared, and
  which it did not.
- Nothing proves that the checked form matches what you wrote.

To see why the system works this way, follow a project through
[System architecture](../architecture/system.md).

To prepare for the Fourier transform, go back to the Bell pair. Can
you get the same two outcomes while keeping both qubits in one
register? Next, [choose qubits in a register](registers.md).
