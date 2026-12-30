# Bounded QLT, QCP and QDB development examples

The [original project](first-source/main.qli) and [cost tests](first-source/tests/cost.qlt)
were written before the implementation. [The baseline](baseline.json) records
their hashes, the matching checker and the actual commands on Qleisli
`4e041ac46989bc852bf1c089b964490ac677ab0b`. The source passed. The test runner
required a reference import, the documentation and line flags were unavailable,
and logical profiling counted one control. The original debugger left `negate`
inconclusive and rejected the output permutation in `crossed`.

Build the development CLI and select the matching native checker with
`QLEISLI_KERNEL`. From the repository root run

```sh
project=tests/fixtures/authoring_sessions/analysis-v036/first-source
cargo build --locked --bin qleisli
target/debug/qleisli test "$project"
target/debug/qleisli test "$project" --doc
target/debug/qleisli profile "$project" --entry=main::distant --target=clifford-t-line --format=json
target/debug/qleisli debug "$project" --entry=main::negate --claim=I --exact
python3 -I -B tests/analysis_cli/v036.py target/debug/qleisli
```

## Shared observations

QLT runs eight cost assertions, including four parameter values from zero
through three. The two calls to `echo` store two primitive operations and
execute four. Each cost case has the same checked subject and profile as
the corresponding QCP command. The documentation example is a separate
case at `main.qli:12:9`. The original bounded
[reference test](../../qlt_design/first-source/tests/reference.qlt)
also passes at dimensions two, four and eight. It checks the DFT reference
alone. Its historical project contains retired syntax, so the test harness
copies the example and the original identity doctest into a current project.

| Model for `distant` | Gates | Two-qubit gates | Exchanges | Depth | T count | Peak live | Output sites |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Fully connected | 4 | 1 | 0 | 3 | 1 | 3 | 0, 1, 2 |
| Bidirectional line | 7 | 4 | 1 | 6 | 1 | 3 | 1, 0, 2 |

On the line, H on site zero is followed by CNOTs 0→1, 1→0 and 0→1.
At layer five the original CNOT now acts on 1→2 and H acts on site zero.
T on site two finishes at layer six. All three qubits are live throughout.
Synthesis and routing allocate zero additional qubits. Lowering the test
budget to three two-qubit gates in a copy fails exactly one assertion.
The [executable checks](../../../analysis_cli/v036.py) also replay a
four-wire circuit on all 16 inputs and exercise aggregate work limits.

## Ordered equations

The saved reports below come from a development build with package version
0.3.5, the [pinned proof environment](../../../../qdb/macos-arm64.json) and
the original project. Initial and replayed command output matched byte
for byte. The files here retain one final LF. They record local development
observations. The compiler acceptance
boundary and constitutional guarantees are unchanged.

| Claim against I | Host comparison | Lean conclusion |
| --- | --- | --- |
| [negate](lean/negate.json) | Global minus sign, row 0 column 0 | The two entries are −1 and 1 and differ |
| [echo](lean/echo.json) | Equal | H followed by H equals identity |
| [crossed](lean/crossed.json) | Exchanged outputs, row 1 column 1 | The two entries are 0 and 1 and differ |
| [ordered](lean/ordered.json) | Equal | The ordered two-wire implementation equals identity |

Supply the directory of a matching, provisioned QPTL checkout for the
[offline proof run](../../../../qdb/EXPERIMENT.md#ordered-replay).

```sh
python3 -I -B tests/analysis_cli/v036.py target/debug/qleisli --qptl="$QPTL"
target/debug/qleisli debug "$project" --entry=main::negate --claim=I --exact \
  --qptl="$QPTL" --replay=tests/fixtures/authoring_sessions/analysis-v036/lean/negate.json
```

The first command checks new reports and replays them. The second also
requires the identities in the saved report to match. Source edits, a
different compiler release, a changed worker or a different proof environment
can invalidate the saved replay. Reading the JSON alone grants no assurance.
The [artifact regression](../../../analysis_cli/v036.rs) separately selects
native-checked IR and request bytes, omits the source map and rejects
substitution of a different circuit.
