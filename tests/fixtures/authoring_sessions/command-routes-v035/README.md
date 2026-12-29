# Comparing the same source across commands

Each file is a separate project. Copy exactly one as `main.qli` beside
[the edition manifest](Qlirgo.toml). The runner generates one QLT assertion
and one Markdown example per source from the same probability reference.
Never put all the declarations in a single project.

The [initial refusals](before.json) record commands run before implementing
the comparison. Each entry records a source digest and the refusal text from
the JSON message or the command's diagnostic line. They are historical data.
The current comparison reads only the final sources and its fixed wrappers.

- The first [basis](first/basis.qli) and [control](first/ctrl.qli) checks
  sampled two outputs. The final [basis](basis.qli) keeps two independent
  reference bits to distinguish all four columns. The final [control](ctrl.qli)
  keeps the input control so that changing it cannot go unnoticed.
- [Direct](computed.qli) and [wrapped](wrapped.qli) phase oracles use the
  same predicate. The final Hadamard converts the relative sign into a
  deterministic bit. The initial default profiler refused both spellings.
- The [first eighth](first/phase3.qli) and [first sixteenth](first/phase4.qli)
  returned a bare `Bit`. Explicit hierarchy execution required one `Bits`
  value. Both final phase inputs return `Bits<1>` on every command.
- The [8-bit](word8.qli) and [9-bit](word9.qli) probes adapt
  [the reported correction](https://github.com/MGYamada/Qleisli/issues/1366#issuecomment-7896243700)
  by measuring a control. The earlier refusals identified the entry or
  register constructor. Each now also identifies the selecting `if`.
  [The seven-qubit probe](narrow7.qli) discards six qubits and returns
  only the corrected bit to distinguish temporary width from result width.
- The unreachable-control pair adds only a helper to [the original](plain.qli).
  [The helper](unused.qli) acts on a register, and never runs on this input.
- [Named arms](qif-named.qli) reproduce [#1479](https://github.com/MGYamada/Qleisli/issues/1479).
  The original `run --entry=main::main --module=main=main.qli --ir-profile=auto`
  refused at `main.qli:3:18` with `sized preparation profile: unsupported runtime expression`.
  [One block](qif-block.qli) and [matching](qmatch.qli) gave the same two
  equiprobable results as project execution, `01` and `10`. The zero arm
  flips the target, while the one arm leaves its zero input unchanged.
- [Clean scratch](clean.qli) cancels the two scratch toggles before
  flipping the data bit. The recorded result is one. All four new inputs
  compare the closed measuring entry, including the QCP unitary exclusion.

See [the Book](../../../../docs/src/reference/command-support.md) for the
tested profiles and [CI instructions](../../../../.github/ci/README.md#command-support)
for the executable comparison.
