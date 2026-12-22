# An affine record in a classical helper

This [informed study](session.json) for [#1373](https://github.com/MGYamada/Qleisli/issues/1373)
uses the ordinary declaration syntax from the issue and the prelude-free
entry shape from the [structural lowering study](../structural-lowering-v034/README.md).
The [first project](attempt-01/main.qli) prepares zero and measures it.
The measured bit can initialize two distinct tickets. Passing the first
ticket to `keep` moves it. Reading the second ticket should return zero.

The [counterexample](counterexample/main.qli) changes a single identifier.
It reads the first ticket after passing it by value. The source must fail
with `ownership` even though inlining the helper would yield the same bit.
This is a deliberate control outside the repair sequence. Neither a run
nor a checked output artifact proves source preservation.

On the v0.3.4 baseline, project `run` returned zero for both sources.
The first two named checks of each source supplied a positional project
root and `--entry` together. The retained `usage` errors cover command
syntax only. Supplying `--module=main=.../main.qli` instead let the
baseline named checker accept both sources.

With the new ownership check, project `run` still returns zero for the
first source and named `check` accepts it. Both commands reject the
counterexample with `ownership` at line 9, column 13 and identify the
move at line 9, column 10. The observations used an unpinned local
native checker. The comparison covers these two inputs only.
