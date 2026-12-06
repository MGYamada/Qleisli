# Sampling work and run-limit diagnostics

The [Bell source](attempt-01/bell/main.qli) comes from the quickstart in
the repository README. The v0.3.0 baseline [completed 526,315 shots](before-bell-ok.json)
and [refused 526,316 shots](before-bell-limit.json) with the same seed. The
observation retains counts for the successful output and the actual message for
the refusal. The refusal printed the 15-step remainder and emitted no samples.

The [run-limit source](attempt-01/dimension/main.qli) keeps 17 qubits live and
releases each owner. The [baseline diagnostic](before-dimension-limit.json)
reported the 16-qubit limit without the source path and code prefix.

The [session manifest](session.json) binds the exact sources and observed
commands. The command records are inert.
