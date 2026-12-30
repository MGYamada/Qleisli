# An independent reference under control (#633)

This was an informed first attempt, after reading the operation, access and
Meaning rules and the stage 5 fixtures. The [first project](attempt-01/main.qli)
keeps the reference and supplied function distinct. The control starts in a
superposition. A phase that is global on the target becomes relative on the
control. The [CLI result](run-01.json) is an observation of that interference.
The exact checker never consumes those probabilities.

The [session](session.json) identifies the unmodified v0.3.5 CLI and kernel
used for the run. To capture native inputs, I repeated that run with a
pass-through stdin recorder in front of the same kernel. Buffering until
EOF blocked on the request stream. Forwarding the bytes with `tee` preserved
the protocol. [caller.qlv3.hex](caller.qlv3.hex) is the caller payload from
that stream. [project.qirf](project.qirf) is its original source-bearing
body, including the exact final byte. The Lean tests rebuild the outer QLR1
header for the tested version.

The counterexamples in `lean-kernel/Tests.lean` edit the retained request
and original sources together, or change one piece of evidence or one
operation in isolation. The reference-only edit leaves the emitted controlled
call in place. Its stage 5 success is a precondition of the negative test.
