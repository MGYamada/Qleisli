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

## Equation review

The [source equations](../../../../lean-kernel/QleisliKernel/Semantics/SourceMeaning.lean)
assume identity encoding, a Bit target for H, and a Bit or Unit target
for identity and the eighth turn. A selector occupies the low axis.
On basis index `2t + b`, selection retains `b` and applies arm `b` to `t`.
H on arm zero therefore mixes rows 0 and 2. CNOT exchanges indices 1 and 3.
The adjoint on Unit is the scalar `(1 − i)/√2`. Control of the forward
operation gives `diag(1, (1 + i)/√2)`, even though Unit has no axes.

The [tests](../../../../lean-kernel/Tests.lean) compare these four full
matrices to literal entries, independently of native reconstruction.
Changing control polarity, exchanging axes or erasing the Unit phase can
leave a valid unitary. Each change violates the corresponding source
equation. This records the bounded equation check for specification review.
General source preservation and production adoption remain open.
