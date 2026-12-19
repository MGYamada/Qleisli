# A phase in a register loop (#1284)

This informed replay uses the phase module from
[#1284](https://github.com/MGYamada/Qleisli/issues/1284) and the stages
from the [book example](../book-qft-v032/README.md). It follows
[the initial discard control](../phase-discard-v033/README.md).
The entry now measures the register. `$STUDY` denotes this study's root.

On the baseline, three bits run. At four bits, both project commands
refer to the generic phase expression. The exponent is 4 on the failing
iteration. The selected hierarchy route rejects the measured entry's
`ctrl` access. The public pure entry produces amplitudes with `--basis=5`.
The direct example has no control access and needs no control guidance.

The observations come from the CLI with the native checker. They do
not establish a proof of the Fourier implementation.
