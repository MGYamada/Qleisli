# Explicit coefficients for a hierarchy instrument

The first source uses Hadamard, a sixteenth-turn phase, Hadamard and
measurement. The first result uses `Bit`; the selected instrument profile
requires a packed `Bits` result. The second source packs the measured bit
into `Bits<1>` while retaining the same quantum circuit. Its default run
returns two complex branch amplitudes. Both explicit coefficient selections
refuse this supported shape before native checking.

The phase should be admitted under R∞ and refused under R₃. Compare the
exact checked request and full branch amplitudes for the R∞ result.
