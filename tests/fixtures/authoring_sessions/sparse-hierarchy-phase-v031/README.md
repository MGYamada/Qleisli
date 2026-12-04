# Sparse hierarchy phase baseline

The first one-qubit source requests a phase with denominator exponent 4096.
The explicit R∞ check returned the concrete elaboration limit before the
native checker could admit the coefficient. The session retains the exact
first source, manifest and original diagnostic.

Rechecking the unchanged source with the new implementation admits it under
R∞ and reports a coefficient-domain refusal under R₃. The legacy profile
continues to report its original source limit. The numeric execution report
shows the rounded basis vector. Exact admission compares the original phase
coordinates before numeric interpretation, which uses machine floating-point
amplitudes.
