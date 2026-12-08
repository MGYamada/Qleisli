# Shor 21 classical source expansion

[The first project](attempt-01/main.qli) attempts two-bit measurement decoding,
continued fractions, modular exponentiation and a GCD in a single finite
project. [The original arithmetic module](attempt-01/arithmetic.qli) handles
the full five-bit exponent and uses ordinary call expansion.

Run `qleisli check attempt-01 --format=json` with the candidate compiler and
matching native checker. The [observed response](attempt-01/check.json) comes
from the live compiler staged at
`744051fc530014b5b99267f446b4f9609d01000a`. It reaches the project-wide source
work limit while expanding word construction. The native check never starts for
the rejected project. The [candidate replay](check-current.json) hits the same
budget during expansion of the next arithmetic helper.

The worked exercise uses the existing finite profile in three successive
projects for [measurement](../../../../examples/shor21/phase/main.qli),
[period validation](../../../../examples/shor21/period/main.qli), and
[factor recovery](../../../../examples/shor21/factors/main.qli). The classical
stages pass the measured bits and the validated half-power explicitly.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
