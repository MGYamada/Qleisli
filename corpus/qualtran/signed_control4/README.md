# Negative control on signed one-bit integers

Adapted from [`CLinearDepthGreaterThan`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/arithmetic/comparison.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

When control is zero, XOR the signed comparison a > b into target. Each one-bit two’s complement input encodes 0 or −1. All three input wires are preserved.

The [kernel](kernel.qli) orders wires as control, a, b, target, with the first wire
at weight one. The [driver](main.qli) prepares `0011` in that order
and measures all outputs in Z.

This instance specializes the classical action to QInt(1) and cv=0. It uses a coherent branch and excludes wider arithmetic and gate-count claims.

The [finite checks](../../authoring/finite-controls/README.md) compare
every basis column and both quadratures of each matrix entry.
[Paired fault](../../semantic_faults/signed_wrong_polarity/kernel.qli) — Enable the signed comparison on one instead of zero.
