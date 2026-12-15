# Reflection about a Bell vector

Adapted from [`ReflectionUsingPrepare`](https://github.com/quantumlib/Qualtran/blob/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3/qualtran/bloqs/reflections/reflection_using_prepare.py) under Apache-2.0.
See the [policy](../../POLICY.md) and [notices](../../NOTICE).

Apply I − 2|Φ+⟩⟨Φ+| with Φ+ = (|00⟩ + |11⟩)/√2 and global factor +1. This exchanges 00 and 11 with negative coefficients and fixes 01 and 10.

The axes in order are `a, b`, starting at bit zero.
The [driver](main.qli) uses `(0, 0)` in that order and returns
all wires measured in Z. The [kernel](kernel.qli) retains every owner.

Two axes with a fixed Bell preparation. No outer control or extra workspace.

The [numerical oracle](../../../scripts/check_input_corpus.py) checks all
basis columns and both quadratures of every entry with `--exhaustive`.
[Paired fault](../../semantic_faults/bell_wrong_reflector/kernel.qli) — Reflect about the minus Bell vector, losing the signs of the exchanged columns.
