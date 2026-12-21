# Two-bond QLT replay

This is a reproduction of [#1334](https://github.com/MGYamada/Qleisli/issues/1334)
with the supplied source and compact control. It uses edition 2026 and
the native checker. Run `cargo test --locked --test analysis_cli repeated_gate_transport`
with `QLEISLI_KERNEL` set. The test first runs each unchanged `main.qli`
with `transport.qlt`, then checks a reversed probability reference.
The leftmost returned bit has weight one, so the probabilities at indices
1, 2 and 4 must be 1/2, 1/4 and 1/4.

## Work observation

To measure the selected producer, record `compiler.work` and the change in
`compiler.exact_work.remaining()` immediately after `lower_instance_function`
in `src/frontend/compile/selected.rs`, before the separate dormant passes.
For a refusal use the same counters at the first failed `charge_at`.
These are bounded observations, independent of the subsequent floating-point
simulation and the exact checks in `exact.qlt`.

| Source | Selected expansion used | Exact budget consumed so far | Outcome |
| --- | ---: | ---: | --- |
| Standard gates at e2240a930 | 99,176 | 6,357,739 | Refused the next 2,793 units |
| Compact at e2240a930 | 14,723 | 138,887 | Passed |
| Standard gates with reuse | 57,251 | 8,103,424 | Passed |
| Compact with reuse | 14,723 | 138,887 | Passed |

Before the refusal, 16 completed runtime source copies at 2,793 units each
cost 44,688 units. The next copy was for `std::gate::x`. Grouping completed
charges by the current declaration gives 53,639 for `x`, 19,140 for `s`
and 9,118 for `cnot`. Those totals include the copies. The optimized run
copies those gate source rows five times. Each reuse still issues a fresh
native check, including the actual ordered graph, phase and typed request.
The exact-work figure for the initial refusal covers only a prefix.
Neither ceiling changed.

## Independent controls

Append `checks.qli` to each source and use `exact.qlt`. The exchange followed
by its adjoint must be exactly the identity. Applying a quarter turn on
both sites gives a distinct phase for each total charge 0, 1 and 2.
Its commutator with exchange must also be the identity. Adding a bit flip
on the first output keeps the echo but changes the first commutator
coefficient from 1 to i. This is a regression experiment with small inputs.
It makes no claim of general source preservation or a cost theorem.
