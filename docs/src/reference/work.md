# Entry checks and work limits

## Checking the budget

Add `--work` to a source command to see how much of each allowance it
used. A check measures specialization and verification without running
the circuit. Use the same entry, static arguments, coefficient domain
and IR profile as the intended run.

```sh
qleisli check . --entry-only --work
qleisli check --entry=main::rounds --module=main=main.qli --nat=r=3 --ir-profile=raw --work
```

Project `check`, `run`, `sample`, `emit-ir`, named `check`, `run`,
`sample`, `emit-proposal`, QLT and QCP accept the option. Human reports
go to standard error. With `--format=json` the command adds a top-level
`work` object to its usual envelope. The command keeps its original
limits, result and exit status. A proposal undergoes only the
checks defined for proposals.

| Selection | Concrete work covered |
| --- | --- |
| `qleisli check .` | All applicable concrete roots in the project, with their shared allowances. A library can omit `main`. |
| `qleisli check . --entry-only` | The project entry `main::main` and its dependencies. A missing entry is an error. Project execution and IR emission use this selection too. |
| `--entry=MODULE::FUNCTION` | One named specialization. The module map supplies the source. A named entry can be open and need no `main`. |
| QLT and QCP | The entry of each assertion or the profiled specialization. |

All these routes keep the common source checks on the complete input.
Every import must resolve, even if unused. Type, ownership, original-source
evidence, source size and other project-wide failures can stop the command.
Concrete selection
follows resolved calls, type definitions, static arguments, operations
and evidence providers, including obligations in branches the simulator
might skip. Adding a valid unused helper leaves a selected
entry's expansion and exact work unchanged. It can change project-wide work and
source identities. Run `qleisli check .` to check the other roots.

## Repeating a check

Save this reduced X check as `main.qli`. It touches data positions 1 and 2
of a three-qubit register. Each round prepares a fresh meter, applies two
controlled X gates, measures the meter in the X basis and updates a parity
bit. The number of data qubits stays fixed.

```qli
use std::gate::cnot;
observe fn x2(data: Q<Bits<3>>) -> (Q<Bits<3>>, Bit) {
    let q = put_bit[4, 3](h(init0()), data);
    cnot(ctrl q[3], excl q[1]);
    cnot(ctrl q[3], excl q[2]);
    let (meter, data) = take_bit[4, 3](q);
    (data, measure_z(h(meter)))
}
pub observe fn rounds[const r: Nat](input: Q<Bits<3>>) -> (Q<Bits<3>>, Bit) {
    qfor static k in 0..r carry (data, tally) = (input, 0) {
        let (data, check) = x2(data);
        yield (data, tally xor check);
    }
}
```

Run the named check above with `r=1`, `r=2` and `r=3`. The Raw lowering
counter measures value cells as the circuit expands.

| Rounds | `raw_lowering` used | Balance out of 100,000 |
| ---: | ---: | ---: |
| 1 | 490 | 99,510 |
| 2 | 970 | 99,030 |
| 3 | 1,450 | 98,550 |

The fold also has a limit of 1,024 iterations. For `r=1025` the checker
requests all 1,025 iterations before starting the loop. The report shows a charge of zero,
a balance of 1,024 and a request for 1,025. Smaller counts can reach
a different limit first. Measure each proposed change with the
intended command.

## Reading the counters

`work.entries` lists each selection with its route, profile, scope and
completion status. QLT adds the file, assertion number and test name.
`work.shared` lists project and suite counters once. Each row names its
unit, `used`, `limit`, `remaining` and `next_requested`. A refusal records
the last successful total, the next charge and its source owner
(`requested_by`) when available. A null
request means there is no known next charge. `partial` rows show how far
checking got before a failure. Omitted rows have no observation.
`execution: "unavailable_before_execution"` means no simulator steps were
observed. These observations give no proof of a program's resource bound.

- `source_expansion` measures the producer's source work or retained cells.
  `selected_calls`, `fold_iterations`, `source_steps`, `basis_evaluation`
  and `basis_row` show the corresponding specialization limits. Within
  an entry, identify a counter by its name, unit and limit. For example,
  QCP can elaborate a reversible `basis` table and then check its finite
  implementation. The two `source_expansion` rows measure retained cells
  and work units separately. The single `selected_calls` row reports the
  peak across the two independent passes. A typed
  root can continue under a larger `source_with_evidence` ceiling after
  its own producer check. Those readings share the same running total.
- `exact_work` records debits to the enclosing exact budget. `native_exact`
  shows the largest individual native request, or the failed request.
  `requests` counts measured replies and `request_total` sums their reported
  charges. The native contributors show each function's share of
  `request_total`. On both the named and project routes the function
  containing `apply_contract` owns the comparison request and its debit.
  The provider owns its own checks. The enclosing budget includes
  native charges where required.
  Keep these rows separate. A wide pure-leaf check can also hit a nested
  root ceiling whose subtotal is unavailable.

  A record or enum constructed only inside a helper can select the typed
  ordinary check for its caller, even if the helper returns a single `Bit`.
  The exact check can grow exponentially with the number of live qubits,
  including unrelated ones. For example, when a helper wraps one measured bit in a record,
  each additional live qubit roughly quadruples the peak charge before
  the request hits its limit. On that refusal the diagnostic names the
  nominal type and counts live qubits at its first encountered source site.
  This is a local count, independent of the peak reported for the request.
- `source_judgment` and `retained_scope` cover the supplied source.
  The producer charges full comparisons of nominal origins to
  `source_snapshot` and `source_snapshot_with_evidence`. Cloning a selected
  operation charges the entry for its type tree and matrix.
  `source_identity` covers original source storage, evidence serialization
  and byte comparisons on selected routes. Each applicable native request
  has a separate `native_source` ceiling of 20,000,000 work units.
  One pure engineering comparison shares that ceiling across both graphs.
  One tensor comparison shares it across all six graphs. Repeated references
  to the same source count each time.
- Serialized evidence can include a complete original file. The project
  rows include `contract_sources`, `contract_source_bytes`,
  `contract_artifacts`, `meaning_target`, `meaning_contract`, `meaning_providers`,
  `hierarchy_proposal` and `hierarchy_transport`. For example, an unused
  function can increase the 100,000-byte aggregate artifact cost of
  `apply_contract`. The hierarchy transport row shows the largest of the
  serialized proposal, comparison and precursor. Independent checks show
  the peak or the refused charge.
- `contract_obligations` counts original function equalities.
  The Raw and hierarchy counters measure lowering, replay or structural
  checks in the units shown. A `per_pass` row reports the most expensive
  pass or the refused pass, including its own contributors.
  `qcp_logical`, `target_expansion`, per-definition gate and repetition limits, and
  `qlt_comparison` report applicable analysis limits. `simulation` counts
  steps executed. Project sampling shows the aggregate and the peak step
  count for an individual shot. Per-row basis work also reports a peak.

Where a charge has a source owner, the report lists up to five largest
contributors with function, module, line, column, charged amount and
visits. Repeated expansions of the same helper contribute to one row.
Setup costs and independent checker internals may have no source owner.
For a project check, `roots` lists the concrete bodies in check order.
Each `source_used` and `exact_used` subtotal includes nested calls during
that body. All bodies draw on the same enclosing allowances. Setup and
subsequent obligation checks also count towards those allowances.

For a unitary entry, try `qleisli profile . --entry=main::apply --work`
and add `--lifetimes` to inspect the Raw workspace route separately.
A circuit with a measurement such as `rounds` can pass its source check
and fall outside the straight-line unitary profile.

## One assertion and the shared QLT limit

Use `qleisli test . --work --format=json` for a suite. A
`probabilities` assertion reserves 1,000,000 simulator steps before it
runs. Suppose its `simulation` row shows six steps. That assertion has
999,994 steps left inside its reservation. The suite has 9,000,000 of
10,000,000 steps left in `suite_reservations` after the first reservation.
The separate `suite_assertions` counter limits the suite to 256 assertions
across all files, including exact comparisons.
The suite never refunds unused steps. Its eleventh such assertion is
refused before simulation even if each earlier circuit took just six
steps. Split the assertions across runs to stay within the shared cap.
