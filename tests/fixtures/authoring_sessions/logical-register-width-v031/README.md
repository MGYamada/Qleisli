# Logical register width

The [first declaration](baseline/main.qli) uses `Q<Bits<100>>` and returns
its input owner. The [recorded check](baseline/response.json) uses development
candidate `e9fc9f60` with its matched native checker. It returned `limit` during
finite type conversion. The same experiment passed at width 12 and returned the
same diagnostic at widths 13 and 64.

[The regression source](wide.qli) checks instantiated owners at widths 13 and
100, ordered owner repartition at width 64, and `prepend_bit` on a 100-bit
ordinary word. [The integration tests](../../../logical_register_width.rs)
check normal project compilation, structural QIRF import, axis order, alias
refusal, and capacity diagnostics before materializing oversized ports or words.
These tests use structural operations on explicit wires and cells.

The [first selected source](selected/main.qli) rotates an ordered owner by
moving its first axis to the last position. The baseline [Raw](selected/baseline/raw-13.json)
and [hierarchy](selected/baseline/hierarchy-13.json) checks both refused the
13-bit input in concrete type preparation. The selected regression checks the
original source at widths 8, 13 and 16, rejects aggregate live width 17, and
verifies the actual Raw output order and the checked hierarchy request.

The [rectangular equation regression](../../../pure_leaf.rs) checks a 64-by-1
native result with a phased first axis and rejects independent phase and axis
mutations. The baseline before #620 rejected the seven-bit exact boundary.
After Gate B, the dense profile also checks a 128-by-1 phased result. The Gate B
candidate refused the eight-bit rectangular boundary. After Gate C, the current
regression checks a 256-by-1 phased result within the standard 20,000,000-unit
allowance. The 40,000,000-unit allowance applies to qualifying square pure-leaf
requests. The wider structural tests use explicit wires and cells.

The local regression on the [Gate B main commit](https://github.com/MGYamada/Qleisli/commit/ca91aef7fe8b60d393cc4816e07b1ecd1d9d4ff5)
passed all 19 Rust cases across `logical_register_width`, `pure_leaf` and
`finite_matrix`. The separate finite replay passed 233 Lean cases, including
the eight-bit width refusal, with 222 Rust comparisons and 121 checks against
independent matrices.

The combined Gate C and canonical QFT candidate passed all three logical-width
tests, the 13 pure-leaf tests, and the exact stdlib Fourier comparison in both
coefficient paradigms on Rust's minimum supported toolchain. The native Raw
tests rejected a join producing a 256-bit port. The independent layout and
reshape checks covered the 16-bit structural limit and exercised only selected
labels above six bits.

The [terminal export regression](../../../interop.rs) passes the same sequence
of allocations and discards through fresh native Raw acceptance at widths 12
and 13. OpenQASM and QIR both emit width 12 and report their allocated-qubit
limit at width 13. The experiment uses only explicit wire owners.
