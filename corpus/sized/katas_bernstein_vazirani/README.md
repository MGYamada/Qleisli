# Sized Bernstein–Vazirani and parity

The query stays one `Q<Bits<n>>` owner across the coherent calls. The
observing entry prepares the query at zero and consumes it to return one
ordinary `Bits<n>` value. Coordinate zero is the first result bit and has
weight one in the basis ordinal.

## Contracts

Let `m` have ones at coordinates `first <= k < end` and zeros elsewhere.
The static parameters satisfy `0 <= first <= end <= n`. Write
`p(x) = popcount(x & m) mod 2`.

| Entry | Effect and contract |
| --- | --- |
| [`oracle::parity_into`](oracle.qli) | Unitary. Maps `(x, y)` to `(x, y xor p(x))` with coefficient +1. Returns the query and answer owners in that order, including for either initial answer bit and a zero-width query. |
| [`oracle::parity_phase`](oracle.qli) | Unitary. Multiplies query label `x` by `(-1)^p(x)` and returns the query owner. |
| [`query::recover`](query.qli) | Unitary. Applies Hadamards before and after `parity_phase`. Maps any input label `x` to `x xor m` with coefficient +1. |
| [`experiment::bernstein_vazirani`](experiment.qli) | Observe. Returns the mask in increasing coordinate order with probability one. Each measurement consumes its bit, and the base case explicitly consumes the remaining zero-width owner. |

The coherent contracts extend linearly and act as identity on external
references. The answer state `|->` is an eigenstate of X with eigenvalue −1,
so the phase version implements the oracle's action on the query under that
answer preparation. The phase circuit uses no answer register or scratch.
The direct XOR version retains both owners. The translation covers interval
masks, including the full parity mask and the empty mask. The width-zero case
tests the local ownership boundary.

## Reproduce

From the repository root, with `QLEISLI_KERNEL` set to the built and audited
native checker:

```sh
qleisli sample --entry=experiment::bernstein_vazirani \
  --module=oracle=corpus/sized/katas_bernstein_vazirani/oracle.qli \
  --module=query=corpus/sized/katas_bernstein_vazirani/query.qli \
  --module=experiment=corpus/sized/katas_bernstein_vazirani/experiment.qli \
  --nat=n=3 --nat=first=1 --nat=end=3 --shots=4 --seed=0 --format=json
cargo test --test sized_source sized_bernstein_vazirani
```

The sample yields ordinal 6 (coordinates `[0,1,1]`) on every shot. The
tests compare complete complex reference-tagged columns at widths 0–3,
including the sign of each phase-oracle column and both initial answer bits.
They also compare every readout branch at widths 1–3. The CLI regression
samples the outcomes, checks both invalid interval directions, and checks
width eight structurally with one active coordinate.
Width zero uses the Raw route for the empty observed result. The current
selected profile rejects single owners wider than eight bits. The
[authoring record](../../../tests/fixtures/authoring_sessions/bits-corpus-v031/session.json)
retains the first sources, outputs and capacity diagnostics. The tests provide
bounded finite validation of the translation.

## Provenance

MIT translations of `Oracle_ProductFunction_Reference`,
`Oracle_OddNumberOfOnes_Reference`, `DJ_StatePrep_Reference` and
`BV_Algorithm_Reference` from QuantumKatas commit
`1a4740ff70ceffebde73d1434b2dedbe27643300`. The
[frozen original](../../upstream/quantum_katas/DeutschJozsaAlgorithm__ReferenceImplementation.qs)
and [MIT license](../../upstream/quantum_katas/LICENSE) retain Microsoft's
notice. The [manifest](../../manifest.json) binds the source and translation
hashes. The existing [finite translation](../../quantum_katas/bernstein_vazirani/README.md)
is a separate fixed-mask case.
