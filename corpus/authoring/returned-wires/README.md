# Register outputs and phase-sensitive checks

In the [half adder](../../qualtran/half_adder4/kernel.qli), two set inputs
write the word 2 into a zero target. The [driver](../../qualtran/half_adder4/main.qli)
returns the two input bits and `Bits<2>`. The printed result is `1101`.
The sum field `01` has value 2 because the first wire carries weight one.
The same circuit on an initial word 3 returns word 1. Checking only zero
targets would miss errors in the handling of an existing word.

## Nine finite translations

Every link gives the pinned source and symbol, parameters, constraints and
paired fault. The translations reuse the [reviewed originals](../../manifest.json)
and the [existing notices](../../NOTICE). QuantumKatas adaptations retain
the MIT license. Qualtran and PennyLane adaptations retain Apache-2.0.

| Case | Register boundary | Distinguishing check |
| --- | --- | --- |
| [Majority into an arbitrary answer bit](../../quantum_katas/majority4/README.md) | Three query bits and a separate answer | At least two votes |
| [Parity with a prefix exception](../../quantum_katas/prefix_parity3/README.md) | Parity over n ≥ 2 with a fixed two-bit prefix | Prefix order |
| [Decoding four signed superpositions](../../quantum_katas/signed_decoder2/README.md) | Two-bit label | Signs of the four decoder rows |
| [Out-of-place sum with carry](../../qualtran/half_adder4/README.md) | Two-bit sum with separate addends | Both target bits initially set |
| [Controlled reflection about the positive Y eigenstate](../../qualtran/controlled_y_reflection2/README.md) | Separate control and target | Relative sign on the active branch |
| [Two-bit word lookup](../../qualtran/qrom_word3/README.md) | Two-bit word with a separate address | Nonzero previous word |
| [A classifier layer with a complex relative phase](../../pennylane_demos/classifier_rot2/README.md) | Two-wire layer | Half-angle scalar |
| [Block encoding with two Pauli products](../../pennylane_demos/lcu_pauli_pair3/README.md) | Two system wires with a shared n-wire flip | Selector-zero and selector-one blocks |
| [Two rounds of a one-edge MaxCut circuit](../../pennylane_demos/maxcut_two_rounds2/README.md) | Shared n-wire layer at n = 2 | Two rounds versus one |

The interference harness supplies a left-associated tuple of individual
wires. Eight adapters pack their logical registers with `put_bit`, call
the register operation and unpack with `take_bit`. Each consumes the
remaining zero-width owner. Their drivers reconstruct the measured
`Bits` using `prepend_bit` from high to low. The controlled reflection
keeps its two distinct one-bit roles. The finite checks use the indicated
widths only, including the two-vertex graph and two-bit prefix query.

### Register inventory at this checkpoint

Count one finite project per active manifest case. Include registers
constructed inside the kernel even if the tuple adapter hides the type.
Exclude saved attempts, faulty copies, negative cases and internal
implementations of library calls.

| Source | Width parameter in a quantum register operation | Only fixed quantum register types | Inferred address register | Total | Of these, returning classical registers |
| --- | ---: | ---: | ---: | ---: | ---: |
| QuantumKatas | 1 | 4 | 0 | 5 | 3 |
| Qualtran | 1 | 3 | 1 | 5 | 2 |
| PennyLane Demos | 2 | 1 | 0 | 3 | 3 |
| Total | 4 | 8 | 1 | 13 | 8 |

The four parameterized bodies are the prefix oracle, the
[unswapped Fourier transform](../../qualtran/qft_no_reverse3/kernel.qli),
the Pauli flip in the encoder, and the MaxCut layer. The inferred address
is in [QROM with qmatch](../../qualtran/qrom2_qmatch/kernel.qli).
The separate [sized experiments](../../sized/README.md) comprise 15 translated
source files and three local composition files. Those files have their own
execution path and do not increase the finite inventory.

## Authoring and execution

The [session record](session.json) preserves four complete attempts.
[First](check-attempt-01.json), the tuple interfaces passed. The
[register conversion](check-attempt-02.json) exposed one parse error.
A `qif` arm expects a name, so `flip[2]` in the arm was rejected.
The [third check](check-attempt-03.json) uses the named specialization
`flip_pair` to call the same generic function on two wires. Local checkout
prefixes in the transcripts are represented by `<checkout>`.
The [final check](check-attempt-04.json) removes an unused Sdg import
from the controlled reflection after a separate qlilint pass.

The [focused report](validation.json) covers all nine shipped drivers,
every basis column and both real and imaginary parts of every matrix entry.
Four two-wire cases, three three-wire cases and two four-wire cases give
1,608 probes. All nine deliberately altered circuits pass ordinary checking
and fail comparison with the independent oracle. The [runner](../../../scripts/check_input_corpus.py)
uses tolerance `1e-11`. These are finite numerical observations. No upstream
framework was executed and no general equivalence proof is claimed.

Replay one case and its paired fault with a matching native checker selected.

```sh
python3 scripts/check_input_corpus.py target/debug/qleisli --exhaustive \
  --case qualtran/half_adder4
```

This command also runs the standard rejection cases, which are outside
the focused report.
