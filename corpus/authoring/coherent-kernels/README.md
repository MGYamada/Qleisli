# Coherent kernels on two and three wires

How do we detect a wrong circuit when every computational input gives the
right Z probabilities? In the [teleportation circuit](../../quantum_katas/coherent_teleport3/kernel.qli),
interchanging the Z and X corrections changes the sign of the branch with
both controls set. The receiver still gets the right bit. An interference
test at input column 1 and output row 7 distinguishes the two circuits.

## Contracts and contrasting errors

The first axis has weight one. Each link gives the input, returned owners,
upstream symbol, limits and paired error. All ten examples reuse files
already pinned in the [manifest](../../manifest.json). The existing MIT
and Apache-2.0 terms and [notices](../../NOTICE) apply.

| Translation | Independent check | Deliberate change |
| --- | --- | --- |
| [Coherent teleportation](../../quantum_katas/coherent_teleport3/README.md) | Receiver bit and four signed coefficients | Reverse the corrections |
| [Alternating oracle](../../quantum_katas/alternating_oracle3/README.md) | Mark only query index 1 | Leave a complemented query bit |
| [Negated product](../../quantum_katas/negated_product3/README.md) | Parity of matches with (1, 0) | Drop the negation |
| [Eigenvalue bit](../../quantum_katas/eigenvalue_bit2/README.md) | X eigenvalue and returned eigenstate | Omit the final H |
| [Unswapped QFT](../../qualtran/qft_no_reverse3/README.md) | Fourier matrix with reversed row bits | Exchange high and low outputs |
| [Bell reflection](../../qualtran/reflection_bell2/README.md) | Identity minus twice the Bell projector | Use the opposite Bell sign |
| [Nonzero QROM](../../qualtran/qrom_nonzero3/README.md) | XOR a table word into either target value | Complement all words |
| [Classifier loader](../../pennylane_demos/classifier_loader2/README.md) | Branch rotations I and RY(π) | Reverse one rotation |
| [Crossed features](../../pennylane_demos/kernel_crossed2/README.md) | Tensor product of opposite X rotations | Forget the adjoint |
| [Vertex-cover triangle](../../pennylane_demos/vertex_triangle3/README.md) | Count uncovered edges and selected vertices | Use degree one for a triangle |

## Authoring and replay

The [session](session.json) records informed translations and initial source
hashes. [Attempt one](check-initial.json) passed with a tuple interface.
[Attempt two](check-registers-02.json) moved the queries and Fourier transform
to registers. The checker rejected an import of the private phase gradient.
[Attempt three](check-registers-03.json) used public QFT and structural
axis exchanges. The tuple adapters preserve the common probe interface.
Checker paths in the JSON transcripts replace the local directory with
`<checkout>`. No diagnostics were removed.

The [focused run](validation.json) exercised the final ten translations
and their paired faults using the ordinary CLI, the native checker and
the [corpus runner](../../../scripts/check_input_corpus.py). Each width
with dimension d uses d basis probes and 2d² interference probes. Four
two-wire cases and six three-wire cases give 960 probes. All ten mutants
passed source checking and failed the numerical comparison.

From the repository root with the matching native checker selected, replay
one pair with the following command.

```sh
python3 scripts/check_input_corpus.py target/debug/qleisli --exhaustive \
  --case quantum_katas/coherent_teleport3
```

The command also runs the standard rejection cases. The focused report
records only the ten pairs. Its tolerance is 1e-11. This is bounded numerical
evidence. It establishes no general source correspondence or guarantee.
No upstream framework was run.
