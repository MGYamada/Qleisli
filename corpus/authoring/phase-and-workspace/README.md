# Detecting errors in phase and workspace restoration

Which mistakes survive a test on the usual clean input? The 12 finite
examples below expose the whole operation, including the action on other
inputs. Each uses an existing [frozen source](../../POLICY.md). Follow an
example for its symbol, register order, fixed parameters and limits.

| Source | Example | Deliberate fault |
| --- | --- | --- |
| QuantumKatas | [A phase oracle with an exposed workspace](../../quantum_katas/kickback_workspace3/README.md) | [Leave the workspace inverted](../../semantic_faults/kickback_unrestored_work/kernel.qli) |
| QuantumKatas | [A signed two-wire change of basis](../../quantum_katas/alternate_decoder2/README.md) | [Drop the sign on row zero](../../semantic_faults/decoder_missing_output_sign/kernel.qli) |
| QuantumKatas | [Erasing the selector after loading four labels](../../quantum_katas/four_labels4/README.md) | [Erase only one selector bit](../../semantic_faults/labels_incomplete_erase/kernel.qli) |
| QuantumKatas | [Order of the three-party teleportation corrections](../../quantum_katas/three_party_correction4/README.md) | [Reverse X and Z corrections](../../semantic_faults/correction_reversed_order/kernel.qli) |
| Qualtran | [A mixed-polarity conjunction with a phase and cleanup](../../qualtran/multiand_quarter3/README.md) | [Use the wrong polarity](../../semantic_faults/multiand_wrong_polarity/kernel.qli) |
| Qualtran | [One enable for two lookup outputs](../../qualtran/controlled_qrom4/README.md) | [Ignore the enable on one output](../../semantic_faults/qrom_partial_enable/kernel.qli) |
| Qualtran | [A conditional Bell reflection with a relative quarter turn](../../qualtran/bell_phase_control3/README.md) | [Lose the active branch’s factor of *i*](../../semantic_faults/bell_control_missing_scalar/kernel.qli) |
| Qualtran | [An inverse Fourier transform under coherent control](../../qualtran/controlled_inverse_qft3/README.md) | [Use the forward transform](../../semantic_faults/fourier_wrong_direction/kernel.qli) |
| PennyLane Demos | [A 1:3 block encoding without rounded rotations](../../pennylane_demos/weighted_lcu4/README.md) | [Move the sign to a different address](../../semantic_faults/lcu_shifted_address/kernel.qli) |
| PennyLane Demos | [Reading a phase between two Fourier bins](../../pennylane_demos/off_grid_qpe3/README.md) | [Exchange the controlled powers](../../semantic_faults/qpe_swapped_exponents/kernel.qli) |
| PennyLane Demos | [Loading two branches before an entangling classifier layer](../../pennylane_demos/classifier_pipeline2/README.md) | [Keep S but drop the scalar of the Z rotation](../../semantic_faults/classifier_missing_scalar/kernel.qli) |
| PennyLane Demos | [The cost of a four-cycle as a coherent phase](../../pennylane_demos/maxcut_cycle_cost4/README.md) | [Omit the closing edge](../../semantic_faults/cycle_skipped_edge/kernel.qli) |

## Three ways to miss an error

- In the label loader, the inverse lookup clears both selector bits for
  zero input data. Starting the data at 1 instead leaves selector 2. The
  kernel returns the selector so that both behaviors can be checked.
- In the Bell reflection, the control is active on **zero**. The scalar
  *i* becomes a relative phase between the two control sectors. On the
  active branch, the transition from column 0 to row 6 has amplitude −*i*.
- In the weighted block encoding, moving the one Z term among four
  addresses keeps the selected block and every basis probability intact.
  For input 0 it changes the amplitude at row 15 from −1/4 to +1/4. The
  two selector wires are explicit outputs throughout.

## Reproduce the comparison

Use a release build with its matching native checker. From the repository
root, run the following command. A repeated case ID is checked once, in
manifest order. An unknown ID fails the run.

```sh
python3 scripts/check_input_corpus.py target/release/qleisli --exhaustive \
  --case quantum_katas/kickback_workspace3 \
  --case quantum_katas/alternate_decoder2 \
  --case quantum_katas/four_labels4 \
  --case quantum_katas/three_party_correction4 \
  --case qualtran/multiand_quarter3 \
  --case qualtran/controlled_qrom4 \
  --case qualtran/bell_phase_control3 \
  --case qualtran/controlled_inverse_qft3 \
  --case pennylane_demos/weighted_lcu4 \
  --case pennylane_demos/off_grid_qpe3 \
  --case pennylane_demos/classifier_pipeline2 \
  --case pennylane_demos/maxcut_cycle_cost4 \
  --report /tmp/phase-and-workspace.json
```

For dimension *d*, the [runner](../../../scripts/check_input_corpus.py)
compares *d* basis distributions and measures the real and imaginary
parts of every matrix entry using 2*d*² interference probes. The first
listed wire is the least significant bit. The [report](validation.json)
covers two two-wire, five three-wire and five four-wire examples, for
3,392 probes plus the shipped drivers. Each paired fault passed checking
and then disagreed with the reference on a sampled probe. Four separate
[rejection tests](../../negative/) also ran. The `--quick` profile includes
the label, Bell and block-encoding faults.

The references use independent formulas with numerical tolerance `1e-11`.
No upstream frameworks ran. The comparisons provide finite numerical
observations only. They confer no exact evidence or cleanup permission.

## Authoring record

This was an informed translation study. The [session](session.json)
preserves the sources before each check. The [first check](check-attempt-01.json)
accepted 11 projects. In the cycle cost kernel, `power` expected an
ordinary operation provider and rejected the primitive used for the
inverse eighth turn. Applying that inverse twice directly keeps the
required factor −*i*. The [second check](check-attempt-02.json) accepted all
12 projects. The diagnostic paths replace the checkout root with
`<checkout>`. These observations are specific to the recorded binaries.
