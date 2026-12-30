# Three-source QLI input corpus

The [phase and workspace study](authoring/phase-and-workspace/README.md)
adds twelve kernels. Try the [weighted block encoding](pennylane_demos/weighted_lcu4/README.md)
to see an error that preserves the selected block and every basis
probability, or the [label loader](quantum_katas/four_labels4/README.md)
to see when the selector returns to zero.

The [six finite control kernels](authoring/finite-controls/README.md) exercise
state preparation, phase oracles, comparison flags and controlled rotations.
Try the [double excitation](pennylane_demos/vqe_half_excitation4/README.md).
Reversing its angle preserves every basis measurement probability while
changing the sign of two off-diagonal matrix entries.

The [register output study](authoring/returned-wires/README.md) adds nine
finite kernels. Eight exercise quantum registers and classical readout.
Try the [half adder](qualtran/half_adder4/README.md) for low-bit-first sums,
the [prefix oracle](quantum_katas/prefix_parity3/README.md) for a static fold,
or the [two-term block encoding](pennylane_demos/lcu_pauli_pair3/README.md)
for phase-sensitive selection. The [register inventory](authoring/returned-wires/README.md#register-inventory-at-this-checkpoint)
separates finite examples from shared sized sources.

The [coherent kernel study](authoring/coherent-kernels/README.md) adds ten
two- and three-wire translations. Try the [measurement-free teleportation
circuit](quantum_katas/coherent_teleport3/README.md), the [unswapped
Fourier transform](qualtran/qft_no_reverse3/README.md), or the [crossed
feature map](pennylane_demos/kernel_crossed2/README.md). Their paired
faults change amplitudes while preserving the ordinary Z probabilities.

The [shared sized experiments](sized/README.md) now compile and independently
inspect Xor, GHZ and QFT source at all selected widths. QFT includes an imported
adjoint client and shared calls. They reuse existing pinned
inputs and have a separate development execution path. The finite CLI cases
below use the production frontend. Bounded source specialization uses the
ordinary commands with explicit `--entry`/`--module` bindings. Its earlier
source/CLI slice and measured QPE are recorded in the
[current checkpoint](../tests/fixtures/authoring_sessions/measured-qpe-v021/checkpoint.md);
general correspondence and full-profile migration remain open.
The [coherent QPE continuation](sized/qualtran_qpe/README.md) now passes its
small selected configurations with static operation providers and full-state
diagnostics. Further maximum-size checks are deferred by the 2026-09-30 user
decision. Initialization, readout and `CBits` now have a separately checked
bounded measured-source slice; accepted sizes and remaining gates are explicit
in that checkpoint.
The [shared AddK/Equals continuation](sized/qualtran_arithmetic/README.md) now
passes widths 0–3, using coherent recursive controls and shared XOR/complement
to restore input registers. Its independent arithmetic oracles cover all small
basis inputs and reference columns, including incorrect carry and restoration.
These experiments do not add to the finite production CLI translation count.
The [local order/amplitude integration clients](../tests/fixtures/sized_clients/README.md)
now reuse the same coherent QPE at small sizes, with explicit operation
forwarding and independent phase/reference formulas. They are local verification
material under the existing policy, not a fourth external corpus. Their
measured clients now have bounded source/CLI integration; general correspondence
and wider production integration remain open.

The [rotated measurement](quantum_katas/measure_rotated1/README.md) and
[unambiguous zero/plus discrimination](quantum_katas/unambiguous_zero_plus/README.md)
extend the observing corpus. Their oracles use Pauli expectations to check
the promised inputs and other states with the same measurement circuits.
The [fault calibration](authoring/v031-measurements/fault-calibration.json)
records two type-correct changes that pass the shipped `|+⟩` entry and fail
the `|0⟩` probes.

The nine 0.2.9 additions cover the full minus-state extension, signed phase,
uniform preparation, three-bit decrement, a zero predicate, nonzero-label
reflection, signed rotations and QAOA path/edge sublayers. The
[session](authoring/v029-small/README.md) preserves nine accepted first sources,
independent complex comparisons and nine calibrated semantic faults. All use
one to three data qubits and the existing frozen inputs and licenses.

The nine 0.2.8 additions cover two-bitstring and even-parity preparation,
retained-ancilla W preparation, controlled increment, equality with input
restoration, zero reflection, signed rotations and a shared-edge QAOA layer.
The [session](authoring/v028-small/README.md) preserves nine accepted first
sources (zero repairs), complete complex comparisons and nine semantic faults.
All new kernels use one to three data qubits; upstream pins remain unchanged.

The nine 0.2.7 additions cover controlled H, selected-bit/even-label preparation,
constant arithmetic/comparison/XOR, half-turn RX/ZZ phases and one QAOA edge layer.
The [session](authoring/v027-small/README.md) retains first sources, the actual
qif parse repair, 798 full-entry probes and nine paired semantic faults. All new
kernels use one to three data qubits and the same frozen upstream inputs.

The six 0.2.6 additions cover phased uniform/graph preparation, signed and
negative-controlled reflections, half-turn Y composition and negative-angle ZZ.
The [session](authoring/v026-small/README.md) retains four accepted first sources,
two real count-order parse failures, complete repairs and 164 new full-entry
probes with six paired semantic faults. All new kernels use one or two data
qubits. Earlier sessions and source records remain intact.

The [adopted policy](POLICY.md) permits only QuantumKatas, Qualtran Bloqs and
PennyLane Demos. [Manifest](manifest.json) pins commits, original paths/hashes,
symbols, contracts, specializations and exclusions. New cases reuse reviewed
frozen files; upstream pins and earlier source/validation records remain intact.

The [0.2.3 review migration](../tests/fixtures/review_v023/README.md) replaces
phase/identity workarounds in ten active kernels with the 0.2.4 sealed aliases.
Current authoring guidance uses `s`, `sdg`, `tdg`, `id` and `phase_eighth`;
old attempt snapshots and the six frozen VM-22 comparison projects preserve
their original spellings. New attempts and independent phase-sensitive replay
are appended, without replacing earlier observations or upstream pins.

The development method is to start with quantum programs as they ought to be
written,
then grow a language with AI that can express and check them. These executable
translations expose the gap between current QLI and that goal. They do not adopt
new syntax, prove scalable algorithms, or replace the ideal-source drafts.

The 2026-09-29 tuple migration spells former binary
trees explicitly in `qualtran/less_than2`, `pennylane_demos/vqe_excitation` and
`pennylane_demos/phase_lock`. [Attempt 04](authoring/session.json) preserves the
new source snapshot and real before/after checks; the
[exhaustive after-state](authoring/tuple-shapes-semantic.json) passes all 9,412
semantic probes. Earlier attempts, upstream pins, numerical contracts and
source-specific attribution remain intact.

The [0.2.1 expansion session](authoring/v021-expansion/session.json) preserves
the six new first attempts separately. Existing commits stay pinned. Two more
PennyLane demo files and their author metadata were reviewed at that same
commit; their repository-wide Apache-2.0 terms apply and neither file declares
an exception. No imported library implementation, image, dataset or model is
copied. Original 24-case snapshots and validation reports remain unchanged.

The [0.2.2 simple session](authoring/v022-simple/session.json) adds SWAP and
Fredkin, constant XOR and bitwise complement, and exact RX/phase kickback.
It reuses only frozen files at the existing commits; upstream hashes, license
reviews and author notices remain intact. All six first checks passed without
source repair. One-bit phase kickback explicitly narrows the original four-bit
key; RX fixes the original two rotation parameters to `(pi/2,0)`. These are
small finite translations, not completion of the shared-QPE integration goal.

The [0.2.4 session](authoring/v024-small/README.md) adds negative coherent control,
exact Bell ZX, modulo-four decrement, one-address QROM, and negative-quarter RX/RY.
All six first checks pass without repair. The full-entry run covers 264 new probes
and six paired semantic faults, including signs invisible to basis probabilities.
It reuses pinned inputs and the enclosing edition-2026 manifest.

## Use and layout

The [0.2.3 small-system session](authoring/v023-small/README.md) adds odd-parity
preparation and a signed Bell singlet, constant comparison/equality, exact RY
and one Ising ZZ edge. It reuses the same frozen commits/files and reviewed
licenses. All six first checks passed; 490 full-entry semantic probes pass and
six type-correct faults are detected, including errors invisible to zero-input
probabilities. The enclosing [Qargo.toml](Qargo.toml) selects edition `2026` for
translations, first attempts and faults. This tree is not yet a qrate;
future qrate management does not alter source-specific licensing.

Each case is an independent source project. `kernel.qli` is the reusable
translation; `main.qli` supplies a runnable example; its README states the
contract and limits. Run one case directory, not the entire `corpus/` root.

```sh
cargo build --bin qleisli
cargo run --bin qleisli -- run corpus/quantum_katas/teleport
cargo run --bin qleisli -- run corpus/pennylane_demos/qaoa_maxcut
python3 scripts/check_input_corpus.py
python3 scripts/check_input_corpus.py target/debug/qleisli --quick
```

The metadata-only command checks the closed source list, permission records,
attribution, hashes and authoring snapshots without network access. The last
command runs the representative checks used by the local Rust, full and
release profiles. These cover all shipped entries, X/Y probes for 20
deterministic representative entries, twelve semantic faults and all rejection
cases. Its report identifies selected entries and omitted faults; it does not
claim full matrix or instrument coverage. Exhaustive corpus execution is no
longer a CI or release requirement. The standalone `--exhaustive` option remains
available for focused historical replay. Without either flag, execution uses
all computational inputs plus selected interference entries. The selection
includes the first, last and diagonal rows. For a column with at most two
amplitudes above the comparison tolerance it also covers those amplitudes.
Use `--case qualtran/add2` to select one case. Repeat `--case` to execute
a batch with its paired faults. All four rejection tests still run.

Language migrations retain the original authoring sessions and observations.
The ordered `source_migrations` entries in [manifest.json](manifest.json)
continue those identities through complete project snapshots, predecessor and
replacement hashes, and observed checks bound to the replacement sources.
The validator rejects missing migrations, stale predecessors and incomplete or
contradictory observations. These records preserve provenance; the semantic
runner still checks the translated programs independently. The first such
record is the [explicit predicate-domain migration](migrations/predicate-domain-v030/README.md).

Original Q#/Python files under `upstream/` are frozen, unmodified reference
material. They are not QLI inputs and are never executed by the harness.
Only source, metadata, licenses and upstream readmes/notices were copied; no
images, datasets or imported dependencies were brought into the corpus.

### Register representation in QLI translations

Starting with v0.3.1, expand the active `.qli` corpus around `Bits<n>` for
classical bit registers and `Q<Bits<n>>` for quantum bit registers. Use these
types in new translations of register algorithms and when migrating existing
ones. Prefer one size-parameterized body where the algorithm and its checked
contracts apply across widths. Keep each logical register intact across calls
and use explicit bit extraction or insertion where the algorithm addresses
individual bits. Keep tuples for distinct values and registers. `Bit`,
`Bits<1>` and `Bits<0>` have distinct types and ownership behavior.

Validate semantics on small systems and build larger instances structurally
within the supported profiles. The shared
[Bernstein–Vazirani translation](sized/katas_bernstein_vazirani/README.md)
exercises coherent parity, register-width specialization and ordered
measurement into `Bits<n>`.

Migrate one case at a time. Preserve the bit and register order, exact phase,
owner returns, workspace restoration and observation contract. Compare the
rewritten translation with the existing independent oracle on small systems.
Keep pinned upstream originals, attribution, first attempts and validation
history. The [v0.4 spelling decision](https://github.com/MGYamada/Qleisli/issues/197)
specifies the subsequent move to `Bit<n>`.

## Intake and licensing

| Source | Fixed commit | Treatment |
| --- | --- | --- |
| [QuantumKatas](https://github.com/microsoft/QuantumKatas/tree/1a4740ff70ceffebde73d1434b2dedbe27643300) | `1a4740ff70ceffebde73d1434b2dedbe27643300` | Archived Q# source and translations: MIT, preserving Microsoft attribution. This does not silently track modern QDK exercises. |
| [Qualtran](https://github.com/quantumlib/Qualtran/tree/8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3) | `8db02b8b3fb39d69d2900dcc7b52d9d6a36834c3` | Bloq files and translations: Apache-2.0, preserving Google notices. |
| [PennyLane Demos](https://github.com/PennyLaneAI/demos/tree/3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd) | `3a04df83a16af3a2f0fd9398c0b5cc2c060ebedd` | Demo files and translations: Apache-2.0, with author metadata retained. Former `PennyLaneAI/qml` redirects here. |

The [NOTICE](NOTICE), per-source license files and [policy](POLICY.md) are part
of distribution. Qleisli's own code and original harness remain Apache-2.0;
this mixed intake does **not** make the project `Apache-2.0 OR MIT`.
No selected source file declared a different license. PennyLane's separately
licensed `custom_directives.py` and external assets are excluded. Adding or
replacing a corpus source requires an explicit user-approved policy amendment.

## Examples

| Source | Case | Finite translation scope |
| --- | --- | --- |
| quantum_katas | [global_phase](quantum_katas/global_phase/README.md) | Apply -I to an arbitrary input, including when controlled. XZXZ = -I exactly. |
| quantum_katas | [ghz3](quantum_katas/ghz3/README.md) | Apply CNOT(0,2) CNOT(0,1) H(0); &#124;000> becomes (&#124;000>+&#124;111>)/sqrt(2). |
| quantum_katas | [measure_plus](quantum_katas/measure_plus/README.md) | Return 1 for &#124;+> and 0 for &#124;->. For any input rho, P(1)=(1+Tr(X rho))/2. |
| quantum_katas | [teleport](quantum_katas/teleport/README.md) | Consume the message and Alice half; return ((phase, parity), corrected Bob). Each branch has weight 1/4 and preserves the input density operator and any reference correlations. |
| quantum_katas | [dense_coding](quantum_katas/dense_coding/README.md) | Encode classical (phase, parity) into one Bell half, then decode exactly to the same two bits. |
| quantum_katas | [bernstein_vazirani](quantum_katas/bernstein_vazirani/README.md) | For the fixed hidden string (1,1), H^2 diag((-1)^(a xor b)) H^2 sends &#124;00> to &#124;11>. |
| quantum_katas | [grover2](quantum_katas/grover2/README.md) | One Grover iteration with one marked item 11: D O H^2, D=2&#124;++><++&#124;-I, O=diag(1,1,1,-1). &#124;00> maps to &#124;11> with phase +1. |
| quantum_katas | [qpe3](quantum_katas/qpe3/README.md) | Three-bit coherent QPE for U=T. On &#124;000>&#124;b>, the phase bits encode b/8, first bit least significant; the target survives. |
| quantum_katas | [deutsch_jozsa3](quantum_katas/deutsch_jozsa3/README.md) | Three-bit balanced majority phase oracle between Hadamard layers; preserves the complete unitary and its signed Fourier spectrum. |
| quantum_katas | [bell_measure](quantum_katas/bell_measure/README.md) | Destructive Bell measurement, returning phase/parity in upstream integer order and preserving the conditional state of arbitrary references. |
| qualtran | [add2](qualtran/add2/README.md) | For a=a0+2*a1 and b=b0+2*b1, map &#124;a,b> to &#124;a,(a+b) mod 4> with amplitude +1 on the whole input space. |
| qualtran | [xor2](qualtran/xor2/README.md) | Map &#124;a,b> to &#124;a,b xor a>, for two-bit registers; phase +1. |
| qualtran | [less_than2](qualtran/less_than2/README.md) | Map &#124;a,b,t> to &#124;a,b,t xor [a<b]>, where a=a0+2*a1 and b=b0+2*b1. |
| qualtran | [qrom2](qualtran/qrom2/README.md) | For address a=a0+2*a1, XOR data[a] into the two-bit target, with data=[1,2,3,0]; retain address and arbitrary target. |
| qualtran | [and_phase](qualtran/and_phase/README.md) | Compute a positive-control AND into a clean auxiliary, phase it by Z and uncompute: diag(1,1,1,-1) on the two inputs. |
| qualtran | [qft2](qualtran/qft2/README.md) | F4[y,x]=exp(2*pi*i*x*y/4)/2 with output reversal included. Integer bit order is first leaf least significant. |
| qualtran | [qpe2](qualtran/qpe2/README.md) | Two-bit coherent QPE with rectangular/uniform window and U=S=T^2. On &#124;00>&#124;b>, report b/4 and retain the target. |
| qualtran | [reflection2](qualtran/reflection2/README.md) | I-2&#124;++><++&#124;, with prepare=H^2 and upstream global_phase=+1. |
| qualtran | [add_constant3](qualtran/add_constant3/README.md) | Add 3 modulo 8 with an explicit carry circuit; includes overflow and phase +1 on every input. |
| qualtran | [equals2](qualtran/equals2/README.md) | XOR two-register equality into either target value, restoring both two-bit registers coherently. |
| pennylane_demos | [qubit_rotation](pennylane_demos/qubit_rotation/README.md) | Apply RY(pi/2) RX(pi/2) exactly, including scalar phase. From &#124;0>, the Z expectation is zero. |
| pennylane_demos | [teleport](pennylane_demos/teleport/README.md) | The measured teleportation instrument returns ((phase, parity), Bob), each branch weight 1/4, preserving reference correlations. |
| pennylane_demos | [qaoa_vertex_cover](pennylane_demos/qaoa_vertex_cover/README.md) | One layer exp(-i*alpha*sum X) exp(-i*gamma*C) H^4 with alpha=gamma=pi/4; C=3*sum_edges(Zi*Zj+Zi+Zj)-sum_i Zi on edges (0,1),(1,2),(2,0),(2,3). |
| pennylane_demos | [qaoa_maxcut](pennylane_demos/qaoa_maxcut/README.md) | One original gate layer: product RX(2*beta), after product exp(-i*gamma*Zi*Zj/2), after H^4. gamma=pi/2, beta=pi/4; edges (0,1),(0,3),(1,2),(2,3). |
| pennylane_demos | [vqe_excitation](pennylane_demos/vqe_excitation/README.md) | DoubleExcitation(pi): &#124;0011> -> &#124;1100>, &#124;1100> -> -&#124;0011>, all other basis vectors unchanged. The default input is Hartree-Fock &#124;1100>. |
| pennylane_demos | [classifier_layer](pennylane_demos/classifier_layer/README.md) | Rot(0,pi/2,0)=RY(pi/2) on all four wires, followed by the original CNOT ring 0->1->2->3->0. |
| pennylane_demos | [qpe3](pennylane_demos/qpe3/README.md) | Three-bit QPE for PhaseShift(3*pi/4)=T^3, returning low-weight-first phase bits and the retained target. |
| pennylane_demos | [phase_lock](pennylane_demos/phase_lock/README.md) | The first wire is a lock meter. H, controlled FlipSign(0111), H XORs the predicate [key=0111] into that meter and preserves the four-wire key. |
| pennylane_demos | [lcu_projector](pennylane_demos/lcu_projector/README.md) | PREP–SELECT–PREP† with an explicit H completion; zero-selector block (I+Z)/2. Both quantum owners are returned. |
| pennylane_demos | [kernel_overlap2](pennylane_demos/kernel_overlap2/README.md) | Two-feature RX embedding followed by the adjoint embedding; exact phase and all-zero overlap probability 1/4. |
| quantum_katas | [swap2](quantum_katas/swap2/README.md) | Three-CNOT SWAP on arbitrary two-qubit inputs, with scalar +1. |
| quantum_katas | [fredkin3](quantum_katas/fredkin3/README.md) | Coherently swap two targets iff the retained control is 1; scalar +1 on all inputs. |
| qualtran | [xor_constant2](qualtran/xor_constant2/README.md) | XOR constant 1 into a two-bit register, changing only its low bit. |
| qualtran | [bitwise_not2](qualtran/bitwise_not2/README.md) | Complement both register bits, mapping x to 3-x modulo 4 with scalar +1. |
| pennylane_demos | [rx_quarter](pennylane_demos/rx_quarter/README.md) | RX(pi/2)=(I-iX)/sqrt(2), preserving the scalar required under coherent control. |
| pennylane_demos | [phase_kickback1](pennylane_demos/phase_kickback1/README.md) | A one-bit secret 1 XORs the retained key into the meter through H/controlled-Z/H. |
| quantum_katas | [odd_parity3](quantum_katas/odd_parity3/README.md) | Uniform odd-parity preparation on three wires, retaining all signed input columns. |
| quantum_katas | [bell_singlet2](quantum_katas/bell_singlet2/README.md) | Index-3 Bell preparation with the upstream Z-then-X sign and wire order. |
| qualtran | [less_than_constant2](qualtran/less_than_constant2/README.md) | XOR [x<3] into an arbitrary target, retaining the two-bit input. |
| qualtran | [equals_constant2](qualtran/equals_constant2/README.md) | XOR [x=1] into an arbitrary target and restore mixed-polarity controls. |
| pennylane_demos | [ry_quarter](pennylane_demos/ry_quarter/README.md) | RY(pi/2) with its signed second column; params=(0,pi/2). |
| pennylane_demos | [ising_zz_quarter2](pennylane_demos/ising_zz_quarter2/README.md) | One U_C edge exp(-i*pi*Z0*Z1/4), including absolute scalar phase. |
| quantum_katas | [zero_control_x2](quantum_katas/zero_control_x2/README.md) | Flip the target iff the retained control is zero; amplitude +1. |
| quantum_katas | [bell_change_zx2](quantum_katas/bell_change_zx2/README.md) | ZX on the first Bell wire, retaining its sign on all inputs and under control. |
| qualtran | [add_minus_one2](qualtran/add_minus_one2/README.md) | Subtract one modulo four, including zero underflow; explicit borrow order. |
| qualtran | [qrom1](qualtran/qrom1/README.md) | XOR data=[2,1] into an arbitrary two-bit target, retaining a one-bit address. |
| pennylane_demos | [rx_negative_quarter](pennylane_demos/rx_negative_quarter/README.md) | RX(-pi/2)=(I+iX)/sqrt(2), including absolute scalar phase. |
| pennylane_demos | [ry_negative_quarter](pennylane_demos/ry_negative_quarter/README.md) | RY(-pi/2) with signed columns and Z-after-H ordering. |
| quantum_katas | [controlled_z2](quantum_katas/controlled_z2/README.md) | CZ on arbitrary inputs, including its sign on 11 and coherent control. |
| quantum_katas | [toffoli3](quantum_katas/toffoli3/README.md) | Both retained controls must be one to XOR the arbitrary target; scalar +1. |
| qualtran | [less_equal1](qualtran/less_equal1/README.md) | XOR [a≤b] into either target value, including equality, restoring both inputs. |
| qualtran | [greater_than1](qualtran/greater_than1/README.md) | XOR [a>b] into either target value and restore the negative control. |
| pennylane_demos | [rotation_mixed_sign](pennylane_demos/rotation_mixed_sign/README.md) | RY(-pi/2) RX(pi/2), chronological RX then RY, with full scalar phase. |
| pennylane_demos | [qaoa_mixer2](pennylane_demos/qaoa_mixer2/README.md) | Two-wire U_B(pi/4)=RX(pi/2) tensor RX(pi/2); excludes cost/preparation/optimization. |
| quantum_katas | [two_bitstrings3](quantum_katas/two_bitstrings3/README.md) | For bits1=[true,false,true], bits2=[false,true,true], apply X(2) X(1) CNOT(0,1) H(0). Zero becomes (&#124;101>+&#124;110>)/sqrt(2), in low-bit integer labels 5 and 6. |
| quantum_katas | [w2_retained3](quantum_katas/w2_retained3/README.md) | N=2 recursion: X(a), H(r), controlled-SWAP(r;a,b), CNOT(b,r). On zero input, output is (&#124;100>+&#124;010>)/sqrt(2) in returned (a,b,r) order, with r=0; the full three-wire unitary is checked. |
| quantum_katas | [even_parity3](quantum_katas/even_parity3/README.md) | Width three, parity=0: coefficients U[y,x]=(-1)^popcount((x&3)&(y&3))/2 when y2=x2 xor y0 xor y1, zero otherwise. Zero prepares the four even-parity labels. |
| qualtran | [controlled_increment2](qualtran/controlled_increment2/README.md) | &#124;c,x> maps to &#124;c,(x+c) mod 4>, scalar +1; c is axis 0 and x has axes 1,2. Both control sectors and overflow are retained. |
| qualtran | [equals1](qualtran/equals1/README.md) | &#124;a,b,t> maps to &#124;a,b,t xor [a=b]>, scalar +1, including an initially-one target and restored comparison inputs. |
| qualtran | [reflection_zero2](qualtran/reflection_zero2/README.md) | I-2&#124;00><00&#124;, global_phase=+1, no outer control. Preserve every nonzero basis label and its phase; negate only zero. |
| pennylane_demos | [rotation_negative_x_positive_y](pennylane_demos/rotation_negative_x_positive_y/README.md) | RY(pi/2) RX(-pi/2), params=(-pi/2,pi/2); matrix [[1-i,-1+i],[1+i,1+i]]/2, including scalar phase. |
| pennylane_demos | [qaoa_negative_mixer2](pennylane_demos/qaoa_negative_mixer2/README.md) | U_B(-pi/4)=RX(-pi/2) tensor RX(-pi/2); U[y,x]=i^popcount(x xor y)/2. |
| pennylane_demos | [qaoa_path_layer3](pennylane_demos/qaoa_path_layer3/README.md) | RX(pi/2)^tensor3 exp(-i*pi*(Z0 Z1+Z1 Z2)/4), gamma=pi/2, beta=pi/4, cost then mixer. The middle wire belongs to both edges. |

The VQE examples use the four-orbital excitation at angles π and π/2.
They exclude molecular energy minimization. The original QAOA examples keep the four-node graphs and
fix one layer and its angles. The two-round example uses one edge.
PennyLane QPE changes the original 1/5 phase to
3/8 explicitly; it does not claim an approximation of the original circuit.
Qualtran And becomes a compute/phase/uncompute kernel, and the comparator is a
finite checked basis lift rather than a scalable synthesis. Each case records
these boundaries before it can count as a port.

## What was validated

Current inventory counts are generated from the manifests; they count inputs,
not passed checks or proved theorems.

<!-- corpus-inventory:start -->
<!-- Generated by scripts/check_docs.py --write-corpus from corpus manifests. -->

| Finite examples | Unitary examples | Observing examples | Semantic faults |
| --- | --- | --- | --- |
| 127 | 120 | 7 | 102 |

<!-- corpus-inventory:end -->

The [phase and workspace report](authoring/phase-and-workspace/validation.json)
covers twelve translations, 3,392 probes and twelve paired faults.
The [finite control report](authoring/finite-controls/validation.json)
covers six translations and their paired faults.
The [register output report](authoring/returned-wires/validation.json) covers
the nine translations and their paired faults.
The [coherent kernel report](authoring/coherent-kernels/validation.json)
covers just the ten additions. Historical reports remain reproducibility
observations for their own snapshots, including [0.2.8](validation-v0.2.8.json),
[0.2.4](validation-v0.2.4.json),
[0.2.3](validation-v0.2.3.json), [0.2.2](validation-v0.2.2.json),
[0.2.1](validation-v0.2.1.json) and [original intake](validation.json).
Their numeric totals are not current acceptance constants. Licensing pins,
source snapshots and semantic counterexamples remain checked inputs; a log
cannot adopt semantics or substitute for a new validation run.

- For each current unitary kernel, enumerate every computational input and
  compare its output distribution with an independent mathematical reference.
  Then measure every complex matrix entry using controlled X/Y interference.
  The reference branch maps the input basis vector to the selected output row;
  the other branch applies the kernel. Their interference distinguishes real
  and imaginary entries, including scalar phase and wire order. This is a
  complete finite matrix comparison within numerical tolerance, not merely
  agreement on computational probabilities or an inverse round trip.
- For both measured teleportation translations, retain both message bits and perform all
  nine Pauli measurement pairs on a Bell reference and the receiver. Compare each
  classical branch with the ideal identity-channel Choi state. Also run the
  shipped T-phase input example. For `measure_plus`, check six states and the
  upstream Boolean polarity; dense coding checks all four messages.
- Bell measurement adds all four known Bell labels and nine Pauli pairs on the
  two retained references of its Choi input, comparing every classical branch.
- The LCU test compares its full chosen unitary completion. The zero-selector
  block is checked separately against the rank-one projector. Input data 1
  produces selector 1: unpreparing does not imply clean auxiliary return.
- Derive Z0, the QAOA cost expectation and expected MaxCut edge count on the host
  from the distributions. These are finite numerical aggregations, not a new
  QLI optimizer, gradient API, noisy shot estimator or chemistry calculation.
- [Local negative fixtures](negative/manifest.json) reject duplicate ownership,
  post-measurement reuse, measurement adjoints and dirty auxiliary use. They are
  deliberately authored counterexamples, not failed external source translations.
- The [type-correct semantic faults](semantic_faults/README.md) must pass source
  checking and then fail the mathematical oracle. They test majority/parity,
  Bell-label order, carry, equality, LCU unpreparation and erased rotation phase.
  The six 0.2.2 faults additionally test incomplete SWAP, unconditional Fredkin,
  constant-XOR bit order, partial complement, missing RX scalar and a wrong
  phase-kickback secret. A compiler or harness failure cannot count as detection.

References use elementary complex arithmetic and mathematical equations in
[the runner](../scripts/check_input_corpus.py), without calling QLI or upstream
frameworks to generate expected states. Comparison tolerance is `1e-11`, all
reported outcomes are compared, and normalization is checked. This tolerance
never issues exact evidence or replaces auxiliary zero-return checking.
The QLI frontend and independent IR verifier still check every probe.

No Q#, Qualtran or PennyLane runtime was installed or executed. Thus these are
finite tests against independently transcribed source contracts, not a live
cross-framework differential run or a formal translation-correctness proof.
Upstream decomposition/T-count and QLI resource overhead were not compared;
replacing a general Bloq with a finite basis map does not inherit its complexity.

Local Rust, full and release checks run the [representative corpus
profile](../.github/ci/README.md#corpus-runtime-visibility) with `--quick`.
It checks every shipped entry and a subset of the semantic probes and faults.
The hosted smoke profile skips corpus execution. Run `--exhaustive` explicitly
to check all matrix entries, including the returned-wire translations.

## Authoring evidence and next language work

[Session records](authoring/session.json) preserve complete sources before each
check, hashes and actual JSON diagnostics. The first attempt passed 19/24 cases.
Five failures exposed unsupported Boolean `or`, `let` in basis bodies, and
`repeat_static` inside restricted `with_computed`. Attempt 02 rewrote these with
existing syntax and passed all 24; attempt 03 only removed unused imports and
also passed. These are informed translations with prior repository and upstream
access, not a controlled LLM benchmark. No failed attempts were invented.

The six 0.2.1 additions all passed their first source checks with **zero source
repairs**, using known syntax and existing rotation workarounds. The historical
24-case observations are checked against their own snapshots; the second
session covers the six additions. Their latest snapshots together must cover
every current source, so growth cannot silently omit authoring records.

The authoring report and
[GitHub Issues](https://github.com/MGYamada/Qleisli/issues) track these gaps, phase-preserving rotation
boilerplate and the boundary around continuous parameters/host optimization.
Preserve the real attempts as language-design evidence instead of treating
these finite adaptations as the final desired notation.
