# Rust scalar extraction experiment

This experiment checks the wire and coefficient arithmetic of the default-feature
Qleisli Cargo library against its Aeneas model and the production source
`lean-kernel/QleisliKernel/RInfScalar.lean`. The [kernel notes](../../lean-kernel/rinf-scalar.md)
describe the executable bounds and independent Julia conformance. The Aeneas
translation and Rust standard-library models remain assumptions of the experiment.

Use the published Aeneas build `nightly-2026.11.08-c5eb4a2`
(commit `c5eb4a28cef65e0aa27743105308243e535a2a2b`), Charon commit
`8cae8fd1905946de61147a65ecdd7122cc6b491b` and its matching Rust compiler
`nightly-2026-09-17`. Set `CHARON` and `AENEAS` to the pinned executables,
`LAKE` to the Lean 4.35.0 Lake executable, and `AENEAS_LEAN` to the prepared
Aeneas backend package. The backend uses the Mathlib revision from its locked
Lake manifest. Put the matching `cargo` and `rustc` on the path and populate
Cargo's locked dependency cache for the offline build.

Run from a Qleisli checkout with committed production sources.

```sh
bash research/rinf-scalar-proof/check.sh
```

On Linux x86_64, `bash scripts/validate_local.sh scalar` prepares the pinned
tools, verifies the Aeneas archive digest and runs the experiment locally.
To replay `run-local.sh` on a hosted Ubuntu 24.04 runner, dispatch `ci.yml`
from a ref whose head is the commit, with `aeneas_word_replay_commit` set to its
full ID.
The hosted kernel check exercises the Mathlib-free production scalar.

The script records the checkout, source blob IDs and tool versions. It extracts
the production Rust `exact_scalar` module, including the public `checked_add`
method, the coefficient addition, and the byte codec. It compiles the shared
model and the independent production Lean scalar before checking the proofs.

- `Arithmetic.lean` checks successful normalization of a dyadic sum to an
  even integer and conversion after an oversized intermediate, along with the
  capacity refusal for an oversized final numerator. It exercises the
  extracted coefficient implementation and Lean's wire read, scalar addition,
  and wire write.
- `Refusal.lean` proves the extracted `add_coefficients` returns the typed
  capacity variant on every exponent gap of at least 64, for both operand
  orders and all coefficient numerators.
- `PhaseOrder.lean` checks the phase operations reached from the Rust decoder.
  The extracted comparator agrees with exact dyadic comparison for every pair
  of `u64` numerators and `u32` exponents. The proof checks the signed leading
  positions and shows that equal-position alignment fits in 64 bits and
  preserves the exact numerator. The extracted validator agrees with the
  canonical zero, odd numerator and open half-turn rules proved for the Lean
  phase validator.
- `Denominator.lean` proves that each extracted cancellation step removes
  its requested power of two exactly when the exponent and numerator admit
  it. It checks the seven calls used by Rust addition for every nonzero
  signed 128-bit numerator and unsigned 32-bit exponent. They preserve the
  dyadic value and leave an odd numerator whenever the denominator remains.
- `CoefficientAddition.lean` connects the exact signed shifts, addition and
  subtraction, denominator cancellation, and checked narrowing. For every
  pair of machine coefficients it characterizes zero, the exact canonical
  nonzero result, and typed refusal for an exponent gap or a normalized
  numerator outside the machine range. It also proves that extracted term
  negation preserves the phase and exponent and refuses the signed minimum.
- `NegationCorrespondence.lean` proves that the extracted Rust negation loop
  and production Lean sign reversal return the same mapped terms or capacity
  error for every corresponding operand support.
- `SubtractionCorrespondence.lean` follows the extracted Rust loop through
  each phase comparison, coefficient operation and suffix. It matches the
  production Lean result and typed errors for every corresponding pair of
  operand supports through the 4,096-term input limit. The output support
  limit is applied after cancellation.
- `PhaseReduction.lean` matches the extracted Rust mask, signed shift, and
  parity test with the production Lean half-turn reduction. It checks zero,
  one and public signed phase construction for all machine input coordinates.
- `ConjugationCorrespondence.lean` matches the extracted Rust conjugation
  loop with the production Lean traversal. The proof covers the retained
  constant term, exact reflected coordinates, and typed refusals.
- `PhaseProduct.lean` proves that extracted Rust and production Lean phase
  multiplication agree on machine keys. The proof checks both widened
  shifts, the signed representative used for wraparound, and why an
  alignment gap of at least 64 bits requires a wider canonical key.
- `TermProduct.lean` proves that one term pair with bounded coefficient
  exponents multiplies identically in extracted Rust and production Lean.
  It follows the widened signed product through normalization and matches
  the exact result or typed capacity error.
- `ProductPosition.lean` proves that the extracted Rust slice search and
  production Lean array search return the same insertion index. The
  production theorem bounds the index and identifies the partition between
  earlier and later-or-equal phases.
- `ProductAccumulation.lean` matches insertion, coefficient updates, removal
  after cancellation, and typed capacity errors through the 4,096-term
  limit. The Rust implementation appends with `Vec::push` at the end because
  the pinned Aeneas model of `Vec::insert` requires an existing index.
- `MultiplicationCorrespondence.lean` matches the complete extracted Rust
  and production Lean products on corresponding supports with bounded
  coefficient exponents. It checks empty supports, both traversal loops,
  the live support invariant, and the equivalence between the Rust
  division guard and the Lean term-pair count. It also proves the complete
  raw-support normalizers agree on all machine inputs, including invalid
  basis keys, capacity refusals and the exact sorted output coordinates.
- `Merge.lean` proves that the extracted public `checked_add` retains a
  bounded support when either operand is empty and returns the typed capacity
  refusal above the term limit. Its proof of the loop's exit path covers both
  remaining suffixes and the limit after copying them. The production Lean
  scalar has the same empty-support theorems for `checkedAdd`.
  For two nonempty suffixes, the extracted loop step follows exact phase order,
  appends the term selected by that order or the extracted coefficient sum,
  and propagates coefficient errors. Successful steps advance the applicable
  cursors, decrease the number of remaining terms, and bound the length of
  the accumulated output plus the remaining inputs by the prior length.
  The whole-loop theorem uses this decrease to match the extracted public
  addition to a list reference with no machine indices. The coefficient
  proof shows that the list reference always returns. When the sum of the
  input lengths fits in a machine word, the extracted addition returns the
  same terms or typed error. In particular, the input limit of 4,096 terms
  per operand suffices.
- `SingletonAddition.lean` proves that extracted Rust and production Lean
  coefficient addition and subtraction agree on exact results and errors.
  It relates the extracted Rust `checked_add` and
  production Lean `checkedAdd` on mapped singleton supports with an equal
  phase. Canonical coefficient uniqueness gives the same terms, including
  an empty result for cancellation, or the same typed capacity refusal.
  The production module also proves that its complete merge loop follows a
  recursive list specification with exact dyadic phase comparison and that a
  successful output cannot exceed the combined input support.
- `AdditionCorrespondence.lean` matches the two list specifications at
  every step. It connects both public adders on corresponding term lists
  throughout the codec's per-input limit, including identical exact
  coordinates on success and the same typed refusal on capacity.
- `LegacyArithmetic.lean` proves exact signed alignment and checked wide sums
  and differences. It proves that the equal-scale odd branch can split each
  numerator in half before adding or subtracting and still preserve the full
  dyadic value. The extracted forward basis arithmetic agrees with the two
  changed production Lean coordinates on success and identifies each failed
  signed alignment or arithmetic bound.
- `LegacyForward.lean` relates the extracted reads of all four legacy
  coordinates to their stored dyadics. It proves that the fixed-width
  appender matches Lean's normalization, removal of zero terms, phase order
  and typed narrowing errors. On well-formed legacy coordinates the
  extracted public forward conversion and production Lean return the same
  stored terms or the same capacity error, including when signed Rust
  intermediates overflow before narrowing.
- `LegacyReverseSupport.lean` checks the extracted Rust lookup against the
  four Lean basis phases. The collection loop agrees with Lean's support
  test and, on strictly ordered phases, with all four coordinate lookups.
  The public Rust inverse returns absence whenever the production Lean
  inverse sees a phase outside that basis.
- `LegacyReverseDyadic.lean` relates the extracted Rust legacy coordinate
  constructor to the production Lean coordinate reducer. It checks canonical
  zero, exact cancellation of powers of two and the exponent limit after
  reduction for every machine-sized input.
- `LegacyReversePack.lean` checks the extracted Rust four-coordinate constructor.
  It matches the result of applying the Lean reducer in the same order,
  including capacity refusal at any coordinate.
- `LegacyReverse.lean` proves correspondence of the public Rust and Lean
  inverses on mapped canonical sparse scalars within the coefficient exponent
  limit. It covers outside support, the early unequal-exponent guard, signed
  alignment and arithmetic bounds, exact inverse coordinates and key order,
  and the final checks after reducing all four dyadics.
- `ScalarModel.lean` states the Rust storage invariants over exact integer
  fields. The two total maps identify every canonical model support with the
  corresponding production Lean scalar. The QPTL-backed proof checks the
  complex evaluation of this equivalence and reflects equality.
  [Denotation proof](../rinf-scalar-denotation/CanonicalRuntime.lean)
- `ExecutableRepresentation.lean` reads and reconstructs the actual extracted
  Rust words and vector under the shared storage limits. The maps preserve
  every term, its order and all four fields. The extracted Rust equality
  operation decides exact equality of the corresponding production Lean
  scalars in this profile.
- The production Lean field reader theorems `unsigned_eq_ok_iff` and
  `signed_eq_ok_iff` give both directions of exact decimal acceptance.
  They bind the actual string parser to the byte length, word range and
  unique spelling, including rejection of leading zeroes and negative zero.
- The production Lean theorem `decode_eq_ok_iff` characterizes acceptance
  through the actual codec. Every accepted string is recovered exactly by
  encoding its result. Every canonical support within the word, exponent
  and term limits encodes within the byte limit and decodes to that support.
- `WireRefusal.lean` checks typed capacity refusal in both readers for every
  oversized input of equal byte length. It also checks the extracted Rust
  reader's malformed-wire error for missing framing on an empty input.
- `DecimalReader.lean` checks the actual Rust reader against a byte-level
  field model for signed and unsigned destinations. The proof covers a
  missing field, leading and negative zeroes, scanning before the length
  limit, arithmetic on up to 20 digits, sign and range selection, and typed
  refusals. A successful field has exactly the canonical printed spelling
  and meets its destination range and decimal-width limits.
- `DecimalWriter.lean` proves that the extracted Rust field writer appends
  the canonical decimal digits and separator for every `u64` value when
  there is room for the bytes. Its proof traces both extracted writer loops.
- `WireWriter.lean` checks the complete extracted byte encoder for every
  support of at most 4,096 terms. It writes the version and length and
  preserves the four exact fields, signed numerator and order of every row
  in the byte model. For a Lean scalar with the same terms, the emitted
  bytes equal its production encoding. Lean's UTF-8 reader and scalar
  decoder recover that Lean scalar for the canonical bounded profile.
  The empty-support round trip also uses the general encoder theorem.
- `WireDecode.lean` proves the actual Rust decoder agrees with the framing
  and header model for every input. It checks the byte limit and final LF,
  locates delimiters with an exact cursor rule, compares the version bytes
  and decodes the bounded count. Its handoff gives the payload reader the
  exact stripped bytes, cursor and count.
- `WirePayload.lean` checks the extracted row loop against the message model
  given a corresponding row parser. It consumes the declared number of
  rows, carries the previous phase, propagates the first row error and
  rejects trailing data. The composition theorem connects this loop to
  the proved framing and header handoff.
- `WireRowFields.lean` discharges the row-parser premise for the actual Rust
  parser. It checks the four decimal words, their representable bounds, and
  the field count. `WireRowValidation.lean` checks the exponent limit, phase
  domain, coefficient zero and parity, and exact ordering against the
  previous phase. Thus the extracted Rust decoder agrees with its complete
  byte model, including each typed failure.
- `WireReadRoundTrip.lean` proves that the extracted Rust byte decoder accepts
  every exact UTF-8 encoding produced by Lean for a corresponding canonical
  support in the common executable profile. It recovers every original typed
  term, preserves order, and proves the full encoded message is within the
  Rust byte budget. `WireFieldRoundTrip.lean` relates delimiter and final-field
  consumption to the printed bytes.
- `WireDecode.lean` also proves the extracted Rust decoder accepts the canonical
  UTF-8 bytes `rinfty-sparse-v1\n0\n`, including its framing, version and decimal
  count, and returns empty support. `WireSuccess.lean` proves the encoder emits
  those bytes and feeding its output to the decoder returns the original empty
  support. The independent Lean codec accepts and reproduces the same wire.

The script audits the theorem dependencies against `propext`, `Classical.choice`
and `Quot.sound`. The QPTL audit also checks the
[production Lean denotation proof](../rinf-scalar-denotation/CanonicalRuntime.lean)
against the exact complex model. It covers zero, one, signed phase construction,
negation, addition, subtraction, multiplication, conjugation, and equality on
canonical terms. The cross-codec theorems cover `SparseScalar::encode_bytes`
and `SparseScalar::decode_bytes` and the Lean `encodeBytes` and `decodeBytes`
functions on the common executable profile. The Rust string convenience APIs
are outside the byte-transport proof scope. The pinned extraction and its
Rust standard-library models define the scope of this correspondence.

[Aeneas source-to-Lean walkthrough](https://github.com/AeneasVerif/aeneas/blob/main/documentation/getting-started.md)

## Wide scalar wire compatibility

`WideWire.checkPeerProfile` checks a canonical R∞ scalar message against a
selected peer profile before the caller sends it. The word profile refuses a
canonical numerator of at least `2^64` with `unsupportedWideProfile`. Malformed
bytes and resource limits retain the decoder's typed wire errors. The Lean
proofs establish exact re-encoding on acceptance, compatibility for every
message accepted by the existing word decoder, and rejection by that decoder
of every message the profile check marks as unsupported.

```sh
bash research/rinf-scalar-proof/check-wide-wire.sh "$gmp_phase_pilot"
```

Use the executable GMP pilot built with the pinned GMP 6.3.0 source and
set `QLEISLI_GMP_PILOT_PREFIX` to the same installation prefix.
The script builds separate native word and wide peer executables against the
same kernel product version and passes that GMP archive to both link commands.
The pilot derives the required profile from its
canonical phase keys. The experiment reads each peer's profile before sending
the wire, verifies that the binary identity stays stable, and records the
profile alongside the observed binary hashes. A peer that offers only the word
profile receives no wide bytes through that dispatch path. The replay also
sends wide bytes directly to the existing word decoder to check its independent
refusal. It includes the 65-bit reflected phase and a signed case wider than
128 bits. Release qualification uses the reviewed profile of each exact pair
and repeats these checks on the final binaries.
[#700](https://github.com/MGYamada/Qleisli/issues/700)
[#823](https://github.com/MGYamada/Qleisli/issues/823)

The `WidePhase` comparison lemmas show that shifting only the coarser
numerator gives the kernel's exact phase order. The same result holds
when the caller swaps operands and reverses the comparison. When the
leading positions tie, the exponent gap and shifted value fit within the
bit length of the unshifted operand. The cross-check exercises both
operand orders for a word key and a 131-bit key with equal leading
positions through the compiled Rust/GMP and Lean sparse merges.

## Selected-source control checks

The selected hierarchy builds a sparse control matrix only for original
`ctrl` obligations. The current word checker admits `phase[1,66]` in the
forward direction. Its adjoint over a control owner needs the term
`36893488147419103231 66 -1 0` and reaches a typed limit.

`WideControl` uses the existing hierarchy traversal and leaf reconstruction
with the candidate exact wide operations. Its proof binds a successful sector
check to the control request's original root, ordered ports and axes.
`WideControlProbe` replays the compiler's QLR1 request and checks the same
structural obligations and reconstructed execution view before emitting
canonical matrix entries with `--report-matrices`. The probe uses the stock
kernel's command-line dispatcher, including its bounded request stream.
The same digest-bound decisions are available in a single request and in a
stream frame. Scalar membership uses `WideCoefficient`, and a selected
wide refusal reaches the compiler with its original error code.

```sh
bash research/rinf-scalar-proof/check-wide-control.sh "$qleisli" "$qleisli_kernel"
```

Use the product compiler and word checker built from this checkout and set
`QLEISLI_GMP_PILOT_PREFIX` to the verified GMP 6.3.0 prefix. The replay compares
the forward scalar, the two adjoints on either side of the word cutoff and
the exact cancellation of a phase with its wide adjoint.
It also checks a sector violation, exhaustion of shared work and a changed
execution view. For the same sources, the script calls `qleisli check` and
`qleisli run` with the probe as their checker, verifies the resulting basis
state, and compares retained R₃ replies byte for byte with the word checker.
The probe is a development check with its own wide arithmetic work charges
and output bound. [#823](https://github.com/MGYamada/Qleisli/issues/823)

## Checked native arithmetic requests

`WideCoefficient` exercises R∞ membership inside the actual QLR1 request
and QLV3 inspection framing, using the production parsers and request digest.
The candidate returns a typed membership witness whose bytes re-encode
exactly and retains the existing result and remaining budget for R₃ and
inclusion requests. The proof also preserves the exact terms of every
admitted word-profile R∞ message. The replay uses the packaged preflight's
coefficient cases, compares retained replies byte for byte and checks
product, scope and work refusals. The probe is a Lean development executable
for scalar inspection.

The pilot's `--checked` path takes the native wide verifier path, its trusted
SHA-256, the expected product version and the arithmetic arguments. It holds
the same operands for the GMP calculation and for the verification message.
The verifier reads bounded fields, recomputes the selected operation from
those operands and compares the canonical result with the proposed bytes.
The Lean proofs connect its acknowledgement to the exact frame and the
independently computed result. After the exact acknowledgement, the Rust
pilot submits the same bytes through the compiler library's
`Kernel::check_coefficient` to the same executable. The library validates
the request digest and the R∞ membership decision before the pilot writes
the scalar to standard output. The pilot links the compiler library in its
private Cargo build.

The replay checks signed construction, conjugation, addition, subtraction
and multiplication, and sends retained canonical wires through both checks.
It also checks mismatched operands and results, invalid framing, the wrong
product or peer hash, a different acknowledgement, and a coefficient reply
for a different obligation.
These executables run the pilot's verification path. Production qualification
requires independent approval of the Rust FFI boundary, linkage to the
qualified checker and replay on the final distribution bytes.
[#823](https://github.com/MGYamada/Qleisli/issues/823)
