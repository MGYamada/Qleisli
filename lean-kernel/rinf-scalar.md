# Sparse exact scalar arithmetic

The [Julia scalar reference](../julia/src/RInfScalar.jl) at commit
`c94fbe9436a3c21a317c5df2dd03e48043c6f754` defines the `rinfty-sparse-v1` bytes.
The wire fixtures are deterministic. The existing
Julia suite retains seed `339`. CI pins Julia 1.13.1, Lean 4.35.0 and
Rust 1.99.1, with an independent Rust 1.85.0 MSRV lane.

Both compiled implementations decode [left.wire](../tests/fixtures/rinf_scalar/left.wire)
and [right.wire](../tests/fixtures/rinf_scalar/right.wire), check the
original bytes after encoding, then add the scalars and produce `sum.wire` in
either operand order. The inputs cover an integer coefficient, a cancelling
pair, unequal phases with the same leading binary position, and a single phase
with denominator exponent 4096. Julia independently checks the expected bytes.
The Rust and Lean tests also exercise their typed capacity error and malformed
wire refusal.

The Rust–Lean boundary transfers the canonical ASCII wire as bytes. In Rust,
`SparseScalar::encode_bytes` returns `Vec<u8>` and `SparseScalar::decode_bytes`
accepts `&[u8]`. The Lean `encodeBytes` and `decodeBytes` functions use
`ByteArray`. Both readers check the byte limit first. The Lean reader then
checks UTF-8 before applying the independent scalar parser. The Rust string
methods remain convenience APIs.

The production namespace `QleisliKernel.RInfScalar.Wide` adds `checkedTerms`,
a checked constructor for the production `Scalar`, and `decodeWideBytes` to
[RInfScalar.lean](QleisliKernel/RInfScalar.lean). The wide reader shares the
word reader's framing, field readers and row checks, except that
`wideUnsigned` reads the phase numerator at any width. Lean proves that
`wideUnsigned` accepts exactly the printed natural numbers
(`wideUnsigned_eq_ok_iff`). `decodeWideBytes_eq_ok_iff` states that
`decodeWideBytes` accepts exactly the `encodeBytes` output of a canonical
scalar with at most 4,096 terms, exponents through 1,000,000 and `i64`
coefficient numerators, provided that this output fits in 256 KiB. The byte
bound is an explicit condition because wide keys can make the encoding exceed
256 KiB: a single key of more than 262,144 decimal digits, or many terms with
moderately wide keys. Input over 256 KiB is refused with the capacity error
before any field is read (`decodeWideBytes_refuses_oversized`), and
`wideUnsigned` itself never returns that error (`wideUnsigned_ne_capacity`).
Whenever the word reader does not return the capacity error, the wide reader
returns the same value or refusal (`decodeWideBytes_eq_decodeBytes`), so
every word acceptance is kept (`decodeWideBytes_of_decodeBytes`). The word
reader refuses with the capacity error every message that the wide reader
accepts with a key of at least `2^64` (`decodeBytes_capacity_of_wide`).
[WidePhase.lean](QleisliKernel/RInfScalar/WidePhase.lean) ports the research
phase construction, conjugation and multiplication to the production types.
[PhaseComputation.lean](QleisliKernel/RInfScalar/PhaseComputation.lean)
recomputes a requested phase and accepts a proposal only when its bytes decode
to the recomputed terms, so an accepted proposal is the exact encoding. Lean
also proves that the exact encoding is accepted when it fits in 256 KiB. The
coefficient check uses this library for R∞ membership (tag 1) and for the
phase-computation obligation (tag 3). The R∞ control check uses its arithmetic
after a word capacity refusal. [Native coefficient admission](#native-coefficient-admission)
states these contracts. The lean-kernel CI check runs the
[wide conformance fixture](../tests/fixtures/rinf_scalar/WideConformance.lean).
[#823](https://github.com/MGYamada/Qleisli/issues/823)

`Wide.checkedPhase` constructs a unit scalar from an exact signed dyadic
coordinate. Its binary search bounds divisibility probes by the input
magnitude and cancels exactly the available powers of two. The reduced
exponent is checked before forming a half turn. Lean proves the exact
whole-turn residue, validity of the returned key, and agreement with every
successful word reduction for signed 128-bit inputs. Reflection of a nonzero
key represents the negated turn and is involutive. `Wide.checkedConj` keeps
the zero-phase coefficient and checks the provisional wide work bound before
reflecting any keys. A successful conjugation is canonical, and two
successful conjugations restore the entire canonical term list.
[#823](https://github.com/MGYamada/Qleisli/issues/823)

The wide product `Wide.checkedMul` aligns the keys at their common exponent.
Lean proves that each successful phase product represents the exact sum
modulo one turn at that denominator. It proves that a successful term product
preserves the exact signed coefficient after cancellation. Sparse
multiplication checks the pair count and charges the provisional wide work
budget before alignment. It reuses the ordinary sparse insertion and
cancellation, then checks validity and order on the returned terms. Addition
and subtraction need no wide form. `checkedAdd` and `checkedSub` merge
ordered supports with `phaseOrder`, which compares leading binary positions,
so they place no bound on the key width.
[#823](https://github.com/MGYamada/Qleisli/issues/823)

The [wide denotation proof](../research/rinf-scalar-denotation/WideRuntime.lean)
connects the lean-kernel `Wide` operations to the same fixed complex field as
the production proof. It gives the complex value of every successful
`Wide.checkedPhase`, `Wide.checkedConj` and `Wide.checkedMul`. The
multiplication theorem follows both accumulator loops through insertion,
coefficient replacement and cancellation. Two accepted wide byte messages
denote the same value exactly when their bytes match. Every scalar that
`PhaseComputation.verify` accepts denotes the requested phase or its
conjugate, and the canonical encoding of that phase is accepted when it fits
in 256 KiB. The QPTL audit compiles these seven theorems and checks their
transitive axiom dependencies. The research version audited twelve theorems.
This version keeps six of them, adds `verify_evaluation` (completeness of
`PhaseComputation.verify`), and removes six with the research code they
described. `checkedAdd_evaluation` and `checkedSub_evaluation` covered the
research merge; the production `checkedAdd` and `checkedSub` accept wide keys
and keep their theorems in the
[production denotation proof](../research/rinf-scalar-denotation/CanonicalRuntime.lean).
`verifiedConj_evaluation`, `verifiedMul_evaluation`, `verifiedAdd_evaluation`
and `verifiedSub_evaluation` covered a research check of proposed arithmetic
replies. The checker checks a proposal only for the phase computation.

The word profile admits at most 4,096 terms and 256 KiB of wire data.
It admits phase numerators in `u64`, coefficient numerators in `i64` and
exponents through 1,000,000. Alignment in addition and subtraction is bounded
by 63 bits for nonzero inputs at the same phase. An unequal exponent gives
the term at the larger exponent an odd numerator. A gap of at least 64 bits
then forces an odd sum or difference outside `i64` even after the maximum
possible cancellation. At equal exponents the normalization happens before
the final numerator capacity check.
Phase ordering only aligns quantities with the same leading binary position,
so the shift depends on numerator width.

Raw basis terms can be normalized before encoding. Rust's
`SparseScalar::checked_normalize` and Lean's `checkedNormalize` accept an
unordered list of four-field dyadic coordinates. They reduce each basis key
and coefficient, then insert nonzero terms by exact phase order. Equal phases
are added, and an exact cancellation removes the term. A basis key greater
than or equal to a half turn returns `None`, including on a zero-coefficient
term. The `rinfty-sparse-v1` decoder continues to require canonical bytes.

The raw input work limit is one million terms. The computation processes terms
in input order and uses the same live-support, exponent, narrowing, and
alignment limits as the checked arithmetic. A bounded intermediate refusal is
a capacity error. The kernel proves that every successful result is canonical
and unchanged by a second normalization. The QPTL denotation proof shows that
its value is the sum of the original dyadic coefficients at their original
phases. The extraction proof relates the complete Rust and Lean normalizers.

Negation keeps each phase and exponent and returns the typed capacity error
for the signed minimum coefficient. Subtraction aligns matching coefficients
and normalizes their difference before narrowing to `i64`. Identical signed
minima therefore cancel. An unmatched right coefficient is negated using
the same bounded operation, and the term limit applies after cancellation.
Rust, Lean and Julia check the canonical
[negation](../tests/fixtures/rinf_scalar/negative-left.wire) and
[difference](../tests/fixtures/rinf_scalar/left-minus-right.wire) wire fixtures.
Julia's BigInt reference represents the positive value of the signed minimum
where Rust and Lean return a capacity error.

Signed phase construction accepts a signed 128-bit numerator. It reduces
the dyadic exponent before checking the canonical key's limits. The remainder
in a half turn determines the phase key, and the quotient's parity determines
the coefficient's sign. Conjugation passes each nonzero phase's negative
numerator through that reduction. It reverses the order of the nonzero keys
and preserves the zero-phase coefficient. A reflected key or coefficient can
exceed the bounded representation and then returns the capacity error.
The [signed phase](../tests/fixtures/rinf_scalar/phase-negative.wire) and
[conjugation](../tests/fixtures/rinf_scalar/conjugation-output.wire) fixtures
match byte for byte across the three implementations.

Multiplication accumulates the pair products in canonical operand order. It
applies the half-turn sign to each wide coefficient product before reducing
the denominator and narrowing. A nonzero phase alignment gap above 63 bits
leaves an odd numerator beyond the `u64` phase-key limit. The accumulator
removes cancelling terms and stores at most 4,096 live terms. The bounded
operation allows at most 1,000,000 pairs and checks phase and coefficient
capacity at each pair and accumulation step. The
[product fixture](../tests/fixtures/rinf_scalar/product.wire) checks exact
cancellation across Rust, Lean and Julia.

Rust and Lean convert the legacy four dyadics to the ordered phases
`0, 1/8, 1/4, 3/8` and recover the legacy coordinates from those phases.
The inverse returns absence for a phase outside this basis and a capacity
error for a result outside the legacy signed 128-bit numerator or 126-bit
denominator exponent limit. The forward conversion checks the sparse signed
64-bit limit after reducing each coordinate. The
[shared boundary fixture](../tests/fixtures/rinf_scalar/legacy-r3-wide.wire)
has an aligned sum of `2^127` before normalization and round-trips exactly
in Rust, Lean and Julia.
The production Lean forward conversion returns a canonical list in the four
phases on every success. Its complex evaluation equals the input's legacy
evaluation, and the mathematical inverse recovers the four input dyadic values.
For a canonical sparse input, the executable Lean inverse also preserves the
complex evaluation. When both conversions succeed, either round trip restores
the exact input coordinates.
The extracted Rust basis arithmetic gives the same two wide dyadic values
as the Lean forward conversion before narrowing.
On well-formed inputs, every successful extracted Rust forward conversion
produces the same canonical term list as Lean. The four-term packing stage
also agrees on the typed narrowing error.

The executable Lean coefficient addition preserves the exact dyadic sum on
successful results, including the zero result. A nonzero result is canonical.
The same implementation proves that normalization preserves dyadic value by
cross multiplication, returns the unique canonical coefficient when given
enough steps, and leaves a canonical result unchanged on subsequent runs.
The 128-step bound suffices for every pair of signed 64-bit numerators shifted
by at most 63 bits. The phase validation theorem equates the executable
leading-bit check with the exact half-turn interval and derives the minimum
exponent of a nonzero key. The optimized phase comparator agrees with exact
comparison by cross multiplication for arbitrary numerators and exponents.
The extracted Rust comparator and validator satisfy the same phase rules.
The Rust proof covers every machine input and checks that the aligned shifts
are in range and preserve all bits.
The Rust and Lean scalar addition proofs also cover either empty operand.
The original support is returned through 4,096 terms, and a larger support
returns the typed capacity error.
The two public adders also agree on corresponding singleton supports with
the same phase, including cancellation and capacity refusal.
For arbitrary input lists, the production Lean loop agrees with a recursive
list specification that compares phase keys by exact cross multiplication.
The public adder applies its 4,096-term capacity check to that result. A
successful sum has at most as many terms as the two inputs combined.
The full addition correspondence follows from that loop theorem, the
extracted Rust merge proof, and the shared coefficient characterization.
It covers all corresponding operand lists through the 4,096-term input
limit, including exact output coordinates and typed capacity refusal.
The public subtraction proof relates both loops to an exact list
specification that compares phases by cross multiplication. It covers every
pair of corresponding operand lists through the 4,096-term input limit,
including sign reversal of unmatched terms, cancellation, and typed errors.
The public negation proof relates every corresponding term list and checks
the exact sign change and typed refusal throughout the extracted Rust loop.
The signed phase proof identifies the extracted Rust low bits with the
Euclidean remainder and its sign bit with the parity of the half-turn
quotient. The public constructors then agree on exact terms and errors for
every machine input. The public conjugation proof relates each reversed Rust
index to the corresponding term in the production Lean list, including the
zero-phase term and the capacity errors from phase reduction and negation.
The phase product proof checks the exact widened shifts and sum, the signed
representative for a whole-turn wrap, and the typed refusal on both sides.
It also proves that a rejected phase gap leaves an odd numerator above 64
bits and below the half turn.
The term product proof matches the extracted Rust and production Lean
calculations for each pair of terms with bounded coefficient exponents.
It checks the widened signed product, normalization, and typed capacity
errors from narrowing the normalized numerator or bounding its exponent.
The accumulation proof matches one product insertion, coefficient update,
cancellation, or typed refusal in the two executable implementations.
It checks that the binary searches return the same insertion index.
The complete multiplication proof follows both traversals for corresponding
supports with bounded coefficient exponents. It matches their ordered
output terms and typed refusals, including the Rust division guard for the
term-pair limit and the support bound at each successful accumulation.
The phase coordinates fit in a common finite-level basis and retain their
order and exact dyadic value under rescaling. QPTL mirrors these coordinates
and constructs the finite-level quotient over the dyadic rationals. The
monic quotient has a power basis, and its evaluation into the fixed complex
field is injective. Matching a sparse QPTL coefficient to its finite-level
image preserves its complex value. QPTL also proves that reduced phases
form a dyadic basis of the unbounded subring generated by the dyadic roots.
Complex equality reflects the finitely supported coordinate map of a sparse
coefficient. The [production denotation proof](../research/rinf-scalar-denotation/CanonicalRuntime.lean)
shows that the production Boolean comparison decides exact complex equality
for canonical inputs by comparing their stored lists. Every successful Lean
decode establishes these invariants, including strict phase order throughout
the support.
The proof checks zero and one and shows that every successful signed phase
construction, negation, addition, subtraction, multiplication, and conjugation
denotes the corresponding complex operation. The multiplication proof
covers whole-turn reduction, coefficient cancellation, and both support loops.
Separate kernel theorems prove that successful phase construction, negation,
addition, subtraction, conjugation and multiplication return canonical
support. Binary search finds the first phase at or above the product phase.
Insertion, coefficient replacement and cancellation preserve strict phase
order and valid nonzero coefficients.

The [legacy R₃ proof](../research/rinf-scalar-denotation/LegacyR3.lean)
relates `a + b√2 + i(c + d√2)` to the four coefficients in the
`1, ζ₈, ζ₈², ζ₈³` basis. The coordinate maps are mutually inverse over the
dyadics, and inclusion into R∞ preserves the exact complex value. The legacy
multiplication model uses the coordinate indices and sign rules of Rust
`Exact::mul`. Evaluation injectivity connects the legacy operations to
successful production Lean operations on canonical terms in the four-phase basis.

The Rust extraction experiment uses the actual Cargo library with its locked
default features and extracts its `exact_scalar` module. Aeneas
`nightly-2026.11.08-c5eb4a2` pins Charon commit
`8cae8fd1905946de61147a65ecdd7122cc6b491b`. Charon uses Rust
`nightly-2026-09-17`. The Aeneas proof environment and the production
checker use Lean 4.35.0.
Explicit divisibility and narrowing checks keep the extracted arithmetic free
of opaque declarations for integer conversion or trailing-zero counts.
For every pair of machine coefficients, the extracted Rust coefficient adder
returns the canonical dyadic sum, drops a zero result, or returns the typed
capacity error. The proof checks that the signed shifts and sum fit,
normalization produces a canonical coefficient, and narrowing detects when the
normalized numerator exceeds signed 64 bits. An exponent gap of at least 64 also returns the typed
capacity error. The production Lean codec round-trips every scalar in the
bounded wire profile and reconstructs every accepted message exactly. The
extracted Rust encoder writes the complete byte model for every support
within the term limit. The cross-codec proofs use the public byte APIs.
Rust and Lean produce the same bytes and recover the same canonical terms
from each other's output throughout the common executable profile. The
Rust decimal field proofs cover writing, reading and typed field refusals.
[Proof and reproduction](../research/rinf-scalar-proof/README.md).

The extraction workflow records the checked commit, build configuration,
and tool versions. The experiment checks the behavior of the extracted Rust
functions and the compiled Lean scalar at this scope. The verification owner and checked
operation coverage are recorded in #339. The type-level
equivalence preserves and reflects the canonical terms and complex
denotation. The executable R₃ conversions agree on the bounded profile
covered by the extracted proofs. The proof scope includes the byte transport;
the public Rust string conversions are convenience operations.

The scalar component produces values and typed errors. Existing production
acceptance continues to go through the current native checker. This fixture
asserts exact coefficient arithmetic and transport and creates no acceptance
claim under QS, PR, RS or EXACT.

[Issue #339](https://github.com/MGYamada/Qleisli/issues/339) ·
[Aeneas source-to-Lean walkthrough](https://github.com/AeneasVerif/aeneas/blob/main/documentation/getting-started.md)

## Native coefficient admission

The [coefficient paradigm](QleisliKernel/CoefficientParadigm.lean) check reads
the existing canonical sparse wire. R₃ admits terms whose reduced phase
exponents are at most three. R∞ membership admits every canonical phase key
within the wire limits, as described below. Both allow the same dyadic
coefficients. The [legacy conversion theorem](QleisliKernel/RInfScalar.lean)
gives the R₃ support bound for every successful conversion of the legacy
representation.

An inclusion request supplies an R₃ scalar and a proposed R∞ scalar. Lean
decodes both and checks exact equality of the canonical terms, including
the signs and phases. The decision retains both operands and their
equality. Equal canonical terms have the same cyclotomic denotation
by the existing [denotation proof](../research/rinf-scalar-denotation/CanonicalRuntime.lean).

The [native obligation](Protocol/ExecutionView/CheckedCoefficient.lean)
uses inspection scope in the typed verification request. The host matches
the reply to the complete request digest, edition, obligation and selected
domain before returning an immutable scalar decision. Malformed wires,
domain mismatches and unequal inclusion candidates fail before a decision
can be issued. Program admission continues to require its complete IR and
request checks. [Issue #309](https://github.com/MGYamada/Qleisli/issues/309)

### Wide R∞ membership

R∞ membership (tag 1) runs the word check first. Only when the word reader
refuses with the capacity error does `admitRInfinity` run `decodeWideBytes`.
`admitRInfinity_retained` and `admitRInfinity_refusal` keep every other word
decision, and `read_rInfinity_word` and `read_rInfinity_refusal` state the same
for the tag-1 reader. A wide member records that word refusal. Its reply
fields stay `R_infty membership`, and it is charged the same original size.
Only a wire that v0.3.1 refused with `limit` can change outcome (#823 D5). It
is accepted when it is a canonical encoding within the wire limits, and
otherwise the wide reader refuses it with `format` or `limit`.
`admitRInfinity_complete` and `admitRInfinity_scalar` state that tag 1 admits
exactly the wires `decodeWideBytes` accepts, each with that decoder's scalar. The key
`18446744073709551616` of [even-wide-key.wire](../tests/fixtures/rinf_scalar/refusals/even-wide-key.wire)
is now refused with `format` instead of `limit`, because an even nonzero key
is not a valid phase. [section-2-counterexample.wire](../tests/fixtures/rinf_scalar/refusals/section-2-counterexample.wire)
keeps `format`: the word reader refuses its even first row before it reads the
second row, whose exponent is above 1,000,000. R₃ membership and both
operands of R₃ inclusion keep the word reader and its `limit` refusal.

### Phase computation

Tag 3 is the `phase-computation` obligation of the coefficient check. It is a
check-only obligation under the existing meaning of `phase[j,k]`, which
applies `diag(1,exp(2*pi*i*j/2^k))`. #823 adopted it with its frame (D2 and
[D17](https://github.com/MGYamada/Qleisli/issues/823#issuecomment-7556354805)).
The original is `[3, inverse, u32 LE j, u32 LE k, proposal]`. The proposal is
the claimed canonical wire of `exp(2*pi*i*j/2^k)`, or of its conjugate when
`inverse` is 1. As for every tag, `run` first charges the original size.
`readPhase` then refuses with `format` a frame of at most 10 bytes, an
`inverse` byte above 1, or a nonzero `j` with `j.log2 >= k`. It refuses with
`limit` a `k` above 1,000,000 or a proposal above 256 KiB. The check charges
`k`, recomputes the phase with `Wide.checkedPhase`, and accepts only a
proposal that decodes to the same terms. A proposal that the wide reader
refuses as malformed, or that decodes to other terms, is refused with
`format`. A proposal that the wide reader refuses for capacity, for example
one with a row exponent above 1,000,000, is refused with `limit`.
`phaseComputation_exact` states that an accepted decision is the exact phase
that the operands of the same packet name, and that the proposal is its
canonical encoding. `run_binding` states both charges. The reply fields are
`R_infty phase-computation`. The producer's value grants no acceptance
authority.

The compiler sends tag 3 for a wide adjoint using the checker that accepted
the program. v0.3.1 refused every tag-3 request
with `format`, or with `limit` when its original exceeded the work or the
524,293-byte bound. The new accepted and `limit` outcomes belong to the
adopted obligation. The ordinary CLI phase checks verify exact tag-3 request
identities. The paired rehearsal exercises the checker on altered proposals
and on requests exceeding its work allowance. The independent
[codec and checker oracle](../scripts/check_wide_phase_cross.py) checks the
GMP crate's phase computations against exact arithmetic.

### Wide R∞ control

The hierarchy coefficient check selects its sparse arithmetic from the
obligation (`Obligation.arithmetic`). R∞ membership uses `wideFallback`. R₃,
R₃ inclusion, the equivalence modes and OpenQASM realization keep `word`
(#823 D3). Under `wideFallback`, each product and conjugation of the
control-sector evaluation first charges and runs the word operation exactly
as `word` does. Only after a word capacity refusal does it charge a declared
surcharge from the same exact-work allowance and run `Wide.checkedMul` or
`Wide.checkedConj` on the same canonical operands. The surcharge is the work
that `WidePhase` meters, read from the stored keys before any wide value
exists: `reflectionWork` for a conjugation, and the sum of `phaseProductWork`
over the operand pairs for a product. `wideFallback_retains_word` states that,
unless the word evaluation of a control request ends in `limit`, the fallback
returns the same matrix or error and leaves the same work. `check_bound` and
`compose_reference` hold for both arithmetics.

Word arithmetic refuses a wide adjoint or product with `limit` before the
execution view is encoded and compared. An R∞ control request that v0.3.1
refused with `limit` can therefore now be accepted, or meet a later check in
the unchanged order (#823 D5): the rest of the control evaluation, including a
wide capacity refusal, and its sector check (`limit`, `contract` or `format`),
further controls, the view encoding (`format`), the view comparison
(`decoded_view`), or the remaining work (`limit`). The R∞ control request
for a controlled `adjoint(phase[1,66])` is now accepted, and the same request
under R₃ keeps `limit`.
[rinf-control-mismatched-view.bin](../tests/fixtures/rinf_scalar/refusals/rinf-control-mismatched-view.bin)
is that R∞ request with one byte of its supplied view changed. v0.3.1 refused
it with `limit`, and it is now refused with `decoded_view`.

### Provisional wide limits

The wide limits are provisional (#823 D4). They are the wide work bound
`maxWideWorkBits = 33,554,432` bits, equal to the Rust `MAX_WIDE_BITS`, the
surcharge formula above, and the size of a one-term adjoint proposal. The
formula charges nothing for a product when both keys fit 64 bits and their
aligned sum is below 2^128. That region is wider than the word path, which
refuses some of these products with `capacity`, for example one whose
alignment shift is above 63, so such an escalated product can produce a key
of up to 128 bits without a surcharge. The reflected key `2^(k-1) - j` has
about `0.301 k` decimal digits. For `j = 1` the last one-term proposal within
256 KiB is at `k = 870,718`, exactly 262,144 bytes. Past it, tag 3 refuses
the proposal with `limit`, and so does the CLI's `run`, with "wide execution
phase exceeded its capacity", although the Lean control check, which never
encodes the phase, accepts the same program. #823 seals these values,
including the zero-surcharge region, after its release timings, and this
change does not seal them.
[measure_wide_limits.py](../scripts/measure_wide_limits.py) times each of
these limits and one step past them on the rehearsed pair of every
paired-package rehearsal host.

## Wide R∞ evidence ledger

This ledger ties each #823 and #339 obligation of the wide R∞ path to the
executed definition and the evidence for it. It records no approval: whether
this evidence is "equivalent checked evidence" for #339 is the maintainer's
ruling (#823 D10), and candidate qualification also waits for D12.
[check_rinf_ledger.py](../scripts/check_rinf_ledger.py) resolves every
reference in the last two columns: a code span is a fully qualified Lean
source declaration, a repository path, a `path::name` function or test, or a
`job:name` CI check.

The evidence classes are:

- **K** a kernel theorem on an executed, audited `lean-kernel` definition;
- **QPTL** a denotation theorem that the QPTL audit compiles and checks for axioms;
- **V** a per-invocation Lean check of a Rust proposal;
- **X** the Aeneas extraction of the Rust word path;
- **T** a test, replay or oracle, which is a regression check only and does not discharge #339;
- **A** an explicit assumption: the Lean compiler and runtime including GMP, `rustc`, `cc` and the Aeneas models ([trust boundary](../TRUSTBOUNDARY.md)).

| # | Obligation | Executed definition | Evidence |
| --- | --- | --- | --- |
| E1 | Lean does not trust the FFI result | `QleisliKernel.Protocol.ExecutionView.CheckedCoefficient.runPhase`, `QleisliKernel.RInfScalar.Wide.PhaseComputation.verify` | K `QleisliKernel.Protocol.ExecutionView.CheckedCoefficient.phaseComputation_exact`, `QleisliKernel.RInfScalar.Wide.PhaseComputation.verify_ok`, `QleisliKernel.RInfScalar.Wide.PhaseComputation.verify_complete`; QPTL `RInfScalarWideDenotation.verifiedPhase_evaluation`, `RInfScalarWideDenotation.verify_evaluation`; CI `job:lean-kernel`, `job:lean` |
| E2 | No unchecked GMP value is consumed | `src/interchange/hierarchical/execution.rs::phase_rotation` | structural: `src/interchange/native/coefficient.rs::check_phase_computation` makes the only verified phase; T `scripts/check_gmp_boundary.py`, `scripts/check_wide_dependencies.py`; V `scripts/check_v032_wide_package.py` in `job:paired-package-rehearsal` |
| E3 | AC1: phase, conjugate and recovery | `QleisliKernel.RInfScalar.Wide.checkedPhase`, `QleisliKernel.RInfScalar.Wide.checkedConj` | K `QleisliKernel.RInfScalar.Wide.reduceSigned_sound`, `QleisliKernel.RInfScalar.Wide.reflect_involutive`, `QleisliKernel.RInfScalar.Wide.checkedConj_involutive`, `QleisliKernel.RInfScalar.Wide.checkedPhase_profile`; QPTL `RInfScalarWideDenotation.checkedPhase_evaluation`, `RInfScalarWideDenotation.checkedConj_evaluation`; T `tests/rinf_scalar.rs::signed_phase_reduces_before_applying_capacity`, `rinf-gmp/arithmetic/src/lib.rs::conjugation_crosses_the_word_boundary_in_both_directions` |
| E4 | AC2: byte round trips | `QleisliKernel.RInfScalar.Wide.decodeWideBytes`, `rinf-gmp/arithmetic/src/lib.rs` | K `QleisliKernel.RInfScalar.Wide.wideUnsigned_eq_ok_iff`, `QleisliKernel.RInfScalar.Wide.decodeWideBytes_eq_ok_iff`, `QleisliKernel.RInfScalar.Wide.decodeWideBytes_encodeBytes`; QPTL `RInfScalarWideDenotation.decoded_evaluation_eq_iff_bytes`; T the independent oracle `scripts/check_wide_phase_cross.py`, `tests/fixtures/rinf_scalar/WideConformance.lean` in `job:lean-kernel`, the goldens `tests/fixtures/rinf_scalar/wide-goldens.txt` replayed with Julia BigInt by `julia/test/test_rinf_scalar.jl` in `job:interop` |
| E5 | AC3: keys above 128 bits and typed refusals | `QleisliKernel.RInfScalar.Wide.reduceSigned` | K `QleisliKernel.RInfScalar.Wide.reduceSigned_sound`, `QleisliKernel.RInfScalar.Wide.reduceSigned_exponent_le`; T `rinf-gmp/arithmetic/src/lib.rs::both_cutoff_values_and_wide_input_are_canonical`, the 131-bit probe of `scripts/check_v032_wide_package.py` |
| E6 | AC4: cutoff, promotion, demotion and no GMP on the word path | `rinf-gmp/arithmetic/src/lib.rs` | T `rinf-gmp/arithmetic/src/lib.rs::representable_sparse_word_path_never_calls_gmp`, `rinf-gmp/arithmetic/src/lib.rs::gate_rotation_keeps_the_residual_through_widening_and_demotion`, `scripts/check_wide_differential.py` in `job:check-qleisli` |
| E7 | AC5: benchmarks | `rinf-gmp/arithmetic/src/lib.rs` | T `research/rinf-scalar-gmp/examples/benchmark.rs`, `research/rinf-scalar-gmp/check.py`, run three times by `.github/actions/wide-timings/action.yml` on each host's pinned GMP in `job:paired-package-rehearsal`; the local table in `research/rinf-scalar-gmp/README.md` predates the pinned build |
| E8 | Old bytes, meanings and refusals | `QleisliKernel.CoefficientParadigm.admitRInfinity` | K `QleisliKernel.CoefficientParadigm.admitRInfinity_retained`, `QleisliKernel.CoefficientParadigm.admitRInfinity_refusal`, `QleisliKernel.CoefficientParadigm.admitRInfinity_complete`, `QleisliKernel.RInfScalar.Wide.decodeWideBytes_eq_decodeBytes`; T `scripts/legacy_kernel.py` and `scripts/check_v032_wide_package.py` against the pinned v0.3.1 checker in `job:paired-package-rehearsal` |
| E9 | R₃ and inclusion unchanged (#458) | `QleisliKernel.CoefficientParadigm.check`, `QleisliKernel.CoefficientParadigm.checkInclusion` | K `QleisliKernel.CoefficientParadigm.r3_admits_iff`; T `tests/rinf_scalar.rs::native_r3_and_inclusion_keep_the_word_limit_for_wide_keys`, `scripts/check_legacy_r3_compatibility.py`, `scripts/check_r3_gate_compatibility.py` |
| E10 | Control retention and soundness | `QleisliKernel.Hierarchical.SparseControlAccess.check` | K `QleisliKernel.Hierarchical.SparseControlAccess.wideFallback_retains_word`, `QleisliKernel.Hierarchical.SparseControlAccess.compose_reference`, `QleisliKernel.RInfScalar.Wide.checkedMul_canonical`; QPTL `RInfScalarWideDenotation.checkedMul_evaluation`; T `tests/rinf_scalar.rs::native_rinf_control_wide_step_reaches_the_later_view_comparison` |
| E11 | Limits apart from precision; refusal before allocation | `QleisliKernel.RInfScalar.Wide.decodeWideBytes`, `rinf-gmp/arithmetic/src/lib.rs` | K `QleisliKernel.RInfScalar.Wide.decodeWideBytes_refuses_oversized`, `QleisliKernel.RInfScalar.Wide.wideUnsigned_ne_capacity`; T `scripts/check_rinf_limits.py`, `rinf-gmp/arithmetic/src/lib.rs::sparse_phase_work_refuses_before_wide_construction`; timings at each limit and one step past it by `scripts/measure_wide_limits.py` in `job:paired-package-rehearsal` |
| E12 | The word reader refuses wide input (#700) | `QleisliKernel.RInfScalar.decodeBytes`, `src/exact_scalar.rs` | K `QleisliKernel.RInfScalar.Wide.decodeBytes_capacity_of_wide`; T `tests/rinf_scalar.rs::the_word_reader_refuses_wide_keys_with_capacity`, the v0.3.1 limit replies in `scripts/check_v032_wide_package.py` |
| E13 | #339 for the Rust word path | `src/exact_scalar.rs` | X `research/rinf-scalar-proof/check.sh` in `job:aeneas-word-replay`; the module has no conditional compilation, so the extracted module is the one compiled into the wide build |
| E14 | FFI memory safety | `rinf-gmp/backend/src/ffi.rs`, `rinf-gmp/backend/mpz.c` | the D7 review in `rinf-gmp/backend/REVIEW.json`; T `scripts/check_gmp_boundary.py` in `job:distribution` and the GMP crate tests in `job:rust`; A GMP |
| E15 | One GMP in both executables | `scripts/build_paired_native.py` | T `scripts/build_pinned_gmp.py`, `packaging/baselines.toml`, the receipts and CLI map checks in `job:paired-package-rehearsal` |
| E16 | Final-package smoke | the paired payload | V and T `scripts/check_v032_wide_package.py` on unsigned payloads in `job:paired-package-rehearsal` and on signed ones in `job:sign-and-notarize`. The final official package on clean Apple Silicon and Intel Macs, with Gatekeeper and then offline, is an open #823 gate under #497 and #858 |

The binding chain links these rows to one candidate. Source-closure records
hash every kernel file. The checker is built and audited from a copy of the
toolchain at a clean commit and hashed, and the CLI embeds that digest. The
GMP receipt matches the CLI map and the toolchain copy. The package check
runs on the payload bytes before and after signing. The Aeneas source blobs
match the candidate, and `REVIEW.json` binds the reviewed FFI files by digest.

The ledger does not cover completeness (false refusals), in-process memory
safety beside the host's decision binding, or correlated GMP faults: both
executables link the same GMP archive (A, as for every big `Nat`).

## Active legacy scalar inventory

This inventory is a snapshot of the source tree at commit `3f4199d8e`. It
was produced by searching the source, and later commits can change it.
The Lean lists match `Exact\.Scalar\.(add|mul|neg|conjugate|phase)\b` and
`Exact\.Matrix\.(compose|tensor|adjoint|isometry)(Work)?\b` in `.lean` files
outside `.lake`, `QleisliKernel/Tests/` and `Tests.lean`.
These lists name the modules that call the legacy four-coordinate arithmetic
`a + b√2 + i(c + d√2)`. That carrier is the level-3 fragment R₃ = D[ζ₈],
with D = ℤ[1/2], of the canonical carrier. A call-site search cannot find
constants built as literal coordinates, so a separate paragraph lists the
legacy constant tables. The inventory is cleanup evidence for
[#458](https://github.com/MGYamada/Qleisli/issues/458). It is not a check and
admits nothing.

The legacy arithmetic and its exact-work accounting are defined in
`QleisliKernel/Exact.lean`, `ExactMatrix.lean`, `ExactSparse.lean`,
`ExactCapacity.lean` and `WorkLimit.lean`. `Protocol/FiniteCodec.lean`
reads the `zeta8-dyadic-v1` matrix wire into that representation.

Lean modules outside the test tree that call `Exact.Scalar.add`, `mul`, `neg`,
`conjugate` or `phase` (14):

- `Protocol/HierarchicalFinite.lean`
- `QleisliKernel/Engineering/Pure.lean`
- `QleisliKernel/Finite.lean`
- `QleisliKernel/FiniteRestriction/Contributions.lean` and `Vector.lean`
- `QleisliKernel/Qirf/StructuralXor.lean`
- `QleisliKernel/Raw/Coefficient.lean`, `Instrument.lean`,
  `InstrumentEquality.lean`, `ProtectedEvaluation.lean` and
  `StreamedInstrument.lean`
- `QleisliKernel/SourceTypes/PhaseCoefficient.lean`
- `QleisliKernel/Target/CanonicalOpenQasmGates.lean` and `Routing.lean`

Lean modules outside the test tree that call `Exact.Matrix.compose`,
`tensor`, `adjoint` or `isometry`, or their `Work` forms (25):

- `QleisliKernel/CodeSpace.lean`, `Finite.lean` and `FiniteCarrier.lean`
- `QleisliKernel/FiniteRestriction/Check.lean`
- `QleisliKernel/Hierarchical/ControlAccess.lean`
- `QleisliKernel/Qirf/Carrier.lean`, `EngineeringOpenQasmGate.lean`,
  `EngineeringPureTensor.lean`, `NominalSector.lean`,
  `OperationIRMeaning.lean`, `PureLeaf.lean`, `PureProviderSubject.lean`,
  `RuntimeComputedUse.lean`, `RuntimeForestCode.lean`,
  `RuntimeMaterialization.lean`, `RuntimeTransformAction.lean`,
  `SectorArm.lean` and `SourceMeaningAction.lean`
- `QleisliKernel/Raw/BranchFunction.lean`, `Finite.lean`, `Instrument.lean`,
  `ProtectedEvaluation.lean` and `Workspace.lean`
- `QleisliKernel/Target/CanonicalOpenQasmPlacement.lean` and
  `CanonicalOpenQasmWorkspace.lean`

These legacy constant tables build Clifford+T constants as literal
coordinates. Checks multiply by these constants or compare against them with
exact equality:

- `QleisliKernel/Semantics/PrimitiveOperator.lean` defines `halfRoot`,
  `negativeHalfRoot` and the eighth-root `phase` table. It builds the H,
  phase and global eighth phase matrices from them.
  `QleisliKernel/Qirf/RuntimePrimitiveAction.lean` requires a reconstructed
  logical action to equal one of these matrices. `RuntimePureBody.lean` and
  `RuntimeStaticPrimitive.lean` call that check, and
  `RuntimePrimitiveSource.lean` retains its result. `OperationIRMeaning.lean`,
  `RuntimeComputedUse.lean` and `SourceMeaningOrdinary.lean` in the same
  directory read the same table.
- `QleisliKernel/Finite.lean` defines `Finite.halfRoot`. `Finite.contributions`,
  `QleisliKernel/Raw/ProtectedEvaluation.lean` and the fixed Hadamard check
  in `Protocol/HierarchicalFinite.lean` scale by it.
- `QleisliKernel/Target/CanonicalOpenQasmGates.lean` builds its expected H
  matrix from a literal root-half constant.
- `QleisliKernel/Semantics/Exact.lean` defines the legacy `Coefficient`,
  `Scalar` and `Matrix` data and the constants `Scalar.zero` and `Scalar.one`.

The `+R_3`, `+R_infty` and `+R_3-inclusion` finite selectors in
`Protocol/VerificationRequest.lean` label these same legacy checks. Each
selection carries a proof that its domain admits every legacy scalar. The
selectors do not reroute the arithmetic through the sparse carrier.

These paths already compute on the canonical sparse carrier:

- `QleisliKernel/RInfScalar.lean` defines the carrier and the checked
  conversion `checkedFromLegacy`.
- `QleisliKernel/CoefficientParadigm.lean` and
  `Protocol/ExecutionView/CheckedCoefficient.lean` admit sparse coefficient
  wires and check R₃ inclusion.
- `QleisliKernel/Hierarchical/SparseControlAccess.lean` converts each finite
  leaf with `checkedFromLegacy` and combines coefficients with sparse
  arithmetic. The leaves themselves are still read and reconstructed with
  the legacy arithmetic.
- `Protocol/ExecutionView/CheckedHierarchyCoefficient.lean` builds structural
  phases with `RInfScalar.checkedPhase`.

Rust is not an acceptance authority, but its host paths also use the legacy
representation. `src/contract/exact.rs` defines the legacy `Exact`, `Matrix`
and `Budget` types. Seventy-one other files under `src/` import that module
through `contract::exact`, a `contract::{…}` group or, inside `src/contract/`,
`super::exact` or a relative `exact::` path. `src/exact_scalar.rs` is the
sparse carrier and imports `Exact` only for its legacy conversion. The other
54 files outside test modules are:

- `src/analysis.rs`
- `src/bin/qleisli/source_plan.rs`
- `src/contract/`: `function.rs`, `instrument.rs`, `meaning.rs`, `mod.rs`
- `src/frontend/`: `instrument.rs`, `meaning.rs`, `pure.rs`, `raw_splice.rs`
- `src/frontend/compile/`: `mod.rs`, `operations.rs`, `selected.rs`
- `src/frontend/compile/lower/`: `computed_phase.rs`, `function_contract.rs`,
  `quantum_match.rs`, `transforms.rs`, `value.rs`
- `src/frontend/specialize/`: `elaborate.rs`, `lower.rs`, `meaning.rs`, `raw.rs`
- `src/frontend/specialize/lower/`: `control_access.rs`, `preservation.rs`,
  `zero_basis/native_source.rs`
- `src/frontend/specialize/raw/`: `carrier.rs`, `contracts.rs`, `meanings.rs`,
  `preservation.rs`, `preservation/access_meaning.rs`, `source_witness.rs`
- `src/interchange/`: `carrier.rs`, `codec.rs`, `engineering_instrument.rs`,
  `engineering_openqasm_gate.rs`, `engineering_pure.rs`,
  `engineering_pure_tensor.rs`, `execution_view/finite.rs`, `finite_leaf.rs`,
  `finite_matrix.rs`, `hierarchical.rs`, `hierarchical/execution.rs`,
  `mod.rs`, `native.rs`, `pure_leaf.rs`
- `src/interchange/native/`: `contracts.rs`, `ordinary_root.rs`, `qmatch.rs`,
  `reporting.rs`, `runtime_root.rs`
- `src/interop/`: `profile.rs`, `export/contracts.rs`, `export/normalization.rs`
- `src/sim/exact_zero.rs`

The remaining 16 are test modules.
