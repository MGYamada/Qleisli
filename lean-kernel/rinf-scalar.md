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

The candidate Lean `WideWire.decodeWideBytes` API for #823 reads the phase
numerator directly as a `Nat` within the wire byte budget. It uses the existing
wire version, phase and coefficient coordinate types and exact phase order.
Lean proves both byte round trips within the wide bounds. Every accepted
word-profile message produces the same ordered terms and bytes through this
API. Wide decimal conversion processes blocks of up to 18 digits. The
conversion proofs relate those operations to Lean's ordinary decimal fold and
printer, including zero padding inside a wide numeral. The native protocol and
the Rust extraction proofs currently use the
word-profile `decodeBytes` entry point. The release gate also covers wide
arithmetic, native capability selection and checked correspondence to the
executed GMP implementation.
Run the candidate proof and conformance checks with
`bash research/rinf-scalar-proof/check-wide-wire.sh`.
[#823](https://github.com/MGYamada/Qleisli/issues/823)

The candidate `WidePhase` module constructs a unit scalar from an exact signed
dyadic coordinate. Its binary search bounds divisibility probes by the input
magnitude and cancels exactly the available powers of two. The reduced
exponent is checked before forming a half turn. Lean proves the exact
whole-turn residue, validity of the returned key, and agreement with every
successful word reduction for signed 128-bit inputs. Reflection of a nonzero
key represents the negated turn and is involutive. Two successful sparse
conjugations restore the entire canonical term list. The operation keeps the
zero-phase coefficient and checks the provisional wide work budget before
reflecting any keys. The checked wire writer enforces the byte budget on the
result and has the same canonical output as the wide writer.
Pass the locally built `phase_pilot` executable from the GMP pilot as the
optional argument to `check-wide-wire.sh` to replay both native executables
against exact rational test coordinates. The replay includes the historical
sparse fixtures and emits the tested binary hashes.
[#823](https://github.com/MGYamada/Qleisli/issues/823)

The wide product aligns the keys at their common exponent. Lean proves that
each successful phase product represents the exact sum modulo one turn at
that denominator. It proves that a successful term product preserves the
exact signed coefficient after cancellation. Sparse multiplication checks the
pair count and charges the provisional wide work budget before alignment. It
reuses the ordinary sparse insertion and cancellation, then checks validity
and order on the returned terms. The optional native replay compares both
operand orders with independent rational arithmetic, including equal-key
cancellation, half-turn sign changes and typed capacity refusals.
[#823](https://github.com/MGYamada/Qleisli/issues/823)

Wide addition and subtraction merge ordered supports using `phaseOrder`.
This comparison uses leading binary positions and avoids a cross-product
whose size depends on both exponents. The merge combines coefficients at an
equal phase before narrowing and checks the support limit after cancellation.
Lean proves that each operation returns the same value or typed refusal as the
corresponding exact reference followed by wide validation. The optional native
replay compares the GMP pilot's direct additions and subtractions with
independent rational arithmetic and verifies their proposed bytes in Lean.
Minimum signed coefficients can cancel at an equal phase. An unmatched minimum
right coefficient overflows on negation and both implementations refuse it.
[#823](https://github.com/MGYamada/Qleisli/issues/823)

The [wide denotation proof](../research/rinf-scalar-denotation/WideRuntime.lean)
connects the executable signed constructor, conjugation of valid phases and
sparse arithmetic to the same fixed complex field as the production
proof. The multiplication theorem follows both accumulator loops through
insertion, coefficient replacement and cancellation. Two accepted wide byte
messages denote the same value exactly when their bytes match. The QPTL audit
compiles the new proofs and checks their transitive axiom dependencies.

The candidate `WideResult.checkOutput` accepts a proposed native response only
after decoding its canonical bytes and matching the independently computed
Lean terms. The denotation proof connects every accepted phase or arithmetic
reply to the exact complex result. The optional GMP replay submits the
actual Rust replies to this comparison and exercises incorrect, malformed and
over-budget cases. The comparison recomputes the operation and runs in the
research harness.

The executable profile admits at most 4,096 terms and 256 KiB of wire data.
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
exponents are at most three. R∞ admits every phase supported by the bounded
wire. Both allow the same dyadic coefficients. The
[legacy conversion theorem](QleisliKernel/RInfScalar.lean) gives the R₃
support bound for every successful conversion of the legacy representation.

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
