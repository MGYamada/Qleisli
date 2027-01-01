# Qleisli v0.4 specification

**Design target for v0.4.0 · Edition 2026 · 29 December 2026**

Qleisli v0.4 lets an author write a size-dependent quantum algorithm once,
state its expected behavior independently and check the resulting family
or a particular instance. A single language serves ordinary computation,
static generation and quantum programming. One typed, first-order Core
connects those uses to the independent verifier.

**Classical values are affine by default. Quantum owners are linear.**
On each path an affine binding permits at most one move. A program
must account for every live quantum owner exactly once. Only the
[eleven unrestricted primitives](#unrestricted-primitives) have runtime
`Copy`. A [static callable](#callables) can supply several operands
during elaboration. The [ownership rules](#classical-and-quantum-ownership)
apply at every width.

**A program's finite size alone cannot justify refusal.** At each
stage, assess the work and memory needed to construct, verify or
execute the requested result. Apply the
[budget for that stage](#work-and-memory-budgets).
For example, a compiler can check a compact repetition even when
executing every iteration would exceed the simulator's budget.

This chapter specifies the target for the breaking v0.4.0 transition.
It consolidates the [0.4.0 TODO issues](https://github.com/MGYamada/Qleisli/issues?q=is%3Aissue%20label%3A%220.4.0%20TODO)
and the maintainer's decisions on the surface choices identified below.
Examples use target syntax. A requirement describes what an implementation
must demonstrate before it can claim support. See the
[current production boundary](../reference/production-boundary.md) for
existing behavior and the [roadmap](https://github.com/MGYamada/Qleisli/blob/main/ROADMAP.md)
for later releases. This chapter grants no acceptance, proof admission
or release approval.

- [A register program](#a-register-program)
- [Source language and migration](#source-language-and-migration)
- [Ownership and control flow](#ownership-and-control-flow)
- [Oracle calls and exact query counts](#oracle-calls-and-exact-query-counts)
- [Specifications and evidence](#specifications-and-evidence)
- [Families and compilation](#families-and-compilation)
- [Library and qrate interfaces](#library-and-qrate-interfaces)
- [Commands and analysis](#commands-and-analysis)
- [Qualification and delivery](#qualification-and-delivery)
- [Issue coverage by stage](#issue-coverage-by-stage)

## A register program

The following program uses one definition at every admitted width.

```qli
use std::state::init0;
use std::transform::qht;
use std::measurement::measure_z;

pub channel fn sample_uniform<const n: Nat>() -> Bit<n> {
    let q = init0::<n>();
    let q = qht::<n>(q);
    measure_z::<n>(q)
}
```

1. `init0::<n>()` is an isometry. It creates one fresh `QuBit<n>`
   owner in the all-zero state with coefficient +1.
2. `qht::<n>` is a unitary. It applies `qft1` once per axis in order
   without ancillas. Its matrix entry at output `y` and input `x` is
   `2^(-n/2) (-1)^(x·y)`, using the binary inner product. It is its own
   inverse. For `n ≥ 2` this differs from the cyclic Fourier transform
   `qft::<n>`.
3. `measure_z::<n>` consumes the register. The full computational-basis
   outcome is a fresh affine `Bit<n>` with bit `i` at position `i`.
   The enclosing function returns that value by move and declares
   `channel` because it measures.

At width four, every bit string has probability 1/16. At width zero,
preparation creates one owner, the transform has scalar +1, and
readout consumes the owner and returns the unique `Bit<0>`. Check an
asymmetric input to detect reversal and an entangled input to detect a
change to the surviving reference. Reject reuse after measurement and
wrong explicit widths. Check the same transfer structurally at width
2048. Neither the empty result nor the wide result can be moved twice.

## Source language and migration

### One definition, three uses

`fn` without a quantum keyword declares a classical function. The rule
applies to private helpers, closed terms, zero-width ports, quantum
intermediates and operation parameters. Any processing of quantum data
or operations requires a quantum keyword. Infer the old effect for a
migration diagnostic only. Check the body against its declared upper
bound. An implementation with a more precise effect cannot silently
strengthen a public promise.

```qli
fn parity(a: Bit<1>, b: Bit<1>) -> Bit<1> {
    a ^ b
}
```

Resolve one typed body and its dependencies. Check transfers, loans and
cleanup before folding constants, inlining calls or erasing terms. Every
operation has one typing and evaluation rule, with separate eligibility
checks at each use.

| Use | Required evidence | Parity example |
| --- | --- | --- |
| Type computation or generation | Static arguments, permitted reductions, constructive totality and purity including cleanup, bounded deterministic work | Evaluate at known bits. Reject a runtime dependency at the caller. |
| Ordinary runtime | Executable representation, declared effects, legal uses and loans, cleanup on every exit | Return the XOR of the two inputs. Termination requires a separate argument. |
| Finite basis synthesis | Total pure map on ordered finite inputs, checked synthesis of that map, plus the enclosing operation's exact obligations | Reject the lossy two-to-one-bit map as an isometry. Check `(a,b,y) ↦ (a,b,y XOR parity(a,b))` as a reversible embedding. |

All three uses share the same [translation of classical borrowing](#borrowing-mutation-and-release)
to pure functions. A checked write through `&mut` alone adds no observable
effect. Check the surrounding computation for effects, cleanup and
termination under the rules of the requested use.

An ordinary call performs no implicit lift or measurement. A failure in
one use need not invalidate another. Direct recursion requires checked
strict descent on a static `Nat`. Runtime loops can diverge. Generation
must terminate even when it emits a description of a divergent program.
Preserve lexical scope, privacy, hygiene and source spans through generation.
Use ordinary constructive functions on typed descriptions. There is no
separate `meta fn` language, declarative macro expander or runtime-to-static
conversion.

| Source declaration | Runtime calls and loop boundary |
| --- | --- |
| `fn` | Classical calls, `loop` and `while`. No live quantum processing. |
| `oracle fn` | Classical body with checked query accounting. No runtime loop directly in the body. The lift check also inspects callees for totality and purity. |
| `unitary fn` | Unitary operations only, including admitted oracle lifts. Total. |
| `isometry fn` | Unitary and isometric operations. Total. |
| `channel fn` | All three quantum classes, admitted classical calls and all four runtime loops. May diverge. |

A classical computation fixed before runtime, such as a statically
computed angle, is permitted in a unitary or isometry after the static
checks. Neither may call a plain classical function at runtime or reach a
runtime loop transitively. The static exception excludes oracle calls.

### Breaking changes

Migrate the standard library, live corpus sources, clients, generated
signatures, formatters and diagnostics together. Preserve historical
sources and their original evidence. Reject retired forms with a
localized replacement hint in v0.4.

| Previous spelling or mechanism | v0.4 rule |
| --- | --- |
| `classical fn`, `static fn` | Use `fn` and check each use. Preserve exported synthesis obligations. |
| `observe fn`, `Observe`, `ObserveFn` | Use `channel fn`, `Channel`, `ChannelFn`. |
| `Bit`, `Bits<N>` | Use `Bit<1>`, `Bit<N>`. Recheck callers where the old `Bit` and `Bits<1>` distinction mattered. |
| v0.3.5 `Copy` exceptions for built-ins, tuples and fields | Move once, borrow for repeated reads, return the owner or compute fresh results. For a reusable decision or fixed-width integer, [convert explicitly](#unrestricted-primitives). Rename conflicting declarations. |
| `A: Basis` | Write `A: Finite`. Keep `basis q as pattern { expr }` for explicit coherent lifting. |
| Bracket parameter lists and specialization with `f[N]` | Declare `<const N: Nat>` and call `f::<N>(x)`. Supply all arguments in declaration order. |
| `qfor const` | Write `qfor static`. Use `carry mut` for an exclusive update of the carry. |
| Public `Op` and dedicated `Meaning` | Migrate to a checked callable, an independent reference and the actual access witnesses. Preserve every supported old obligation. |
| `requires n >= 1, n - 1 <= 3` | Write `requires { n >= 1 }` then `requires { n - 1 <= 3 }`. Preserve the [order of premises](#function-contracts). |
| `requires Controllable(U)` on an operation parameter | Pass the function as `f` and write [`requires { IsControllable(f) }`](#control-and-repetition). Check the selected implementation at specialization. |
| Proposed `impl` and `qimpl` | Neither spelling, a compatibility alias nor an implicit implementation registry is admitted. |
| Proposed `spec` declarations and bare preconditions | Define the independent reference with a pure `fn`. Put [`requires { P }` and `ensures { Q }`](#function-contracts) on the function being checked. Reject the old forms without aliases. |
| Primitive `h(q)` | Call `qft1(q)` directly or add [`use std::gate::h;`](#keeping-h-calls) to keep calling `h(q)`. |
| `toffoli`, `hadamard2`, `measure_z2` | Use `ccnot`, `qht::<2>` and `measure_z::<2>` with explicit tuple/register adapters as needed. |

### Finite types and notation

Use `<A: Finite, const N: Nat>` for ordered mixed parameters,
`Q<Bit<N>>` for a type application and `module::f::<A, N>(x)` for an
expression. A rigid in-scope index can appear in a family. An executable
instance needs a closed substitution. Reject missing, extra, ambiguous
or out-of-order actuals. Preserve ordinary comparisons and check bounded
specialization independently of program execution cost.

- `Q<T>` is the only quantum ownership constructor. `QuBit<N>`, `QuI<N>`
  and `QuU<N>` expand to `Q<Bit<N>>`, `Q<I<N>>` and `Q<U<N>>` before
  Core. Keep the source spelling for errors.
- `Bit<N>` represents a bit string for every natural width. Use the same
  indexed family in the frontend, Core and Lean, including at width one.
  Retire the separate singular and plural representations.
- `U<N>` and `I<N>` are distinct fixed-width integer families. Require a
  proof of `N > 0` at formation, including through aliases and substitution.
  An unconstrained `N` fails, while `K+1` suffices; a checked
  [static domain premise](#static-premises-and-signature-formation) may
  justify the width in a signature. At width one the domains
  are `{0,1}` and `{−1,0}`. Reserve `I` and `U` as keywords.
- `U<N>` ranges from 0 through `2^N−1`. Two's-complement `I<N>` ranges
  from `−2^(N−1)` through `2^(N−1)−1`. Check literal range and require
  explicit conversions. Addition, subtraction and multiplication wrap modulo
  `2^N`. Checked variants such as `checked_add` return `Option` to expose
  overflow.
- Integer division `/` and remainder `%` take only a static divisor that
  is positive by the width-formation rule, such as `x / 4` or `x % N` with
  `N > 0` proved, and that lies in the dividend type's range, checked like
  a literal. Reject any other divisor at check time, so the operation
  stays total, can be synthesized and returns values of the dividend's
  type: for `x: I<8>`, reject `x % 256`, as Rust rejects `256` as an `i8`.
  Rounding is Euclidean, as for `Nat`: `x = d·q + r` with `0 ≤ r < d`, so
  `−5 / 3 = −2` and `−5 % 3 = 1`. Division by a runtime divisor belongs
  to v0.5.0.
- `Vector<T,N>` and `Matrix<T,M,N>` have fixed rank and static extents.
  `QuVector` and `QuMatrix` own the corresponding whole shape. Use
  zero-based, column-major coordinates, with offset `row + M * column`.
  A 2 by 3 matrix visits `(0,0), (1,0), (0,1), (1,1), (0,2), (1,2)`.
  Zero extents give no valid coordinates. An empty quantum shape retains
  its logical owner. Equal storage width permits no implicit reshaping.
  Arbitrary-rank `Array` is later work.
- A module-level, closed, non-generic `type` alias normalizes transparently.
  Reject cycles and visibility leaks. A single-field classical declaration
  such as `struct Phase(Bit<1>);` creates a distinct type with explicit
  construction and visible-field projection. It grants no quantum access
  or automatic basis admission.

### Unrestricted primitives

Use an unrestricted primitive to pass the same decision or integer to
several functions. Only the eleven types below have built-in `Copy`.
Each primitive and its affine counterpart share the same values and
ordered basis labels. The checker distinguishes them even when they
share a bit layout.

| Affine type | Unrestricted type | Convert to the primitive | Construct a fresh affine value |
| --- | --- | --- | --- |
| `Bit<1>` | `Bool` | `Bool::from(b)` | `Bit::<1>::from(flag)` |
| `U<W>` | `U8`, `U16`, `U32`, `U64`, `U128` | `U32::from(x)` for width 32 | `U::<32>::from(y)` |
| `I<W>` | `I8`, `I16`, `I32`, `I64`, `I128` | `I32::from(x)` for width 32 | `I::<32>::from(y)` |

In each integer row the suffix must equal the width `W`. Match the
signedness too. These built-in `from` operations preserve the bits and
the value. They require no trait. The checker rejects implicit conversions,
including at bindings, calls, returns and joins.

```qli
fn divrem(x: U<32>) -> (U32, U32) {
    let y = U32::from(x);
    (y / 4, y % 4)
}

fn reuse(m: Bit<1>) -> (Bit<1>, Bit<1>) {
    let flag = Bool::from(m);
    (Bit::<1>::from(flag), Bit::<1>::from(flag))
}
```

Each conversion evaluates its argument once. The forward call moves
`x` or `m`. Each reverse call copies the primitive and produces a fresh
affine value. Both round trips preserve the value. Neither restores
a moved binding.

`Bool` interprets zero as false and one as true. If `m` comes from
`measure_z::<1>`, both outputs of `reuse` report the same observation.
The conversion preserves its runtime dependence and measurement history.
No conversion in this table accepts a quantum owner.

The integer primitives follow the [indexed arithmetic rules](#finite-types-and-notation)
for ranges, signed representation, overflow and Euclidean division by a
positive static divisor. Word results keep the primitive type. A checked
operation returning `Option<U32>` produces an affine enum.

### Exact phase literals

Evaluate the two static expressions in `phase::<j,d>(q)` as natural
numbers. Require `j < 2^d` before reduction. Equivalently, the bit
length of `j` must be at most `d`, counting zero as having length zero.
This comparison avoids constructing `2^d`.

`phase::<0x1p-3>(q)` uses one closed literal in turns. Both denote
`diag(1, exp(2πit))`, with `t = j/2^d` or `t = s·2^e`. The literal
grammar is `-?0x[0-9A-Fa-f]+p[+-]?[0-9]+` with hexadecimal integer
significand and decimal exponent. It applies only to the resolved
primitive. Preserve shadowing, the original bytes and their span.

Use arbitrary-precision integers for literal operands and phase
numerators. Reduce the one-literal form modulo one for generated source.
Print zero as `0x0p0` and other residues as `0xnp-k` for odd lowercase
hexadecimal `n` and decimal `k`. Reparse generated output canonically,
including numerators wider than 128 bits. Lean independently reconstructs
the exact turn from the original source and checks the artifact and
selected coefficient domain.

#### Phase precision and budgets

Remove the finite and legacy `k <= 8` cutoff and replace the hierarchy's
`k <= 1000000` ceiling with finite work and memory budgets. Neither
the written nor the reduced denominator exponent has a fixed cutoff.
For both phase forms, charge for input bytes, integer storage,
normalization, sparse arithmetic and transport. Rust and Lean independently
check the same costs before expensive work or allocation. Preserve
earlier wire formats under their original versions. A typed capacity
refusal reports the stage, counter, limit, requested amount and source span.

Decide domain membership for each gate after reducing its turn and
before combining rotations. In R₃ the reduced denominator must divide
eight. Thus `phase::<64,9>` gives one eighth even though the written
exponent is nine. Increasing a budget cannot admit a sixteenth turn there.
The following cases assume sufficient budgets.

| Phase arguments | R₃ | R∞ |
| --- | --- | --- |
| `0x8p-6`, `0x1p-3`, `1,3` or `64,9` | Accept one eighth | Accept one eighth |
| `0x1p-4` or `1,4` | Report `coefficient_domain` at the phase | Accept one sixteenth |
| `1,9` or `0x1p-1000001` | Report `coefficient_domain` at the phase | Accept the exact written turn |
| `512,9` | Reject the out-of-range numerator | Reject the out-of-range numerator |

#### Exact phases in function contracts

The eighth-root coefficients of the finite matrix checker cannot
represent a primitive sixteenth root of unity. In R∞ use sparse exact
coefficients for matrix entries and arithmetic throughout contract
checking. Preserve the exact embedding of the earlier coefficients.
Lean must check the operator equation on the original implementation
and reference, including phase. Rounding, sampling and equality up to
global phase cannot establish this equation.

Exercise the pure `apply_contract(implementation, reference, q)` on
one qubit. The implementation applies `phase::<0x1p-4>` once. The
reference applies `phase::<1,5>` twice on the same wire. In R∞ require
acceptance of the common operator `diag(1, exp(2πi/16))`. Replace the
reference with one `phase::<1,3>` and require an equation failure.
In R₃ test the sixteenth turn separately and retain the eighth-turn
positive control.

### Ordinary expressions and modules

Use Rust conventions when they preserve Qleisli's existing checks.
Each form below elaborates through the common operation rules.

| Form | Elaboration and restrictions |
| --- | --- |
| `let x: T = e;` and value blocks | Check the exact ordinary type, preserve evaluation order and take the tail expression as the result. A block used as an expression cannot contain an early `return`. |
| `if b { e } else { f }` | Check a `Bit<1>` or `Bool` decision and equal result types. Evaluate only the selected arm. Use the same conditional and [guard rules](#reading-a-guard) for static computation, runtime and finite basis synthesis. Check ownership before folding the guard. |
| `match` | Check disjoint, exhaustive arms for ordinary `Bit<1>` literals `0` and `1` or finite nominal enums. A by-value match consumes the scrutinee once. Bind the selected payload in declared order with its own usage rule. Preserve variant identity and measurement history. |
| `if let PAT = e { ... } else { ... }` | Evaluate `e` once and lower to an ordinary enum match with an explicit fallback. No coherent pattern extensions or implicit readout. |
| `!a`, `a & b`, `a ^ b`, `==`, `!=` | Use Boolean negation, eager AND, XOR and equality tests on `Bit<1>` or `Bool`. Operands must agree in type. The result has that type. Use Rust precedence in the order shown, equality and inequality at the same level. Evaluate operands left to right. Preserve the word operators. Prefix `&` borrows. No short-circuit extension. |
| `T { field }` | Resolve as `T { field: field }` in lexical scope. Check visibility, exact nominal type and missing or repeated fields even when mixed with explicit fields. |
| `use path::item as local;` | Also allow aliases inside grouped imports. Bind the local spelling to the original declaration, preserve the written span, reject collisions and never retry a failing call under another name. |
| `pub(qrate)` | Restrict named functions to the same resolved qrate instance. Directory, alias or package-name equality cannot grant access. Imports and reexports cannot widen it. |

Allow a final comma in arguments, parameters, generic lists, record
fields and tuple forms. An extra empty item is invalid. Preserve the
difference between grouping `(x)`, a singleton `(x,)` and unit `()`
in parsing, typing, patterns and formatting.

#### Integer comparisons

In ordinary expressions, `==`, `!=`, `<`, `<=`, `>` and `>=` on integers
return `Bool`. The result can be bound, passed and reused in all
[three uses](#one-definition-three-uses). Compare numeric values in
the signed or unsigned order of the operands.

Require the same resolved integer type on both sides after alias
expansion and substitution. Allow `U<N>`, `I<N>` and the ten
[unrestricted integer types](#unrestricted-primitives). Check a literal
such as `0` against the other operand's type and range. Reject mixed
widths, different signedness and `U<32>` against `U32` without an
explicit conversion. Equality and disequality on two `Bit<1>` values
return `Bit<1>`. Those on two `Bool` values return `Bool`.

```qli
fn reuse_test(x: U32) -> U32 {
    let b: Bool = x > 0;
    let a: U32 = if b { 1 } else { 0 };
    if b { a } else { 0 }
}
```

Evaluate each operand once, left to right, by value, even in a guard.
The test copies `x: U32`. With `x: U<32>` it moves `x`. Both uses of
`b` succeed, but a subsequent use of the moved `x` fails. To compare
repeatedly, convert once with `let y = U32::from(x);` and use `y`.
Retaining the indexed owner requires a checked read through a loan.
The operators introduce no implicit borrow or quantum readout.

### Callables

The common type is `Fn<S,T>`. Keep the exact domain and result trees,
usage, stage, latent call effect, static provider identity and required
laws. `S -> T` abbreviates the same arrow. `UnitaryFn`, `IsometryFn`
and `ChannelFn` abbreviate the corresponding modifier on `Fn`. A
quantum operation parameter needs its checked modifier.

```qli
pub unitary fn twice<A: Finite>(
    f: Unitary<Fn<Q<A>, Q<A>>>,
    x: Q<A>,
) -> Q<A> {
    let x = f(x);
    f(x)
}
```

A named unitary function used as a value already has its checked
refinement. Invoking the resolved provider leaves it available for the
second call, which consumes the quantum owner returned by the first.
An isometry satisfies `V†V = I`. A unitary also satisfies `VV† = I`. A checked
value can be used at a weaker requirement in the order
`Unitary ≤ Isometry ≤ Channel` with identical ports and ownership.
The reverse direction requires independent evidence. Calling a classical
function inside a channel grants it no quantum refinement.

Pass and return statically identified functions, explicit data and
independent typed lambdas such as `|x: Bit<1>| -> Bit<1> { x }`.
Quantum lambdas carry their effect keyword. Reject lexical captures,
including through inner lambdas, `move` closures, live owners in an
environment, dynamic selection, callable loop state and unbounded
specialization. Existing scoped block binders are distinct from
lambdas. Mathematical variables in a proof or static abstraction do
not create runtime captures.

Resolve provider-dependent access at specialization. Erase all callable
values and indirect calls, including those inside results and aggregates,
before first-order execution. Preserve argument evaluation order and
multiplicity, phases, owner use, evidence and expansion provenance.
Refuse residual functions and report the binding work limit when an
expansion exceeds capacity.

`compose(f,g)` applies `g` first, then `f`. Match the intermediate
type exactly. On one product owner `Q<(A,C)>`, `tensor(f,g)` applies
`f` to the first factor and `g` to the second. It returns one owner
`Q<(B,D)>`. Start with the checked unitary
tensor profile. In either rule combine the public effects by their
least upper bound. For two resolved names `compose::<f,g>` and
`tensor::<f,g>` pass those names as callable operands. More factors
require explicit nesting. Test `XZ` against `ZX` including the sign,
and `X ⊗ Z` against `Z ⊗ X` on ordered and entangled inputs. A
tensor of operators performs neither a joint measurement nor time
evolution. The library namespace and admission require review.

A **static callable** is a capture-free, transitively query-free function
description whose provider resolves statically at each closed specialization.
The checker must be able to erase it before first-order Core. A parameter,
local binding or returned function that meets these conditions can supply
any number of callable operands, including by value. Check eligibility
and all source uses before erasure.

```qli
let xx = tensor::<x, x>;
let xxxx = tensor(xx, xx);
```

Evaluate the producer of `xx` once. Applying `xxxx` applies `xx` once
on each factor and accounts for four applications of
`x`. Check access, ordered ports, phase, effects and resources at each
use. Reuse gives no `Copy` permission to a runtime value, an enclosing
aggregate or a witness. It cannot repeat a producer's effects, restore
a moved argument or duplicate a quantum owner.

Two restrictions apply even to statically known providers.
[Returned references](#returned-references) require a direct named call.
Control with an identity arm and repeated application by `power` require
an [endomorphism](#control-and-repetition) on the target interface.

## Ownership and control flow

### Classical and quantum ownership

Determine usage from the resolved source type after expanding transparent
aliases. This rule applies to parameters, locals, fields and results in
user programs, libraries and generated source. Neither the producer of a
value nor its storage layout determines permission to copy it. No user
attribute, derive, trait or implementation can grant `Copy`.

| Value | Obligation on each execution path |
| --- | --- |
| [Unrestricted primitive](#unrestricted-primitives) | Zero or more uses. A by-value argument copies the primitive and leaves its binding available. |
| [Static callable](#callables) | Reuse the description during elaboration. Each invocation accounts for its own inputs and outputs. |
| `Unit`, `Bit<N>`, `I<N>`, `U<N>` and measurement results | At most one consuming use of the current binding. This includes `Bit<0>`, `Bit<1>` and `Bit<2048>`. |
| Classical tuple, record, newtype, enum, vector or matrix | Affine even with only unrestricted fields, no fields or a single possible value. A pending cleanup duty follows the value through every move. |
| Generic parameter | Check the body under its declared constraints. `A: Finite` grants no copying permission, even at a later `Bool` specialization. |
| `Q<T>` | Transfer, return or explicitly consume the owner exactly once, including `Q<Unit>` and `QuBit<0>`. Carry every survivor forward on a continuing edge. |
| Mixed product such as `(Bit<1>, Q<Unit>)` | The ordinary bit may go unused. Account for the quantum component exactly once. |

An unrestricted binding permits both weakening and contraction. An
affine binding permits weakening subject to cleanup. A live quantum
owner permits neither. These rules govern source uses independently
of physical memory traffic.

For example, a call to an identity function with a `U32` argument
copies the argument at the call site. The generic body can only use
the permissions in its signature. Specializing `U<N>` at `N = 32`
produces `U<32>`, which moves on a by-value call.

A move transfers ownership to the recipient and invalidates the old
binding. Track by-value arguments, operands, bindings, construction,
destructuring, field projections and returns. Moving an affine field
prevents both a second extraction and use of the old record as a whole.
Full support for partial moves is outside this requirement.

An accessible unrestricted field can be copied while the record is
available. Accept `(t.valid, t.valid, t)` for a visible `valid: Bool`
field and reject it for `valid: Bit<1>`. Reject `(t, t)` and reads
through a moved record in both cases.

Check the following functions separately in all three classical uses.

```qli
// Reject the second move of b.
fn duplicate(b: Bit<1>) -> (Bit<1>, Bit<1>) {
    (b, b)
}

// Accept one decision and two fresh results.
fn fanout(b: Bit<1>) -> (Bit<1>, Bit<1>) {
    if b { (1, 1) } else { (0, 0) }
}
```

Each literal constructs a fresh value. Repeated references to a static
index such as `N` consume no term. Reject `b ^ b` and `b xor b` even
when simplification would give zero. Likewise, `(x / 4, x % 4)` uses
one `U<8>` dividend twice. The repeated static divisor is legal.
Check the finite map of `fanout` under the usual synthesis conditions.
It gives no permission to duplicate an arbitrary owner or a quantum state.

Check mutually exclusive arms separately. In `if b { x } else { x }`
with a separate affine input `x`, only the selected arm moves `x`. A later use
requires availability on **every continuing path**. Even a move in
just one continuing arm prevents reuse after the join. A returning
arm contributes no edge to the join.
Apply this rule to `match` and `if let` as well. Check compatible
cleanup duties and the full linear quantum interface at each join.

### Shape, order and phase

The unconsumed quantum frame survives intact. Record fresh logical
identities even when a port has zero wires. Measurement consumes the
measured owner. Leaving its classical result unused preserves the
measurement history and channel effect. Discard explicitly traces out
a quantum owner. Separate owners can be entangled. Check the complete
live frame in both arms and at every join.

| Operation | Effect on the interface |
| --- | --- |
| Destructure a tuple | Consume a product of values. A pattern cannot open one `Q<T>`. |
| `split`, `join` | Explicit inverse maps between `Q<(A,B)>` and `(Q<A>,Q<B>)`. Preserve correlations with every reference. |
| Pack, unpack | Change basis labels using `(x,y) ↦ x + 2^M y` for widths `(M,N)`. The coherent lift keeps one owner. To obtain two owners, unpack and then split. |
| Reassociate, wrap, unwrap or remove a unit | Apply the explicit structural isomorphism at phase +1. A permutation changes positions even when the component types agree. |

A flat triple, either nested pair, a singleton and its element retain
their declared shapes. Check singleton round trips, the associator
pentagon, the unit triangle and both paths of regrouping. Include the
six-wire Shor 35 permutation as a full regression outside this book.
For packing, `(1,2)` at widths `(1,2)` maps to 5. Test zero widths
on either side and reject an undetermined split.

`Bit<0>` and `Unit` each have one value and have distinct types. Converting
between them needs an explicit bijection, also at the quantum boundary.
A scalar −1 on a zero-wire target is observable under coherent control.
With a positive control, +1 induces identity and −1 induces Z. Compare
on a superposed control. Width, output probabilities and channel equality
alone cannot establish this distinction.

### Borrowing, mutation and release

**All classical borrowing is syntactic sugar for pure functions.**
This includes local loans, parameters, dereferences, reborrows and
returned references. Check access on the source, then pass ordinary
values through pure functions. Evaluate each argument once in source
order. The following equations show the caller's data flow. The names
ending in `_core` are illustrative. Here `x0` and `x1` are successive
bindings of one owner.

| Source | Pure data flow | After the loan |
| --- | --- | --- |
| `let n = inspect(&x);` | `(x1, n) = inspect_core(x0)` | Recover the unchanged owner with `x1 = x0`. |
| `let y = update(&mut x);` | `(x1, y) = update_core(x0)` | Keep both the updated state and the ordinary result. |
| `increment(&mut x);` | `x1 = increment_core(x0)` | Omit the unit result and install the update once. |

Shared loans permit overlapping reads and exclude writes and moves.
For `compare(&x, &x)` on affine `x`, pass one owner through both reads.
Lowering this to two by-value arguments `compare_core(x0, x0)` would
duplicate the owner. An exclusive loan prevents conflicting access
until last use, including copies through the original binding.
Reject classical borrowing of any value containing a live quantum owner.

For a helper that only inspects its input, two calls to `inspect(&x)`
may precede one move of `x` after the loans end. A reference returned
by `view(&x)` keeps the loan active through its last use. Neither kind
of loan permits moving the referent out through `*r`. Reject
`fn steal(r: &Bit<1>) -> Bit<1> { *r }` and its exclusive counterpart.

#### Reading a guard

Use the same decision rule in `if`, `while` and `qwhile`. A `Bool`
guard copies its value at each test. After `let flag = Bool::from(m);`,
both `flag` and `!flag` can be tested repeatedly. The conversion
consumes `m` once. Copying a decision never repeats its producer.

An owned `Bit<1>` used as the condition moves once. Ordinary `!b`
consumes `b` and produces a fresh decision. To keep the input,
borrow it explicitly.
In guard position `*r` tests the bit through a live `&Bit<1>` or a
shared reborrow of `&mut Bit<1>`. Evaluate the place once and leave
the referent in place. This permission applies only to the test.

```qli
fn pending(r: &Bit<1>) -> Bit<1>
    ensures { result == !r.now }
{
    if *r { 0 } else { 1 }
}
```

Both arms construct fresh results. In `pending(&b)` the temporary
loan ends before dispatch on the result. Other live loans keep their
own last uses. Check calls and eager operands by their usual modes
even inside a guard. For `r: &Bit<1>` reject `*r` as a by-value result
and `Bool::from(*r)`. For `b: Bit<1>` reject `b ^ b` as a condition.
A loop must supply an available value at every retest.

#### Returned references

In v0.4 a call returning a reference must directly name its resolved
function. Given `fn view(x: &Bit<1>) -> &Bit<1> { x }`, accept
`view(&b)`. An import alias for that declaration also names it
directly. Reject `let f = view; let r = f(&b);` at the call even
if specialization can recover `view`. Check this before erasing
callables, including for loans nested in result types.

Derive exactly one eligible input from the signature before checking
the body. Reject ambiguity even when the body always returns its first
argument. Locals, temporaries and named lifetimes cannot supply the
origin. Verify every return path, including reborrows. Export and
validate the result position, input position and access mode for the
resolved provider. Keep the originating loan live through the last use
of the result.

For an input state `S` and a selected part `T`, use the following pure
functions to describe access.

- A shared result `&T` uses a projection `get : S → T` for reads. The
  projection grants no permission to move the part out of its owner.
- An exclusive result `&mut T` uses a lens, a pair of functions
  `get : S → T` and `put : (S, T) → S`. At last use, write the final
  value back exactly once and preserve the rest of the input. A nested
  reborrow returns its update to the enclosing loan first.

```qli
fn slot(x: &mut Bit<1>) -> &mut Bit<1> { x }

fn set_one(input: Bit<1>) -> Bit<1> {
    let mut b: Bit<1> = input;
    let r = slot(&mut b);
    *r = 1;
    b
}
```

Here `slot` selects the whole bit. The assignment is the last use of
`r`, so the tail expression moves the updated `b`. Moving `b` before
the assignment would conflict with the live loan.

**Preserve affine ownership when lowering a lens.** The equation
`s1 = put(s, update(get(s)))` describes the mathematical result.
If `get` consumes `s` by value, passing `s` by value to `put` would
use a moved binding. One valid lowering decomposes the owner once.
The following pseudocode illustrates the internal data flow.

```text
(part, rest) = decompose(s)
updated = update(part)
s1 = rebuild(rest, updated)
```

The original `s` is unavailable after decomposition. Keep the untouched
remainder in `rest` without retaining a second owner of `part`. At last
use, rebuild once from `rest` and `updated`. For `slot` the remainder
is empty. Equivalent lowerings must preserve the same ownership and
cleanup obligations. This translation grants no partial moves in source.
This final write-back determines [`x.new` in a contract](#values-in-a-contract).

#### Mutation and release

Allow initialized classical `let mut` locals, whole-local assignment
and writes through eligible exclusive references. In `x = step(x)`,
evaluate the right side once, pass the old value to `step` by its
usage rule and store the result in `x`. Accept `x = x + x` for `U32`
and reject it for `U<32>`. Type-check the result exactly. Reject field
or compound updates and replacement of a live cleanup-bearing value,
including through `*r`. A classical statement
`return e;` evaluates the result before cleanup. It cannot escape a
quantum function or value block.

Distinguish four operations.

- `std::classical::drop` takes its argument by value. It consumes an
  affine binding or a copy of an unrestricted primitive. It may forget an ordinary
  value only when no contained resource owes cleanup and no quantum
  owner is present. Such a value may also leave scope unused.
- Classical RAII requires explicit opt-in to a statically identified,
  total, non-failing resource-local release. Declare its effects. Move
  obligations with whole values, require compatible continuing branches
  and release all other initialized resources once in reverse initialization
  order on each exit. Last use of a loan does not advance cleanup.
  Reject arbitrary callbacks, hidden effects and general `Drop`.
  Compare an unused bit with an unused resource wrapper. Only the
  wrapper requires release. Identify unsupported integrations separately
  from a successful model test.
- Coherent cleanup restores a clean ancilla to its specified pure state
  for every input and reference. Dirty workspace must recover its
  unknown state and correlations. Ending access proves neither property.
- Quantum discard requires an explicit channel operation. No lifetime
  rule inserts it or automatically uncomputes a live owner.

### Scoped views and finite iteration

**Every `excl` and `ctrl` access is syntactic sugar for explicit
linear owner flow and a checked coherent operation.** Eliminate both
forms during elaboration. They introduce no executable reference,
independent owner, Core primitive or trusted acceptance rule.

For a statically resolved named call use `excl q[i]` or `excl q[i..j]`
for an exclusive target and `ctrl q[i]` for a coherent control.
Indices are static and zero-based. Evaluate arguments once in source
order and resolve every view against the original axes. Ranges are
half-open and nonempty. Check bounds, ordered port widths and
simultaneous disjointness before lowering.

An exclusive root must be `let mut`, a `mut` parameter or a `carry mut`
binding. A control-only root needs no mutation permission.

A view lasts for one call. Reject stored or returned views, overlap,
unproved disjointness, implicit broadcasting and assignment to a
quantum place. A statement can return `()` while Core passes each
root owner through the complete call exactly once. Ending access
restores permission to use the updated owner. It proves no restoration
of the input state or workspace and releases no qubits.

Retain the source span, root, ordered axes, port role and provider
evidence for each view. Lean must independently check their correspondence
to the explicit Core operations. A valid operation on the wrong axis
would otherwise pass a check of the output alone.

#### Classical and quantum access

Compare [classical state passing](#borrowing-mutation-and-release)
with a width-preserving unitary call. Classical values combine by
Cartesian product. Quantum state spaces combine by tensor product,
which also accommodates entangled states.

| Classical access | Quantum access | What the call preserves |
| --- | --- | --- |
| `&mut` updates a selected part of a value | `excl` lets the checked operation act on selected target axes | The enclosing owner and the untouched part. On the quantum side every observable supported outside the operation's footprint is fixed. |
| `&` can supply a label for `(c, x) ↦ (c, f_c(x))` | `ctrl` routes a coherent control to an authorized port | The classical label or the corresponding quantum basis sectors. Relative phases and correlations can change. |

#### Exclusive targets

Let `P` gather the selected axes in the provider's port order followed
by the untouched axes `R`. Apply the checked unitary `U` and undo the
permutation. The complete operator on the register is

```text
W = P† (U ⊗ I_R) P
```

For `qft1(excl q[i]);`, take `U = H` and gather axis `i` first.
Applying `P†` restores the axis order while retaining the effect of `H`.
This is the quantum counterpart of decomposing a value, updating the
selected part and rebuilding it. The permutation rearranges tensor
factors without extracting independent states. For every external
reference `E`, require the exact joint action `W ⊗ I_E`. Logical
routing gives no bound on physical routing cost.

#### Coherent controls

For a call with a control and a target, gather both in port order.
Write `Π_c = |c⟩⟨c|` for the computational-basis projectors on the
control. For unitary blocks `U_c`, use the following operator `V` in
place of `U` in the preceding formula.

```text
V = Σ_c Π_c ⊗ U_c
V† (Π_c ⊗ I) V = Π_c ⊗ I    for every c
```

For one positive control, `V = Π_0 ⊗ I + Π_1 ⊗ U` with exact +1
identity in the zero sector. In particular, `V† (Z ⊗ I) V = Z ⊗ I`.
The general sum describes the sector law. It grants no additional
control ports. The selected provider must supply the exact operation
and [access evidence](#what-is-being-checked). Writing `ctrl` cannot
turn an ordinary gate into a controlled gate or establish
`Controllable` from unitarity.

For example, suppose `q` is a mutable two-axis register and the named
provider `flip_if` implements a checked controlled-X. For the call
`flip_if(ctrl q[0], excl q[1]);`, write the control factor first.

```text
CNOT (|+⟩ ⊗ |−⟩) = |−⟩ ⊗ |−⟩
CNOT (|+⟩ ⊗ |0⟩) = (|00⟩ + |11⟩) / √2
```

The first input shows phase kickback. The second produces entanglement.
The control's basis probabilities stay fixed in both examples while
its reduced state changes. Replacing coherent control with measurement
and a classical branch would destroy the interference.

#### Finite iteration

```qli
unitary fn across<const n: Nat>(q: QuBit<n>) -> QuBit<n> {
    qfor static i in 0..n carry mut reg = q {
        qft1(excl reg[i]);
    }
}
```

For `qfor static` with a single `carry mut` binding, falling through
means `yield reg;` here. Compare the two forms exactly. Plain `carry`
requires an explicit yield and cannot serve as an exclusive root.
An empty iteration returns the initial carry. `for static` handles
classical static iteration. A finite static coordinate or bond sequence
defines visit order. Repeated visits in different iterations are legal.
Test horizontal and vertical bonds on a nonsquare lattice, including
empty and out-of-range cases. No automatic parallelization follows
from disjointness.

Static coordinates may occur in several bounds. Check transfers of
owned inputs across all iterations before unrolling. A later iteration
needs an available input, a returned owner or a fresh replacement.
Each `qfor static` iteration may use the same enclosing static callable.
For repeated application to one register, carry only the register owner.
The loop cannot carry a function value.

Inline applied operations on views, `let static`, nested range extensions
and tuple carry for `qfor static` are proposals. The degree-three
QSVT and two-dimensional Hamiltonian examples exercise design choices
without requiring a v0.4 QSVT library implementation.

### Runtime loops

All four forms lower to finite Core nodes with an explicit header,
guard where applicable, back edge and exit interface.

| Form | Continuation | Exit |
| --- | --- | --- |
| `loop { ... }` | Fall through or `continue;` | `break;` yields `Unit`. |
| `while condition { ... }` | Recheck the classical condition after each continuation. | False condition or `break;` yields `Unit`. |
| `qloop carry s = initial { ... }` | `yield next;` transfers the complete next carry. | `qbreak value;` transfers the complete result. |
| `qwhile condition carry s = initial { ... }` | Bind the carry before evaluating the classical condition at each header. | False condition returns the current carry. `qbreak value;` exits explicitly. |

Ordinary `break;` and `continue;` target the innermost classical
loop. Neither carries quantum state. Reject labels, value-bearing
`break` and transfers across a quantum carry boundary. The two
quantum forms accept a single binder or an irrefutable tuple of
distinct names, including a classical flag. The adopted forms use plain
`carry` and require an explicit `yield` on every continuing path.
Whether to extend `carry mut` and its implicit trailing `yield` to
`qloop` and `qwhile` is
[undecided](#runtime-loop-carry).

Check every back edge, including `continue`, and every exit. A move
in one iteration invalidates the old binding in the next. Use
[`pending`](#reading-a-guard) to test the carried bit. Its loan ends
before entering the body or returning the carry. Writing `!done` here
would consume the carried `Bit<1>` needed on the false edge.

```qli
let (done, q) = qwhile pending(&done) carry (done, reg) = (0, q) {
    let (next_done, next_reg) = attempt(reg);
    yield (next_done, next_reg);
};
```

Here `attempt` must lawfully produce a fresh classical decision and a
surviving or restored owner. The old flag may go unused. A false guard
returns the current product unchanged, including the initial product
if the first test fails. A `qbreak` targets the innermost quantum runtime
loop and transfers the complete ordered result of the carry type once.
Check that each replacement accounts for the original owner. A taken
exit has no fallthrough and cannot also execute `yield`.
Check all branch exits for missing or duplicated owners, mismatched
shape, outstanding loans and restoration duties. Reject `qbreak` from
static iteration, across coherent arms or with a live quantum guard.
Coherent `qwhile` and runtime `for` or `qfor` are outside v0.4.0.

A `Channel` denotes a completely positive, trace-nonincreasing
classical-quantum map. Preserve the unnormalized map for each classical
outcome and all surviving owners. Only nontermination can account for
a trace deficit. An argument for termination is needed to claim trace
preservation. Reject implicit postselection and renormalization.

For the finite measurement-controlled model let `E` be the exit
operation and `T` the continuing operation, including the body step.
With right-to-left composition, the terminating output through `k`
opportunities is

```text
W₀ = 0
Wₖ₊₁ = E + Wₖ ∘ T
W = supₖ Wₖ
```

One opportunity starts at the header. In `qwhile` a false test exits
immediately. A body that yields a success flag needs the next
header to observe it. A `qbreak` exits in the current opportunity.
The [distillation fixture](#required-checks) counts attempts separately.

The model must establish lawful branch accounting, initialization and
preservation of the live frame, including [inductive contract obligations](#using-loop-invariants-to-prove-contracts),
monotonicity, boundedness, continuity
and the least fixed point in the applicable order. Track unfinished
mass separately. A cutoff yields no successful return. An arbitrary
infinite sequence of coherent powers need not converge. Almost-sure
termination alone gives no finite worst-case cost.

## Oracle calls and exact query counts

`oracle fn` marks a visible, checked classical definition. Reserve
`oracle` in every identifier position, including module and qrate names.
A named first-order function declares its per-oracle counts after the
result type and any [contract clauses](#function-contracts). An omitted
`queries(...)` clause declares zero.

```qli
oracle fn marked(x: Bit<1>) -> Bit<1> {
    x
}

unitary fn mark(q: QuBit<1>) -> QuBit<1> queries(marked = 1) {
    phase_oracle(marked, q)
}
```

Both standard lifts are compiler-known forms declared in the library.
Resolve `f` statically as an oracle name. The operand is never a
callable value. Require a total, pure, exactly synthesized map `f: A → B`
with ordered finite ports and zero nested query counts at that
specialization.

| Public form | Exact action | Extra condition |
| --- | --- | --- |
| `bit_oracle(f, x, y)` | `(x,y) ↦ (x, y XOR f(x))` on basis states | The entire output encoding supports the required XOR. |
| `phase_oracle(f, x)` | Multiply basis state `x` by `(−1)^f(x)`. | The elaborated result is exactly `Bit<1>`. |

For `phase_oracle`, a predicate that computes a `Bool` must explicitly
return `Bit::<1>::from(flag)` with result type `Bit<1>`. Two calls to
an oracle on the same `U32` input count as two queries. Copying the
primitive result of one call leaves its count at one.

### Preconditions for a coherent lift

Fix the static arguments and discharge the static premises. Let `A`
be the whole ordered input basis of the specialized oracle, including
the initial values of borrowed inputs. Let `P` be the conjunction of
the specialized value preconditions. A direct classical call on `a` needs
`P(a)`. Both `bit_oracle` and `phase_oracle` require a checked proof of
**`∀ a : A, P(a)`** before lifting. Never filter the declared basis
by the precondition. The lift must act on arbitrary
superpositions, including inputs entangled with a reference.

```qli
oracle fn only_one(x: Bit<1>) -> Bit<1>
    requires { x == 1 }
{
    x
}
```

Accept the classical call `only_one(1)`. Reject `only_one(0)` and both
standard lifts of `only_one`. The basis input `0` violates the premise
even if a particular caller prepares only `1`. A proof about the support
of one state cannot discharge the full-domain obligation. v0.4.0 has
no implicit restriction to a promise subspace or default action outside
it. A proved size guard such as `n >= 1` at `n = 2` is compatible with
either lift, subject to the usual synthesis and output checks.

### Ordered result of a lift

Take the input data in parameter order. A shared argument contributes
only to the input. For each exclusive argument include its final value,
even when unchanged. List those values `u₁, …, uₖ` in parameter order,
regardless of write order. Let `r` be the ordinary result of type `R`.
The finite map and its exported synthesis contract use this output tree
after normalizing transparent type aliases.

| Exclusive arguments | Ordinary result | Output |
| --- | --- | --- |
| None | Any `R` | `r` |
| One | `Unit` | `u₁` |
| Two or more | `Unit` | `(u₁, …, uₖ)` |
| One or more | Any other `R` | `(u₁, …, uₖ, r)` |

Only the ordinary `Unit` result is omitted when updates are present.
Keep a tuple result as one final field. Preserve `Bit<0>` and all
update slots, including `Unit`. Use the explicit unit map when
lowering. This convention leaves the source return type unchanged.

```qli
oracle fn update(a: &mut Bit<1>, b: &mut Bit<1>) -> Bit<1> {
    *b = 1;
    *a = 0;
    0
}
```

On an all-zero target, the bit lift writes `(0, 1, 0)` in that order.
Reversing the two assignments gives the same result. Reject the phase
lift. A single `&mut Bit<1>` and an ordinary `Unit` result instead give
one bit, eligible for the phase lift subject to the other checks. Use
that updated bit for the sign while preserving the input register.

### Counts on returns and prefixes

Fix the static arguments and let `G` be the declared vector. Every
normal return, including an early return, must have source count `G`.
Every finite execution prefix must have count at most `G` in each
coordinate, including on a divergent path. Charge a direct oracle call
on entry after argument evaluation, and a lift at its application.
Nested calls accrue their own charges as they occur. Count a callee's
charges once. For a sequence with grades `G₁` and `G₂`, a prefix either
uses at most `G₁` in the first part or uses `G₁` and at most `G₂` more.
A cutoff supplies no normal return.

For example, let `wait(b)` be a query-free call that may diverge.
In `let _ = wait(b); marked(x)` the declared count for `marked` is
one. A run stuck in `wait` has used zero. Moving the query before
`wait` gives a prefix with one query even if the call never returns.
Neither case proves termination or a bound on total execution time.

Compute the following counts **before specialization or inlining can
erase the source boundary**. Bind the checked result to the source
through all later transformations.

1. Use one coordinate per resolved oracle across imports and aliases.
   For a direct call to oracle `g`, add one query to `g` on top of
   its declared body counts. A named ordinary call contributes
   the callee's grade. Count each argument's evaluation separately.
   Each eligible lift costs one query to its operand. One direct call
   and one lift of a query-free oracle therefore cost two.
2. Add counts along a sequence. For static iteration, sum the counts
   for each oracle over the iterations. Count only the selected arm of
   each static branch. Multiply by the trip count only when every
   iteration has the same count vector. For one oracle, three iterations
   with two queries each cost `3 × 2 = 6`. A closed loop with counts
   zero, one and two costs `0 + 1 + 2 = 3`. For two oracles, `(1,0)`
   followed by `(0,1)` costs `(1,1)`. Check equal grades at runtime
   branch joins and compare complete paths through early returns.
   Retain the static checks even if a call may diverge. Derive the
   grade from the body even for a function with no normal return.
3. Compare the declared and computed expressions as commutative
   polynomials over natural literals, const parameters and admitted
   static constants with `+` and `*`. For example `N*K + K` equals
   `(N+1)*K`. Reject a general symbolic sum `N(N−1)/2` outside this
   fragment. Report the resolved name and both counts on mismatch.
4. Preserve grades across qrate boundaries. Exported clauses may name
   only exported oracles. Specializing `queries(marked = K + 1)` at
   `K = 10` charges 11 per call. Changing the count changes the API.

Reject queries inside runtime loops, coherent `qif` or `qmatch` arms
even at equal counts, recursion reaching an oracle, static evaluation
of an oracle and `with_computed` on an oracle. Static unrolling can
generate charged calls without evaluating the oracle statically.
Higher-order functions, including functions with callable types nested
in ports, must be transitively query-free. Reject passing, storing,
returning or composing query-bearing values, as well as `controlled`,
`adjoint` or `power` applied to such an operand. Unspecified charging
rules cannot supply a zero count. Source counts survive optimization
even if the realized circuit cost changes.

Check query counts and ownership independently. Two direct calls to
`marked` on separate inputs incur two queries. A declaration of two
queries cannot justify moving one classical input into both calls.
The input register preserved by a coherent lift follows the checked
linear map.

## Specifications and evidence

### Function contracts

v0.4.0 introduces **`requires { P }` and `ensures { Q }` together**.
Each verified caller must establish `P` for its arguments. The function
may assume `P` and must establish `Q` for its implementation. This follows
[Rattle's contract syntax](https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md#contracts).
Both clauses state [typed propositions in QDTS](#clauses-as-qdts-propositions).
The expressions use Qleisli names and have a checked interpretation in Lean.

```qli
fn identity(x: Bit<1>) -> Bit<1>
    ensures { result == x }
{
    x
}

pub channel fn sample_nonempty<const n: Nat>() -> Bit<n>
    requires { n >= 1 }
    ensures { law == uniform_bits::<n, precision>() }
{
    sample_uniform::<n>()
}
```

The first function moves `x` once. Its guarantee compares the returned bit
with the value of `x` on entry. The second wraps the [register program](#a-register-program)
and uses a separate pure function `uniform_bits` that gives every string
weight `2^(-n)`. The wrapper excludes zero width. A call to
`sample_nonempty::<0>()` fails at the call site even though
`sample_uniform::<0>()` is valid.

Put clauses after the signature, before any `queries(...)` and the
function body. Each clause has mandatory braces enclosing one proposition.
Accept either order and any number of clauses, including none. Conjoin
all premises and all guarantees separately. Format the premises first.
Preserve the order within each kind and the original source spans.

Migrate a v0.3.x list of numeric premises to one clause per entry.
For example, `requires n >= 1, n - 1 <= 3` becomes

```qli
requires { n >= 1 }
requires { n - 1 <= 3 }
```

Check that each premise is well formed using only earlier premises.
Reversing these two clauses leaves the subtraction unguarded. Check
the guarantees and body under the full set of well-formed premises.
For a caller-supplied operation, state the [control requirement](#control-and-repetition)
separately from numeric bounds. Braces alone cannot supply access.

| Clause | What the checker must establish in v0.4.0 |
| --- | --- |
| `requires { P }` | Check the instantiated premises at each call. Use established premises and [classical branch facts](#using-facts-from-a-classical-branch). [Coherent lifts](#preconditions-for-a-coherent-lift) require the premises on the whole basis. |
| `requires { IsControllable(f) }` | Resolve and check executable control access for the specialized provider of `f`. |
| `ensures { Q }` about `result` | Check the actual classical value at every normal return, including early returns, for the [claimed instances or family](#checking-a-generic-guarantee). This is partial correctness and supplies no termination guarantee. |
| `ensures { law == ... }` | Prove almost-sure termination of the declared experiment and [full distribution agreement](#the-distribution-contract), including failure outcomes. |

#### Static premises and signature formation

The written position of a clause after the signature does not make its
static domain unavailable to that signature. In v0.4.0, a premise used
to justify a type in the signature must occur in the initial static
prefix of the ordered `requires` clauses. Such a premise uses only the
static binders and supported total static terms, not a runtime value,
a result, a loan selector, or a callable capability.

```qli
fn id_word<const N: Nat>(x: U<N>) -> U<N>
    requires { N > 0 }
    ensures { result == x }
{
    x
}
```

Elaborate the header in the following dependency order; do not change
the written syntax or formatter order:

1. Introduce the ordered static generic binders.
2. Form the initial static premises in their written order, using only
   the static context and earlier well-formed premises. Keep them as
   assumptions of the family, not as theorems for all natural numbers.
3. Form the parameter and result types under those static assumptions,
   including constraints exposed by aliases and quantum-type sugar.
4. Introduce the typed value parameters and check the remaining
   premises in their written order, then the guarantees and body under
   the full conjunction.

At a call, instantiate and discharge the static domain before forming
the dependent instance's interface or generating its Core. Check value
premises on the actual typed arguments in the ordinary call context.
Retain the ordered propositions, binder identities, type-formation
dependencies and source spans in the checked interface. Reconstruct the
same context during independent Lean admission, including after imports
and higher-order specialization.

Accept the example at `N = 1` and `N = 32`; refuse `::<0>` on its
static premise. Reject a declaration with the unconstrained `U<N>`
signature, a missing width premise, a value-only premise offered to
justify the static width, or a late static premise that attempts to
repair an earlier ill-formed signature or premise. By contrast,
`Bit<0>` is a well-formed type and need not be rejected unless an
explicit domain premise excludes it. A value premise such as
`requires { x > 0 }` is checked only after `x` has a well-formed type.
A dynamic branch fact cannot make an invalid static type valid.
Use the same rule for a positive width under `QuU<N>` or `QuI<N>`,
and for an independently guarded static subtraction. This adds no new
syntax, runtime check or inference feature.

#### Values in a contract

| Classical parameter | In `requires` | In `ensures` |
| --- | --- | --- |
| `x: T` | `x` at entry | The same entry value, even after a move |
| `x: &T` | `x.now` | The shared referent `x.now`, unchanged throughout the loan |
| `x: &mut T` | `x.old` at entry | `x.old` at entry and `x.new` at the end of this loan |

Use these selectors only for the corresponding borrow mode.
Reject bare `x` for an `&mut` parameter in either clause and reject
`x.new` in a precondition. Bind `result` and `law` only in postconditions. The static
`Nat` index `precision` is local to the independent reference expression
of a distribution postcondition. Resolve these names locally and reject
ambiguous bindings. Give the reference only entry data
and static parameters, never the observed result or an updated value.

```qli
fn flip(x: &mut Bit<1>)
    ensures { x.new == !x.old }
{
    if *x { *x = 0; } else { *x = 1; }
}
```

In `flip`, the pure update takes `x.old` to `x.new`. There is one
write-back and the ordinary result is `Unit`. A [returned reference](#returned-references)
can keep the loan live past the return. For `slot`, a caller can write
`1` through the result after passing in `0`. Reject a guarantee of
`x.new == x.old` on `slot`. A guarantee about `x.new` must hold for
every legal use of the returned loan. The caller may use that fact
about the final value only when the loan ends, after nested reborrows
have written back to their enclosing loan.

These names denote mathematical values. Equality in a clause creates
a proof obligation. Reading a value in a clause never runs code, moves
an owner, copies a referent, reads a live qubit or incurs an oracle query.

#### Which propositions can be written

In v0.4.0 a return predicate can depend on an input. Repeated clauses
express conjunction. In addition to the dedicated control premise and
distribution postcondition, use these rules for classical propositions.

- Compare static `Nat` terms with `==`, `!=`, `<`, `<=`, `>` or `>=`.
  Establish the domain of each operation, including subtraction.
- Compare finite classical terms of the same type with `==` or `!=`
  when the type supports equality. Use `<`, `<=`, `>` or `>=` only
  where the type supplies that order. Finite size alone gives no order.
- Build terms from literals, in-scope mathematical values and supported
  pure, total `std` operations, including their operator spellings.
  Use the [same arithmetic](#finite-types-and-notation) as the program,
  including signedness, overflow and static divisor restrictions. Check
  the operation's Lean interpretation. Reject partial calls, effects,
  oracle queries and arbitrary user calls in these terms.

For example, `result == x`, `x.new == !x.old` and `result < 4` for
a `U32` result fit. The independent reference `fn` in a distribution
clause follows its [own rules](#the-distribution-contract). A program
that always returns zero can satisfy a range bound while failing the
uniform law at every positive width.

A quantifier in a generated Lean goal, such as the full-basis condition
for a lift, needs no source quantifier in v0.4.0.

#### Clauses as QDTS propositions

Elaborate each clause in the restricted proposition fragment of the
Qleisli Dependent Type System (QDTS). The clause determines **what
must hold**. A finite decision procedure and a symbolic proof can
establish the same claim. In both cases Lean must independently check
the evidence for the original subject. Retain the statement and the
subject even when the checker can decide the claim immediately.

For example, in [`identity`](#function-contracts), let `a` denote the
argument on entry. For each normal return of value `r` from that call,
the obligation is `r == a`. If a caller imports `identity` and also
has a local named `x`, substitute the actual argument for the parameter.
A change of local spelling cannot change the obligation. Replacing
the clause with a cached `true` would lose the relation between
input and result.

| Step | Information to preserve |
| --- | --- |
| Form the statement | Typed binders, scope, clause kind, premise order, source spans and the return, loan or observation being described. |
| Specialize | The actual arguments, declaration and provider identities, static substitution, effects and reference dependencies. |
| Check the evidence | Reconstruct the statement independently for that subject. Check each conjunct and its dependencies. |
| Lower the program | Carry the checked interface with the same Core subject. Retain executable operations and access. Erase proof data only after checking that execution is independent of the proof. |

Substitution before forming an obligation and substitution into the
formed obligation must agree up to renaming bound variables and checked
conversion. A change of representation needs a checked correspondence.
For a [distribution clause](#the-distribution-contract), preserve the
entire experiment, terminal mass, effective reference and quantifier
order. A predicate on individual returns cannot replace that theorem.

Keep the instantiated premises and guarantees in the checked interface
through imports, higher-order specialization and lowering to the same
first-order Core. Bind evidence to the resolved body, substitutions,
reference dependencies and experiment. A caller may use a checked
guarantee only after discharging its premises. Report a missing premise
at the call and a failed guarantee at its clause. Reject unsupported or
circular evidence. Never silently strengthen a precondition, discard a
postcondition or insert a runtime assertion.

#### Using facts from a classical branch

For a classical `if`, bind the checked condition to the values at the
test. Use the condition in the true arm and its negation in the false
arm to prove a callee's premises or a return predicate.

```qli
fn positive(x: U32) -> U32
    requires { x > 0 }
    ensures { result == x }
{
    x
}

fn keep(x: U32) -> U32
    ensures { result == x }
{
    if x > 0 { positive(x) } else { 0 }
}
```

In `keep` the [integer comparison](#integer-comparisons) produces
a `Bool`. In `requires` the same relation is a QDTS proposition about
mathematical values. Forming it neither moves an operand nor executes
a second test. The true arm supplies the premise of `positive`. In the
false arm `x` is an unsigned integer at most zero, so returning zero
meets the guarantee. An unconditional call to `positive(x)` needs
its own proof.

For a mutable `y: U32`, reject `if y > 0 { y = 0; positive(y) } else { 0 }`.
The test establishes positivity only for the value before the write.

At a join retain only facts justified on every continuing path.
After a write, a fact about the old value needs a proof relating it to
the updated value. A fact never revives a moved binding. Coherent
`qif` and `qmatch` arms supply no classical path facts. A branch about
one input cannot narrow the [basis of a lift](#preconditions-for-a-coherent-lift).

#### Using loop invariants to prove contracts

Use the existing external Lean proof bridge in v0.4.0 to discharge
inductive loop obligations. Do not add a source-level invariant clause,
trust an asserted invariant or require a particular proof tactic.
For a resolved Core loop with header state `s`, let `I(s)` be a
proof-only invariant on the typed live frame. Check:

- initialization on every incoming edge from outside the loop;
- the actual condition and its value versions at each header, and
  `I(s)` together with the appropriate classical path facts at each
  reachable call site;
- preservation on every continuing edge, including an ordinary
  `continue` or a quantum `yield`;
- the instantiated result/return/loan obligations on each guard-false
  and `break`/`qbreak` exit, as applicable, using that exit's actual
  state, not a hypothetical next iteration.

```qli
fn checked_index(i: U32) -> U32
    requires { i < 10 }
    ensures { result == i }
{
    i
}

fn count_ten() -> U32
    ensures { result == 10 }
{
    let mut i: U32 = 0;
    while i != 10 {
        i = checked_index(i) + 1;
    }
    i
}
```

The header invariant is `i <= 10`. Initialization gives zero.
On a true guard, unsigned order gives `i < 10`, discharging the call
premise; the returned value equals the old `i`. The update stays
within the invariant without wrapping. On the false guard, the result
is ten. The guard alone, `i != 10`, does not prove `i < 10`.
Termination is a separate claim (here a decreasing natural-valued
variant `10 - i` can prove it); the invariant and the return predicate
alone do not imply it.

The checked statement and evidence must refer to the exact resolved
Core loop, entry, header, state binders, static substitution, actual
calls, back edges and exits. A proof may establish the same obligation
by another checked technique; unresolved obligations fail closed.
Reject a stale invariant after rewriting a relevant update, starting
at eleven, or an early break at five offered as proof of the same
result; distinguish a failed proof from resource exhaustion.

For quantum carry, formulate the invariant on the complete ordered
live owner frame and the admitted quantum state/instrument semantics,
including arbitrary-reference correlations where relevant. Keep
unnormalized branch weights and continuing mass; coherent arms grant
no classical facts. Check each explicit owner transfer, restoration
and loan separately; even a proof of a numeric or quantum invariant
does not authorize an otherwise illegal ownership transition. A cutoff
or divergent path is not a successful exit. Neither finite-prefix
preservation nor an ordinary return guarantee establishes normalized
distribution agreement, almost-sure termination, target realizability
or a resource bound. Keep the existing separate obligations for those
claims and the same Official/Fast evidence boundary.

#### Checking a generic guarantee

Check clause formation at the declaration. For each requested closed
specialization, fix the indices, provider and dependencies before using
its guarantee. Prove the clause under its declared premises for **all**
admissible inputs of that specialization. A proof for `n = 2` covers
neither `n = 3` nor an arbitrary `n`. Keep an unproved clause as an
obligation and reject any use that needs it without evidence.

Only a checked [family theorem](#nat-indexed-qirf) for the same
generator, domain and property justifies a general guarantee. A caller
can instantiate that theorem at a covered index. Check the link to the
selected artifact independently. A finite set of successful instances
cannot establish the theorem. Fixing the size of a distribution claim
leaves its quantification over precision and inputs intact.

The verifier may inspect the whole resolved Core and its transitive
callees to check a proof. Within a qrate it may unfold a helper or use
a checked guarantee after proving the premises. Across a [qrate boundary](#versioned-interfaces),
the caller can rely only on checked exports. The verifier can inspect a
private body to validate an export. An importer cannot use that body to
infer a missing promise. Record the dependencies used and reject circular
proofs, including a pending guarantee used through another function.

#### Extending the clauses in v0.5.0

Elaborate unchanged v0.4.x clauses directly in the extended QDTS
context. Preserve their assumptions, conclusions and executable
behavior. Add dependent predicates and quantification in supported
logical contexts. The following declaration forms belong to v0.5.0.

| Declaration | Meaning | What a proof can establish |
| --- | --- | --- |
| `contract` | A proposition family on classical data. | A relation on the actual input and result. |
| `qontract` | A proposition family on a quantum process, possibly with a specified observation. | An exact equation for the selected process or a law for the stated experiment. |
| `capability` | A record of classical operations, types or values with trailing `ensures` clauses. | The laws of the selected fields and the availability of a checked construction. |
| `qapability` | A record carrying a selected quantum implementation and its required access. | The laws of that implementation and the availability of a checked construction. |

Use the same rules for forming and applying propositions in all four
cases. In Lean, let `K i` denote the record of data at index `i`
refined by proofs of its guarantees. Its availability is the proposition
`Nonempty (K i)`. A proof of availability supplies no executable field.
The source record contains only data. Check its laws at construction.

For example, Boolean disjunction with identity `false` and conjunction
with identity `true` both satisfy the monoid laws. They give different
answers on `(true, false)`. A consumer that calls the operation by
field projection needs the selected record. Likewise, for
`requires { IsAdjointable(f) }`, resolve the reverse implementation
and access path first, then prove the laws for that pair. Changing
only an admissible proof must leave the selected program unchanged.

### What is being checked

| Claim | Independent obligation |
| --- | --- |
| `contract` | An ordinary software condition, such as a range, shape or classical result constraint. |
| `qontract` | An exact quantum condition, such as an operator equation, an instrument or a restoration law. |
| `ensures { law == ... }` | A classical probability law for the full observable output of a fixed experiment. |
| Access to a provider | An actual executable witness and its laws for the selected implementation, specialization and use. |

Keep these judgments separate.
Check ownership in the program and the independent reference `fn` before
evaluating either. A mathematical statement may refer to a denotation
repeatedly. Even a correct equality cannot excuse an invalid source move.

`Applicable`, `Adjointable` and `Controllable` describe checked
access. For a unitary adjoint, identify the reverse implementation
and prove both composition identities. Control needs its own
phase-sensitive evidence. A proof of existence cannot choose the
program to run. Reject forged, stale, circular or wrong-provider
witnesses. There is no v0.4 trait implementation lookup or source
`qapability` declaration.

Identical probabilities on basis inputs do not distinguish I from Z.
Replacing two coherent `qft1` applications by two independent stochastic
kernels loses interference. Even equal channels for Z and −Z cannot
justify exchanging them under control.

#### Control and repetition

When a public function needs control of a caller-supplied unitary `f`,
declare `requires { IsControllable(f) }`. This is the only built-in
capability premise in v0.4.0. Ordinary application needs no extra
clause. Other access checks, including adjoint access, use the external
evidence interface at specialization.

```qli
pub unitary fn phase_steps(
    f: Unitary<Fn<QuBit<1>, QuBit<1>>>,
    a: QuBit<1>, b: QuBit<1>, q: QuBit<1>,
) -> (QuBit<1>, QuBit<1>, QuBit<1>)
    requires { IsControllable(f) }
{
    let (a, q) = controlled(f)(a, q);
    let (b, q) = controlled(power(f, 2))(b, q);
    (a, b, q)
}
```

These are the two controlled steps of two-bit phase estimation. Both
use the same static description of `f`. The second step consumes the
target returned by the first. Derive control of the square through the
checked power rule. A declaration alone grants no access.

At each specializing call, bind the executable controlled implementation
to the selected provider of `f`. Check its action on the ordered ports
against `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ F`, where `F` denotes that provider.
Preserve the relative phase even on entangled inputs. Reject missing,
ambiguous, stale or mismatched evidence at the call. A unitary modifier
or an existence proof cannot select an implementation.

For `controlled(f)` with an identity arm and `power` of `f`, require
`f` to map the same ordered target interface to itself. Check the
normalized type tree, port order and ownership modes before expansion,
including at power zero. Check the required provider evidence separately.
The identity arm has phase +1 on that exact interface.

For example, the explicit bijection from `Q<Unit>` to `QuBit<0>`
can be applied directly. Reject its use as the operand of either
constructor, even though both ports have zero wires. Composing with
its checked inverse restores the interface. Test controlled +1 and
−1 endomorphisms on each type with the corresponding evidence.

### The distribution contract

Write the reference as an ordinary pure classical function. For a fixed
interface use `fn reference<const m: Nat>(x: A) -> Distribution<m, B>`.
For a family, the reference and the provider's postcondition have the
following forms, shown without their bodies.

```text
fn reference<const N: Nat, const m: Nat>(x: Input<N>) -> Distribution<m, Output<N>>

channel fn run<const N: Nat>(x: Input<N>) -> Output<N>
    ensures { law == reference::<N, precision>(x) }
```

The output type fixes the entire outcome space, including declared
failures. Check the reference independently of any provider. Multiple
implementations can use it. In the clause, `precision` ranges over the
index `m` in the theorem below. The equality states exact agreement with
the certified limit. It selects no particular precision at runtime.

For each admissible size `N`, precision `m` and input `a`, the total,
uniformly computable generator `S(N,m)(a)` gives a finite distribution.
Every weight must be real and nonnegative in R∞ and the exact sum
must be one. The weights need not be rational or dyadic. Embed them in
the real probability simplex of `CC = completion(R∞)`. Independently
certify a Cauchy limit `L` with a computable convergence modulus uniform
in the effective parameters. This is required even if no consumer
selects a precision at runtime.

Fix the actual provider `f_N`, the classical experiment, input encoding,
output ordering, decoder and failure policy. Reject an ambiguous
observation. For every admitted size let `A_N` contain exactly the
inputs satisfying the declared premises. This restriction applies to
the experiment. It cannot narrow the input basis of a standard oracle
lift inside it.

For each such input, sum the original probabilities of **all terminal
outcomes** before any conditioning. The sum must be one. Declared
failures count toward this sum. Missing mass denotes nontermination
and must never be renormalized away. For example, an experiment that
returns `0` with probability one half and diverges otherwise satisfies
`ensures { result == 0 }` but violates a point-mass law at zero.
Almost-sure termination alone implies neither success with probability
one, termination on every path nor finite expected cost.

Compare the full laws in total variation. For a closed size, check the
inner statement at that size. The outer quantifier requires a family
proof to claim the law at every admissible size.

```text
dTV(P,Q) = (1/2) Σ_b |P(b) − Q(b)|

∀ N, ∃ M(N), ∀ m ≥ M(N), ∀ a ∈ A_N,
    dTV(Obs(f_N,a), embed_m(S(N,m)(a))) ≤ 2^(−m)
```

Omit `N` at a fixed interface. The threshold must work for every input
and every later precision. Retain effective threshold data, an equivalent
certified modulus or certified reindexing. The result implies exact
agreement with `L`. Keep precision separate from width, algorithmic
failure, synthesis tolerance and device noise. Check composition budgets
explicitly. Conditional quotients, partial outputs and unbounded support
need their own hypotheses. Never remove failure or divergent mass.

- A constant exact reference plus checked pointwise equality has zero
  error with `M = 0`. Exercise a deterministic output, a fair coin and
  the H–T–H law with outcome-zero probability
  `(2 + √2)/4` for input zero.
- For a nonconstant example take `p_m = floor(2^m/3)/2^m` and the law
  `(p_m, 1−p_m)`. Its distance to `(1/3, 2/3)` is below `2^(−m)`.
  A valid provider claim additionally needs the bound for its actual
  observation law.
- Reject negative, complex or unnormalized weights, a wrong limit,
  an insufficient convergence rate, swapped output positions, one
  successful precision or sampled evidence. A bounded halting test at
  each `m` illustrates why computable terms alone cannot establish a
  uniform effective modulus.

### Proof checking and the analytic boundary

Keep programs in `src/*.qli` and external evidence in `proofs/*.lean`.
Reconstruct the proposition from the original subject, provider,
dependencies, ordered interface, specialization, reference and evidence
context. For v0.4.0 pin `leanprover/lean4:v4.36.0` across the production
checker, proof projects, QPTL and documentation. Qualify one exact
Lean 4.36.0 build per supported host. Preserve the earlier toolchains
and evidence for historical replay.

Official rechecks with that build. For Fast, pin the matching exporter
and `nanoda_bin`, verify provenance and integrity and requalify supported
exports against Official in CI. Use the same declaration, obligation,
proof and assumption policy on both routes. Audit the transitive
dependencies of the statement, proof and executable witnesses.
Reject build mismatches and route disagreement. A missing checker,
unsupported export, changed statement or incompatible dependency
cannot yield success by fallback. These checks confer no execution handle
and impose no general runtime dependency on the prebuilt CLI.

Allow approved proof-only classical reasoning including transitive
`Classical.choice`. Reject unauthorized axioms, `sorryAx`, unchecked
declarations and noncomputable choices feeding executable results,
providers or moduli. Keep the production checker Mathlib-free. The
constitutional proof environment and its assumption audits are
separate.

QPTL must construct the completion of the canonical exact scalar ring,
prove density and the unique extending isometric ring equivalence to
the complex numbers, preserve conjugation and norm, and reflect exact
equality back to R∞. This proof-level domain adds no executable
floating-point equality. Check scalar and operator transport, then
prove `3s_k = 1 − 4^(−k)` for `s_k = Σ_{j=1}^k 4^(−j)` without
dividing by three in the ring. With four equally likely outcomes,
one retry, one designated success and two other exits, `s_k` is the
success mass by trial `k`. Total exit mass is `1 − 4^(−k)`. Their
limits are 1/3 and 1 respectively.

## Families and compilation

### Nat-indexed QIRF

The v0.4 fragment of QDTS represents
a family before choosing a concrete size. Write `QIRF<const N: Nat>`
for a finite description of a typed family. For each admissible `n`,
the context `Γ(n)` fixes the ordered input and output types, premises,
effects, ownership, dependencies, providers, phase and workspace.
`F(n)` must be a well-typed Core program in that context. A width
parameter may change the interface itself. For interface families
`A, B : Nat → Interface` and an admissibility condition `C`, the
mathematical type is

```text
F : (n : Nat) → C(n) → QIRF(A(n), B(n))
```

The proof of `C(n)` restricts the index. Replacing it with another
proof of the same condition cannot change the generated program.
At every index preserve the [usage rules](#classical-and-quantum-ownership),
including when specialization leaves a singleton type.

Check each binder in order. Keep the index rigid in the family and
verify the applicable bases, steps and bounded folds on the admitted
domain. Substitute a closed admissible natural throughout the types,
body, constraints and evidence.
Reject an out-of-scope index, unproved decrease or width cast. A
concrete artifact needs checked correspondence to that exact `F(n)`.
An induction proof about another implementation cannot transfer by
name or by matching widths.

For an unconstrained Nat family and an independently requested property
`s(n)`, check induction against the actual generator equations.
Only the justified recursive child may use the induction hypothesis.

```text
P(n) = Verify(Γ(n), F(n), s(n))
base          P(0)
step          for every n, P(n) implies P(n+1)
conclusion    for every n, P(n)
```

For a constrained family state the goal with the admissibility proof.

```text
P(n, h) = Verify(Γ(n), F(n, h), s(n))    for h : C(n)
goal      ∀ n, ∀ h : C(n), P(n, h)
```

When `C(n)` is `n > 0`, induct on `k` with `n = k+1`. Check width one
as the base and the step from `k+1` to `k+2`. Every positive width
has this form. Never form `U<0>` or `I<0>` as a base case.

For a general domain require evidence that the cases cover it.
Each use of an induction hypothesis must identify the actual recursive
child `m`, prove its decrease and supply `C(m)`. For example, a family
on even widths can start at zero and advance by two. An even successor
does not establish admissibility of its predecessor. Reject a skipped
base case or a hypothesis about an inadmissible child.

For a fold, prove the invariant at the initial carry and preserve it
through the ordered step, including the final interface. Bind the
proof to actual dependency and provider identities. The verifier's
local rules and their soundness implications need Lean proofs.

Exercise one width-changing family such as zero preparation and a
structurally different QFT family through the same checker. For
`M = 2^N` the latter must satisfy the independent amplitude equation

```text
⟨y | F_N | x⟩ = exp(2πi xy / M) / √M.
```

Check normalization, the positive phase sign, ordered axes and bit
reversal. Obtain the inverse with a checked adjoint. Test a separate
Lean-only `MemoryTree` pilot with a cell and a fork. Reject a swapped
or missing child hypothesis. This pilot adds no public non-Nat index.

### Scale and assurance

Report four different results for the same source when applicable.

| Result | What it establishes |
| --- | --- |
| Structural build | A finite representation with checked structure at the requested width. |
| Closed-instance acceptance | A fresh native decision on the selected artifact, request and execution view. |
| Family proof | The stated universally quantified property under the checked family premises. |
| Target realization | Checked correspondence for a particular target artifact and profile. |

General production symbolic acceptance and full supported-profile Core
Soundness target v0.5.0. The v0.4 family proof exercise cannot issue an
execution handle for an unexamined instance.

Measure GHZ, two-register XOR, register preparation and readout, and
QFT at small exact widths and a large structural width such as 2048.
Count distinct IR nodes and encoded bytes, construction work including
instantiations and uses, native checker launches and elapsed wall time.
Record the environment, proof size and capacity that stopped each run.
Share analysis by distinct checked declaration. Charge occurrences and
materialization separately. A structural build must avoid dense matrices,
exhaustive inputs and eager global scalar expansion.

### Work and memory budgets

Moving a `Bit<2048>` once requires checking one transfer. It never
requires enumerating its possible values. Keep moves, ownership checks
and wire permutations structural at every width, including zero.
Charge for the structure each operation uses. A finite width alone
cannot disqualify a well-formed program.

Give each stage finite work and memory budgets. Publish each counter's
scope, unit, cost formula and inclusive limit in one versioned table.
Widths, arities, depths and counts can affect cost. Each stage must
justify a capacity refusal by the charge that would exceed its budget.

| Stage | What the stage charges |
| --- | --- |
| Construction | Reading and parsing the supplied sources, resolving declarations, building types, specializing calls and producing the requested representation. |
| Verification | Checking the actual subject and its evidence, including exact arithmetic, coverage and proof work required for the claim. |
| Execution | Steps performed, state and workspace held, and output produced by the requested run. |

Check a known charge before allocating storage or doing the work.
When the total depends on intermediate results, check each next
charge against the available balance. Track cumulative work separately
from peak live storage. Use checked arithmetic for sums, products and
powers. Stop a cost calculation once it proves the excess. Overflow
cannot authorize work. No partial result supplies acceptance. A
checker's own cost cannot certify a resource bound for the program.

**Exact checking.** Charge for dense evaluation only when the request
needs it. A structural build never needs to reserve the space for a
simulated state.

For example, a dense operator on `n` bits has `2^n` rows and columns.
The standard algorithm for multiplying two such matrices performs
`2^(3n)` scalar multiplications. One more bit multiplies the entry count
by four and this work by eight. Large exact claims may need structural
proofs or [induction](#nat-indexed-qirf). Sampling and approximation
cannot discharge an exact claim.

The Rust producer and Lean checker use the same cost formulas.
Lean validates the shape and recomputes each charge independently. Replace
capacity hypotheses such as `bits ≤ maxDenseBits` with bounds on the
work and memory of the checked operation. Prove those bounds sufficient
for the operation. Raising a width constant leaves this obligation open.

**Transport.** Version the Raw encoding and widen its one-byte port
width field to represent at least 2048 bits. Round-trip widths 0, 1,
255, 256 and 2048 between Rust and Lean. Preserve zero-width owners,
port order and the meaning of legacy bytes under their original version.
Reject a width the selected format cannot encode with a transport
diagnostic. Never truncate a width or reinterpret an earlier encoding.

**Execution.** The execution environment sets the simulator's budget.
Report the memory required for the requested state and workspace before
allocation. Changing that setting must leave `qleisli check` unchanged.
Keep unsupported operations, membership in the selected coefficient
domain and the physical qubit count of a target separate from checker
budgets.

#### Source structure and specialization

For the same source snapshot and request, apply the same loading
and checking rules in projects, named entries, QLT and executable
documentation. Account for the bytes and entries actually loaded,
including bundled modules. Count tokens, comment processing, retained
scopes and live parser frames. Bound traversal before it can exhaust
the host stack. Preserve source identity and check every supplied
declaration. Account for whole-project work separately from the
selected entry.

In v0.4.0 the CLI defaults to bounded loading. Retain the explicit
`--legacy-source-limits` flag, `SourcePolicy::Legacy` and the historical
`Project::load` and internal `load_detailed` adapters for compatibility. They
omit only the earlier per-file and project byte ceilings before
tokenization. Reject the flag together with `--source-bytes` or
`--project-bytes`. Never retry a failed load under another policy.

Every route must enforce the same finite work and memory budgets
from the first read through construction and verification. Check
charges before reading or allocating, including for empty file entries.
Record the effective policy and preserve the identity of the original
bytes. The loader choice grants no additional verification authority.

Remove fixed cutoffs on module count, tuple and record fields, enum
variants, call arguments and arms of `match` and `qmatch`. Charge for
the nodes visited, storage retained and coverage checks performed.
Preserve arity, ordered types, disjointness, exhaustiveness, ownership
on every arm and the required evidence for coherent control.

Use a shared expansion policy for decreasing static recursion, closed
specializations and static folds. Charge for each distinct instance
built, each use and any copies made. Keep the descent check. A wrapper
can add work but cannot impose a different depth rule on its callee.

Keep [repetitions](#control-and-repetition) as a checked body and a
count. Check nested counts and their product without overflow. Charge
for explicit copies only where a stage makes them. Preserve the exact
operator, controls, phase, axis order and execution multiplicity. At
count zero, check the operand fully and execute the body zero times.

### One Core and a distinct Circuit IR

The [compiler](../architecture/compiler.md) proposes artifacts. The
[native verifier](../architecture/verifier.md) independently checks the
actual input and the requested claims. Keep the following boundaries
visible in every route.

```text
source and dependency snapshot
    → resolve declarations, effects, grades and requirements
    → elaborate, specialize and erase callable values
    → typed first-order Core ───────────→ Core resource claim
             │
             └─ checked lowering → structured Circuit IR
                                      │
                                      └─ checked target realization
                                              → target resource claim
```

1. Freeze the callable and access judgments before changing lowering.
   Use [one source-to-Core producer](#source-to-core-convergence) for
   all consumers. Raw and earlier QIRF encodings enter through checked
   compatibility adapters.
2. Core records exact typed bindings, fresh identities, full owner and
   scope frames, control, effects, phase, workspace and source provenance.
   Preserve evidence of places, transfers, reads, loan origins and ends,
   write-backs and cleanup on every edge. Require independent Lean
   validation of source uses and their translation before erasure can
   hide a violation. Executable first-order Core carries no classical
   reference, pointer, runtime lifetime or lens closure. Check unused
   definitions too. A well-formed Core cannot cure a failed source check.
3. Circuit IR represents ordered wires, permutations, layout, exact
   gates, sequential and tensor composition, bounded repetition, shared
   calls, authorized control and adjoint, and compute/apply/uncompute
   regions. Preserve allocation, restoration, measurement outcomes and
   feedback. A runtime loop requires a declared host or feedback profile.
   Otherwise refuse that lowering.
4. Specify versions, deterministic encodings and round trips on both
   sides of Rust/Lean transport. Reject malformed, stale, forged and
   ill-typed inputs. Only a fresh Mathlib-free native Lean decision binds
   a private execution handle to immutable artifact and request bytes
   and the compared execution view. A cache, receipt, alternate frontend
   or failed checker cannot supply authority.

The same rule applies to library, generated, hand-written and imported
code. Bind each transformation to its precise input, output and
independent relation. Report separately which source-to-Core,
Core-to-Circuit and emission steps have checked preservation. Do not
infer preservation from validity of the destination.

### Rewrites and targets

Specify the equivalence for each transformation. Check the actual
replacement or an independently validated certificate. Preserve exact
phase, axes, arbitrary references, control access, clean and dirty
workspace, classical outcomes and their residual states. Keep pre-
and post-optimization identities available. Disabling optimization
cannot turn a semantic error into an accepted program.

Use generic contract checks and library-owned algorithm proofs.
A PathSum certificate binds every rewrite, side condition, root and
dependency. Prove the rules in Lean and allow untrusted search.
Exercise path-variable elimination for QFT, QPE and a structurally
different family. Reject sign, control, permutation, stale-root and
dependency mutations without algorithm-specific admission rules.

For a target, state the gate set, coefficient domain, connectivity,
layout, admitted workspace, measurement and feed-forward facilities,
timing assumptions and resource model. Demonstrate an independently
checked exact lowering to one bounded target. A valid Core may have
no supported realization there. Test the Bell preparation table
`[0,3]` and a four-bit odd permutation with a NOT, controlled-NOT
and doubly controlled-NOT gate set. Refuse the latter without workspace
and verify a separately proposed clean-workspace realization, including
the emitted circuit and peak cost.

## Library and qrate interfaces

### Standard library

Assign each public item one canonical, directory-backed semantic home.
Distinguish sealed primitives, derived checked library code and internal
helpers. Preserve the existing meanings when moving declarations. Remove
catch-all `std::routines` and retired `std::basis` paths. Reserve
`std::measurement` for instruments, independently of the `Channel`
effect name.

| Namespace | Responsibility |
| --- | --- |
| `std::classical` | Organize `bit`, `int`, `cmp` and `convert` by data semantics. Keep `drop` restricted to lawful weakening. |
| `std::gate` | Use `x`, `y`, `z`, `cnot` and `ccnot`. Check `Y = iXZ` including the scalar. Provide [`h`](#keeping-h-calls) by explicit import. Omit `hadamard`, `cx` and `ccx`. |
| `std::state`, `std::measurement` | Prepare fresh states and provide ordered readout, including width one. |
| `std::transform`, `std::arithmetic` | Use distinct `qht` and `qft`. Exercise specialization with addition, subtraction, multiplication, modular exponentiation and comparison. |
| `std::spectral`, `std::search`, `std::markov`, `std::reflection` | Organize operations by mathematical purpose. A namespace creates no implementation promise for a v1 algorithm. |
| `std::code` | Experimental namespace for foundational error-correction concepts. No stable API or quota for specialized codes or decoders. |

A bare `init0()` resolving to the library family must suggest
`init0::<1>()`. With the public import, `measure_z` also requires a
width. Keep the bare one-qubit measurement primitive available only
where unshadowed. Implement the family through a distinct internal
helper there. Never retry a failed library call as a primitive.

Keep `reflect_uniform2` as the phase-fixed reflection `2|s⟩⟨s| − I`
about the uniform two-qubit state `|s⟩`. Replace both calls to
`hadamard2` inside `reflect_uniform2` with `qht::<2>` (`H ⊗ H`).
Preserve the phase operation between the two calls.

Use one ordinary nominal definition each of `Option<T>` and
`Result<T,E>` in `std::classical`, with `Some`, `None`, `Ok` and
`Err`. Use explicit types, ordinary finite payloads and exhaustive
matching. Verify cross-module identity, each variant and a recoverable
error path. Constructing `None` twice is legal. Moving one bound
`None` twice fails. An owned match transfers the active payload
and its cleanup duties once. No panic-based unwrapping, `?` conversion
or implicit quantum encoding is added.

#### Keeping `h` calls

The one-qubit Fourier primitive is `qft1`. It needs no import. To keep
existing `h(q)` calls, import the library function once in the module.

```qli
use std::gate::h;

unitary fn change_basis(q: QuBit<1>) -> QuBit<1> {
    h(q)
}
```

Define `h` in `stdlib/src/gate.qli` as ordinary checked source.

```qli
{{#include gate-h-v0.4.qli.txt}}
```

The wrapper transfers the linear owner once and returns the same wire.
It preserves the exact phase of `qft1`, including under coherent control.
It adds no gate, ancilla, measurement or access privilege.

Keep `h` out of the primitive table and `std::prelude`. If `h` is unbound
and the wrapper is the unique visible import candidate, report
`unknown_name` and suggest `use std::gate::h;`. Respect local bindings
and never retry a failed call as `qft1`.

### Versioned interfaces

Keep schema 2 behavior. For a schema 3 project, the following example
selects both independent facilities. The path is illustrative.

```toml
schema-version = 3

[qrate]
name = "app"
version = "0.1.0"
edition = "2026"
interface = "interface.toml"

[toolchain]
lock = "required"
```

The `interface` key alone does not require a lock. Omitting it means
an empty interface. Migrate the standard library and examples to
schema 3 where needed. Validate entry syntax first with the
[reference qrate](https://github.com/Qleisli/example) before extending
it to other qrates. This specification fixes the entry meanings and
leaves the file encoding to that qualification.

Use one hand-written file versioned with the qrate. For each relevant
declaration identify the path, specialization or parameter domain and
visibility. Record the following promises separately.

1. **Classical effects beyond the signature.** Include non-exported
   entries for private functions when required. A `channel fn` must
   also declare effects it inherits from classical calls. Checked data
   updates through `&mut` need no duplicate effect.
2. **Finite synthesis.** Specify the ordered domain, result and covered
   instances. Check the exact implementation and constructive synthesis
   data at export even if it has no callers.
3. **Static use.** Check constructive termination, purity and permitted
   reductions over the promised domain. An importer cannot use a helper
   statically without that guarantee.

Preserve each port's by-value, shared or exclusive access mode across
imports, inlining and specialization. Reject stale evidence that changes
a move into a loan, substitutes `U32` for `U<32>` or omits a linear
output. A pure call can move its input. Derive returned-reference
origins from signatures. Carry the quantum keyword and checked query
counts from source. Public visibility alone
guarantees neither synthesis nor static eligibility. Bind exact laws
and executable access witnesses independently to the resolved provider,
dependency root, revision, specialization and ordered ports.

Share checked facts inside their verified context and check each use.
A different dependency root requires revalidation or checked transport.
Importers cannot inspect private implementation details to recover
missing public guarantees. Refuse stale evidence after a change to the
provider, dependencies, effect, phase, proof or actual witness.

### Locks and migration

Keep the requested version in `qleisli-toolchain.toml`. A required
root `Qlirgo.lock` binds the resolved product pair, qualified execution
route, artifact identities and dependency graph. Only explicit pinning
can create a missing lock and only an explicit update can change the
selection. Reject unknown schema 3 fields, unsupported dependencies,
conflicts and stale or missing required locks, including via nested
manifests and direct module mappings. Never substitute a checker from
`PATH`. Ordinary checks and builds are offline.

Run `qlirgo check-interface` explicitly to compare with the previous
published qrate online. Resolve the manifest's Git URL and tag, bind
the retrieved identity and report `no_predecessor` if absent. This
outcome cannot count as success. For the first v0.4 release derive
the synthesis baseline from every predecessor `pub classical fn`.
Reject loss or narrowing of a synthesis or static-use promise even
with zero callers. Recheck every promise against the migrated body.

Qualify the actual Qleisli and qlirgo pairing, aligned by default
through v0.4.4. Keep compiler, checker, embedded library and analysis
profiles compatible. Independent qlirgo and companion qrate resolution
targets v0.4.5.

## Commands and analysis

### Entry points

| Task | Canonical entry point | Owner and scope |
| --- | --- | --- |
| Interactive session | `qleisli` with no arguments | Start the QLT-backed REPL and display the [startup banner](#repl-startup) before the first prompt. |
| Check a source project | `qleisli check` | The compiler and the independent native verifier. |
| Run or sample | `qleisli run`, `qleisli sample` | Bounded simulation of a checked subject. |
| Mathematical tests | `qleisli test` | QLT discovers and runs `.qlt` suites. |
| Investigate a failure | `qleisli debug` | QDB explains obligations and checks bounded repairs. |
| Inspect resources | `qleisli profile` | QCP profiles the actual selected artifact. |
| Project workflow | `qlirgo check`, `qlirgo test`, `qlirgo debug`, `qlirgo profile` | Resolve the pinned project and invoke the corresponding Qleisli operation. |
| Check a published predecessor | `qlirgo check-interface` | Explicit online migration check, separate from `check` and `build`. |
| Suggest uncomputation | `qleisli think uncompute` | Isolated opt-in experiment. `think` alone is a command group. |

Standalone `qlt`, `qdb` and `qcp` binaries are for development.
Qleisli distributes the analysis suite. Through v0.4.4 qlirgo distributes
`qlilint`, `qlifmt` and `qlidoc` for linting, formatting and documentation.
Expose the real product, versions and toolchain in version output and
diagnostics. A project adapter cannot replace the compiler or verifier.

### Shared analysis contract

A versioned request and result envelope identifies the invocation, tool,
method and profile, exact captured subject, independently requested
claim, relevant toolchain, limits, assumptions, provenance, status and
tagged payload. Negotiate capabilities per method. Validate the version,
required fields and permitted extensions. A reference consumer must
distinguish an unsupported method from a failed mathematical claim
without parsing prose.

Bind source and dependency bytes, selected declaration, static arguments,
public effects, provider and proof identities, ordered uses, original
requirements and analysis settings. Also identify the actual Core,
circuit, target and cost model where applicable. Track source locations
through generated code. Keep partial diagnostic subjects distinct from
accepted ones. Revalidate after persistence or process transfer. Reject
replayed replies and substituted inputs. Reports cannot issue handles.

Separate a completed pass or mismatch from missing or invalid evidence,
invalid input, unsupported analysis, inconclusive checks, budget violations,
resource exhaustion, cancellation and transport failure. Report declared
limits separately from measured usage. Distinguish simulation, exact
comparison, checked proof, structural count, estimate and certified
bound. Give machine clients stable diagnostic codes and explicit
version and exit behavior.

### REPL startup

Every time `qleisli` starts an interactive session with no arguments,
the REPL **must display the [Qleisli ASCII banner](qleisli-mark-v0.4.txt)
as its first output**, before the first `qleisli>` prompt. Display it
exactly once per session. Draw the Q mark on the left and the lowercase
`qleisli` wordmark above the session information on the right.
Use the running version and edition.

The v0.4.0 banner uses 16 lines and at most 78 terminal columns.
It holds only printable ASCII characters, U+0020 to U+007E, so each
character occupies one cell in every terminal and font. The diagonal
edges of the Q and the chevron advance two columns per line as `\_`
and `_/` steps. Keep the divider in column 38 and leave one blank
line before the first prompt.

```text
{{#include qleisli-mark-v0.4.txt}}

qleisli>
```

Subsequent prompts, including those after a rejected submission, omit
the banner. Subcommands and machine-readable output never include it.

### Interactive evaluation and sampling

The REPL stores a deterministic multiline source snapshot. It retains
no live quantum state. Build each candidate separately against pinned
modules and dependencies. Commit a source-only submission after the
ordinary whole-project check. For a combined edit and evaluation,
generate inspectable preparation and observation code and check the
complete candidate. Execute the same accepted object via QLT. Commit
only when evaluation, numerical validation and every requested assertion
succeed. A run-only request never edits the snapshot.

A failed cell names its source and leaves the previous snapshot usable.
Apply explicit budgets for qubits, ensemble size, evaluation, output
and time. Check the interactive and batch paths on one-qubit, Bell
and asymmetric basis inputs. In a pinned numerical environment require
equal round-tripped `f64` results and agreement with independent values
within `10^−12`. These are numerical regressions.

For shots, initialize `splitmix64-v1` once per request and use a fresh
quantum state per shot. Preserve observation order and the continuous
random stream. `qleisli sample --counts` groups the same shots as
default text output. Print one `<bits>: <count>` line per observed
outcome in lexicographic order. JSON v1 preserves individual shots.
Combining JSON v1 with `--counts` is a usage error. Keep default
outputs and sampling limits unchanged.

### QLT, QDB and QCP

**QLT** parses tests separately from program source. Check finite exact
`denote` comparisons against independent Fourier and permutation
references, including QFT2, QFT3 and an arithmetic client. A standalone
test of a reference `fn` supplies an input, precision and independent
exact weights. This finite check cannot prove a provider's full law.
It needs no invented provider, simulator or target. A different but
normalized law must fail the assertion. Use the shared execution bridge
for closed protocols and QCP's structural metrics for `cost`.
Include source-linked documentation tests.

Use the following joint laws as deterministic reference fixtures. The
incorrect programs must pass ordinary admission and fail the mathematical
test. Each listed string has equal probability in its row.

| Experiment | Correct output support | With only the conditional Z removed |
| --- | --- | --- |
| GHZ feedback, helper measured in X, then decoded bit | `00`, `10` | `00`, `11` |
| Teleport one half of a Bell pair, emit both syndrome bits and two decoded bits | `0000`, `0100`, `1000`, `1100` | `0000`, `0100`, `1010`, `1110` |

For GHZ measure the helper once. Use
`let (control, m_out) = fanout(m);` with the
[classical helper](#classical-and-quantum-ownership). Apply the
correction using `control` and return `(m_out, decoded)`. Keep the
split when omitting the correction. The unused control is legal.
Alternatively bind `let flag = Bool::from(m);`, use `flag` for the
correction and return `(Bit::<1>::from(flag), decoded)`. Check that
both versions give the same joint law and residual state.
For teleportation apply the same rule separately to phase and parity,
or borrow them for feedback and move them after the loans end.
Preserve both original measurements and the syndrome order. Reject
`(m, m)` during source checking, before QLT compares probabilities.

**QDB** links a QLT failure to its original requirement, source, Core
and evidence. Distinguish a proved mismatch, a missing witness, an
invalid subject and an undecided obligation. Replay at least one
exact witness independently in Lean. Include phase, axis, restoration
and instrument counterexamples.

**QDB-5 is a release gate.** Start only from an independently established
specification, quantum-law or access failure. Freeze both clause sets,
the independent reference functions, their dependency closure,
assumptions, precision, providers required by the claim, imports and
verification settings. Generate a bounded
implementation-only diff and recheck every original obligation on the
candidate. Keep the requirement identity fixed while recording distinct
implementation identities. Present a checked proposal only after all
applicable checks succeed.

- An ownership error alone never triggers repair. Reject any candidate
  that moves a classical input twice or loses a quantum owner.
- Demonstrate a distribution mismatch, an exact phase defect hidden
  by matching marginals, and a broken or absent required executable
  adjoint or control implementation.
- Reject a partial fix that breaks another requirement, weakened
  assumptions, removed access demands, changed tooling, forged results
  and stale evidence. A conforming program, missing proof alone,
  unrelated error, timeout or unsupported case produces no repair.
- Qualify deterministic offline search and replay with pinned positive
  and negative cases on the release candidate. Record unresolved
  cases. Model availability cannot determine release readiness.

**QCP** reports structural operations without dense denotation. Count
uses rather than shared definitions. A zero repetition contributes no
body executions. Peak workspace is the maximum simultaneously live
allocation, including restored ancillas. Depth uses a declared dependency
and scheduling model. Distinguish logical gates, bookkeeping, expanded
controls, target decompositions and unknown costs. Demonstrate one
versioned reference target adapter with compatibility checks, unmet
capabilities, cost attribution and reproducible machine output.

Both logical and lifetime profiling consume the same checked Core
for a fixed entry and coefficient domain. Check metric support after
common lowering. An unavailable schedule cannot trigger a change of
domain or a second source translation.

**Experimental uncomputation** in v0.4.0 is separate from QDB-5.
Only explicit `qleisli think uncompute` may request a model-generated
cleanup edit. Require configured limits, isolated requests,
redaction and an offline failure path. Independently check exact
restoration and the action on retained outputs and references. Present
a reviewable source edit with replayable evidence. Require ordinary
`qleisli check` on the edited source. If proof is missing, report the
unresolved owner and offer no edit. Ordinary compilation never inserts
cleanup, calls the model or emits a modified artifact. The pilot's
explicit `qleisli run --qraii=PATH` rechecks an existing proposal
offline. The release must qualify without access to a model.

#### QLT suite accounting

Charge each assertion for the work it performs. Bound collection,
evaluation and report storage under explicit budgets. Remove the
fixed assertion count. Track exact comparisons and simulation
separately. Each simulator call can spend at most the smaller of its
own allowance and the suite balance. Release unused reservations on
every exit. Work already performed counts even on failure or
cancellation. If usage cannot be established, stop the suite and
mark the missing measurement. Never record it as zero.

For example, eleven `probabilities` assertions that take six simulator
steps each consume 66 steps, leaving 9,999,934 of 10,000,000. A per-call
allowance of one million steps leaves that total unchanged. Splitting
the assertions across files in one invocation cannot reset the balance.
With only six steps left, allow a final six-step call under that same
per-call limit. In a separate run requiring seven, refuse the seventh
step before spending it.

For that refusal, compare text, JSON and `--work`. Require agreement
on the failed assertion, original span, stage, scope, counter, units,
usage, pending charge and limit. Also compare the missing-usage status
on interruption. Preserve assertion order, comparison tolerances and
the distinction between an exhausted budget and a mathematical failure.

### Diagnostics

- Report independent source errors in deterministic source order up
  to the documented cap. Charge the work and suppress cascades from
  poisoned bindings. In `qleisli.result` v1 any error yields
  `outcome = "error"`, `result = null` and no executable output.
- Report `ownership` at the offending reuse. Name the binding or field
  and show each relevant earlier move on continuing paths as a related
  location in text and JSON. Preserve the original spans through
  specialization. Distinguish measuring a register twice from moving
  its result twice. An unused ordinary value needs no repair.
- A [budget refusal](#work-and-memory-budgets) identifies the stage,
  scope, counter, limit, usage, next charge with units and original
  source span. Identify the assertion for a suite failure.
  An exact expression such as `2^n` with the value of `n` can describe
  a charge too large to materialize. Report the exhausted budget
  separately from invalid source and unsupported operations.
- Report each independent quantum leak and outstanding cleanup duty.
  Name conflicting owners at branch joins and identify both arms.
  For leaked scratch suggest checked cleanup in a unitary or returning
  the owner in an isometry. Never recommend discard in either. Avoid
  suggestions to opt into `Copy`, clone a quantum owner or insert
  implicit measurement.
- Suggest a visible canonical near match or the exact import for a
  unique visible candidate. Bound and sort candidates. No automatic
  correction, private name disclosure or fallback lookup.
- Emit source-evidence call frames only for uniquely mapped occurrences
  in the checked snapshot. Report missing or ambiguous provenance
  honestly. Project and selected-entry errors use the same renderer.
- A verbose successful check identifies its lowering route, source
  scope and actual native check, including unknown or unperformed
  steps. Preserve default output.

## Qualification and delivery

### Proof scope

Follow the [authority hierarchy](../reference/authority.md) and the
[adopted interpretations](initial-interpretations.md). The table
summarizes implementation duties under edition 2026. It grants no
additional constitutional interpretation.

| Obligation | Subject and required relation |
| --- | --- |
| QS-2026-01, Soundness | The actual accepted program satisfies its independently defined typing, classical usage, linear quantum ownership, effect and meaning obligations. A requested functional property needs its own binding. |
| PR-2026-01, Physical Realizability | Each admitted realization implements the identical accepted meaning under the declared target and workspace premises. An emitted artifact claim also binds the actual bytes. |
| RS-2026-01, Resource Safety | Account for every permitted path with finite, statically computable bounds in the stated model. Preserve or independently replace the bounds through each transformation. Families need justified bound functions. |

EXACT-2026-01 applies across all three. A numerical tolerance cannot
replace an exact obligation. A coefficient embedding from R₃ to R∞
preserves denotation. It supplies no gate decomposition, target capacity
or resource certificate. Distinguish a Core bound from a closed target
certificate and from a symbolic family bound. An opaque provider needs
explicit evidence. Checker work limits do not bound circuit cost. See
[realization and resources](../reference/realization.md).

The [two protected guarantees](initial-guarantees.md) cover ownership
and classical scope of the original selected ordinary QLV1 decoded
root, with or without its optional request. Preserve their exact premises,
original bytes, root bindings, independent meanings and live evidence
under the same admission authority. Keep scoped compatibility until a
reviewed successor has checked transport or direct proofs. A different
Core representation cannot inherit those guarantees by name.
The v0.4 checks for primitive copies and affine moves require their own evidence.
The existing classical scope guarantee alone does not establish them.

Prepare an isolated `lean-constitutional/` environment with pinned Lean
and Mathlib, one-way access to the actual production verifier and
paradigm-parametric proof foundations. Keep reference statements independent
of implementation imports. Recheck the proofs when the verifier changes.
All three broader obligations and the exactness supplement have pending
proof or enforcement work. Publish the precise scope, assumptions and
gaps for every pre-v1 claim.

**Illustrative arithmetic example.** In a fixed basis, let
`R_k = ℤ[1/2, ζ_(2^k)]`. In an adjacent quadratic layer with lower ring
equal to the fixed subring, membership of a matrix in the lower layer
is equivalent to entrywise invariance under the nontrivial automorphism.
Thus a changed entry obstructs direct exact realization using lower-ring
gates under those premises. A numerical cost bound needs more. For
example, a valuation-based measure must be invariant under free operations,
have proved increments per charged gate and account for the actual
ancillas and any restored catalyst. No such general bound is assumed.

### Source-to-Core convergence

The source-to-Core milestone (M3) requires **one producer and zero
route-dependent lowering gaps** across the admitted overlap.

#### One program across commands

Start with the language accepted by v0.3.5. Fix the
[`basis-phase4` input](https://github.com/MGYamada/Qleisli/blob/main/tests/fixtures/authoring_sessions/command-routes-v035/basis-phase4.qli)
and its expected results first. After the prerequisite IR definitions
and transport checks, implement the shared path and retire the public
IR selector. Do this before changing the default ownership rules or
renaming operations. Migrate the fixture alongside each language change
and retain the original as its predecessor. Full M3 includes the migrated
cases and their additional obligations.

The pure entry applies a coherent two-bit `basis` table followed by
`phase::<1,4>` on its second output. For each pair of bits the required
action is

$$
|a,b\rangle \longmapsto
e^{2\pi i(a\oplus b)/16}\,|a,a\oplus b\rangle .
$$

Start the closed entry in `|+0⟩`. The table correlates the bits. Seven
more sixteenth turns give eight in total, changing the sign of `|11⟩`.
Undo the correlation with CNOT and apply `qft1` to the first bit.
Read both bits in written order. The only outcome is `10`. Dropping
the phase operations gives `00`. Dropping the table gives four equally
likely outcomes. Check the pure entry separately, since conjugating
the phase can leave this final distribution unchanged.

| Coefficient domain | Required outcome |
| --- | --- |
| `R_infty` | Accept the shared Core for each requested entry. Project and named runs, QLT and executable examples must agree on `10` where that domain is selected. Profile the pure entry separately. |
| `R_3` | Reject the sixteenth turn with `coefficient_domain` at the phase expression before combining rotations. Preserve the eighth-turn positive control. |

Report unmet requirements separately from relative mismatches. A
coefficient restriction on a consumer cannot excuse a source refusal
in the wider domain. Exercise the wider domain through the common
producer for each consumer and record any later metric limit separately.

Users choose the coefficient domain with `--paradigm`. Remove
`--ir-profile` from public source commands, help and suggested remedies.
Diagnose the retired option and show how to omit it. Preserve the
entry, module map, inputs and domain. Internal compatibility tests
may select a representation explicitly. An adapter cannot change the
accepted language or drop evidence.

#### Completion checks

1. Trace project commands, `--entry`, QLT, both default and `--lifetimes`
   profiling in QCP and executable documentation tests to the same
   producer or its checked output, bound to the requested program.
   Test legacy profiles internally and public commands without an IR
   selector. Check dependencies in CI
   for alternate emitters, including ones behind a common wrapper.
2. Fix the resolved entry, specialization, inputs, dependencies and
   coefficient domain. Compare the typed Core subject and obligations
   before consumer projections. Mutate source and provider identity,
   ports, axes, transfers, effects, control access, phase, outcomes and
   evidence separately. Require rejection of altered source-use evidence
   even when the lowered result is unchanged. In particular, check the
   resolved types, conversions, copies and moves independently in Lean.
   Change a `U<32>` move to a `U32` copy without changing the bits and
   require rejection.
3. Carry forward the versioned v0.3.5 matrix.
   Map migrated fixtures to their predecessors. Set expectations and
   applicability by construct, route, profile and stage before running.
   Cover `basis`, `with_computed`, runtime `if`, reachable and unrelated
   `ctrl`, eighth and sixteenth turns, the [combined case](#one-program-across-commands)
   and the ownership cases below.
   Fail CI on any regressed cell. Lower the committed mismatch ceiling
   with each improvement. Review changes to coverage separately.
4. Require every applicable positive case to reach its expected Core
   meaning with all evidence. A skipped test, a common refusal or an
   incorrect result fails even at zero mismatches. Compare each profiler
   metric at its declared stage. Record genuine downstream capability
   refusals separately after checking common lowering.
5. For each [work and memory counter](#work-and-memory-budgets), compare
   Rust and Lean charges and decisions one unit below, at and one unit
   above the limit. Hold the other counters within budget. Only the
   last case exceeds the limit. Include unused imports and unreachable
   declarations. Separate per-entry charges from project, suite and tool
   budgets. Require the same failure class, code and original source span
   in text and JSON wherever supported.
6. In the v0.4 matrix, add a seven-bit full readout and update `word8`
   and `word9`. Keep `narrow7` as a distinct one-bit result. Compare
   project commands, named `--entry` commands, QLT and executable
   documentation under equal budgets at the same stage. Require the
   same decision on each full readout. Count a capacity refusal against
   a successful peer as a mismatch, even if the v0.3.5
   [command table](../reference/command-support.md) marked it `N`.
   Preserve every previously accepted case under the budget migration,
   including its meaning, exact phase and axis order.
7. Have CI scan for width constants and other capacity thresholds.
   Require a classification and a boundary test for each addition.
   Reject fixed cutoffs based on width, arity, depth or count alone.
   Distinguish semantic rules, encoding constraints and target capabilities
   from budget checks. Cover the loader, importer, ordinary carriers,
   contract evaluation, basis tables, instrument checks, lowering, QLT
   and QCP in the scan.

Agreement across routes supplies regression evidence. Each claimed
source-to-Core correspondence requires independent Lean validation.

#### Capacity regressions

Use adequate budgets for the following positive cases. Retain each
v0.3.x observation under its original version. For each applicable
stage, also test a smaller but more expensive request that exhausts
the predicted counter. Exercise costs below, at and above each limit.
Preserve negative controls for invalid programs.

| Case | Required comparison |
| --- | --- |
| [Input structure](#source-structure-and-specialization) | Load 56, 57 and 58 small local modules with the same bundled sources. Check 63, 64 and 65 fields, variants, arguments and exhaustive arms. Reject a missing or repeated label. |
| Loader compatibility | At shared costs `B−1`, `B` and `B+1` for a limit `B`, compare default CLI, explicit legacy CLI and direct API loads of each snapshot with nonbinding extra byte limits. Require identical source identity and charges. Only the last cost exceeds the budget. Test the extra byte ceilings and conflicting flags separately. |
| Recursion | Apply a bit flip recursively 2, 3, 9, 10 and 100 times. Compare the exact permutation with parity and the measurement of a zero input with the same expected bit. Compare the common helper before charging for preparation and readout. |
| Expansion | Cross 16 and 64 frames, 256 distinct specializations and 1,024 calls or static fold iterations. Include a fold that passes its owner through unchanged. Reject an unproved recursive decrease. |
| Repetition | Test 0, 1, 255, 256, 257, 4,095, 4,096 and 4,097. Compare nested counts of 2 and 256 with both `2^9` and 512. Check small powers independently by expansion. |
| [QLT suite](#qlt-suite-accounting) | Run eleven cheap coin assertions in one file and across files. Exercise 255, 256 and 257 assertions. Include a final call whose allowance exceeds the balance but whose actual work fits. Check failures, cancellation and missing usage reports. |

**Recursive preparation and cleanup.** Build two qubits recursively
using `put_bit` in the selected `if static` arm. Prepare each in
`|+⟩`. Repeat with explicit insertions. In both cases use
`with_computed` to compute parity, apply a half turn to the flag and
uncompute it. Require `11` with probability one after applying
`qft1` to each data qubit and measuring both. Independently check
the sign on every odd-parity input, the unchanged even-parity inputs,
linear extension to arbitrary references and clean return of the flag.
Detect a changed phase and reject dirty or correlated scratch at release.

### Required checks

| Area | Evidence to collect |
| --- | --- |
| [One-qubit Fourier gate](#keeping-h-calls) | With and without the implicit prelude, check direct `qft1(q)`, imported `h(q)` and the missing-import diagnostic. Compare exact operators, wire order and gate counts, including permitted controlled and adjoint uses. Reject a second use of the input owner. |
| [Phase precision](#phase-precision-and-budgets) | Compare Rust and Lean one unit below, at and above each budget. Only the last case exceeds the limit. Check both domains and the [exact contract](#exact-phases-in-function-contracts) with its altered reference. |
| Source | Check positive and negative cases independently of the implementation. Include classical and quantum higher-order calls, erasure, capture refusal, zero-width interfaces, wrong effects, conflicting loans and exhausted limits. |
| [Static callables](#callables) | Accept `tensor(xx, xx)` and the migrated two- and three-bit phase estimation programs. Check controlled powers 1, 2 and 4, the surviving target and every use of the provider. Reject evidence for a different provider or the wrong relative phase. |
| [Integer comparisons](#integer-comparisons) | Check `reuse_test` at zero and the largest `U32` in all three uses. Compare signed `−1` with zero. Reject mixed types, out-of-range literals and reuse of a moved indexed operand. Test both result types for bit and Boolean equality. |
| [Classical branches](#using-facts-from-a-classical-branch) | Check `keep` at zero and at the largest `U32`. Reject a call with the guard reversed, a stale fact after a write, an unsupported comparison and an effectful term. |
| [Static signature premises](#static-premises-and-signature-formation) | Admit `id_word` at one and 32 and reject zero, an absent or late static domain guard, and a value-only width premise. Compare aliases, quantum sugar, imports and explicit specialization across the common Core path. |
| [Loop contract invariants](#using-loop-invariants-to-prove-contracts) | Replay initialization, actual-call premises, every continuing edge and each exit of `count_ten` and a quantum carry fixture. Refuse a wrong initialization, changed update, early exit with the wrong result and stale evidence; distinguish termination and normalized law claims. |
| [Generic guarantees](#checking-a-generic-guarantee) | Prove a clause at width two and refute it at three. Reject generalization from samples, private facts across imports and cyclic evidence. Check a separate family proof and one covered instance. |
| [Function contracts](#function-contracts) | Round-trip absent, individual, paired and repeated clauses. Reject missing braces, retired declarations, a false premise, a false conjunct and a stale imported guarantee. Compare Core obligations across commands. Test the zero-width call, the constant-zero counterexample and the [half-divergent experiment](#the-distribution-contract). |
| [QDTS clauses](#clauses-as-qdts-propositions) | Compare local, imported and specialized calls. Rename a binder, then change its binding. Preserve the first goal and reject stale evidence for the second. Reverse the guarded subtraction premises. Reject an omitted conjunct, a changed experiment and a proof for another provider. |
| Borrowing | Compare the [borrowed calls](#borrowing-mutation-and-release) with explicit pure functions. Check both inputs to [`set_one`](#returned-references) and [`flip`](#values-in-a-contract). Reject a bare exclusive parameter in a clause, a changed shared value, a false origin, an early loan end or a missing or duplicated write-back even when the ordinary result agrees. Exercise all three uses of `set_one`. |
| Lens lowering | Check `(a, b) ↦ (1 − a, b)` on all four bit pairs in an internal test. Require one transfer of the pair and one reconstruction. Reject passing the original pair by value to both `get` and `put` even if the output bits agree. |
| Guards and references | Test [`pending`](#reading-a-guard) on both bits. Check an initial and a later false guard. Reject a consumed carry flag and a reference returned through a local callable before erasure. |
| Oracles | Compare the [ordered result](#ordered-result-of-a-lift) across a qrate boundary. Exercise the [direct call and both lift refusals](#preconditions-for-a-coherent-lift). Reject swapped updates and an omitted zero-width field. Check [prefix bounds](#counts-on-returns-and-prefixes) before and after a query, a normal return and an unequal early return. |
| Control and repetition | Test [same-interface checks](#control-and-repetition) at zero width. Reject unequal ports even at power zero and refuse missing control evidence on matching ports. |
| Quantum views | Compare [exclusive targets](#exclusive-targets) and [coherent controls](#coherent-controls) with explicit owner flow in Lean. Check ordered axes, exact phase, entangled references and both CNOT examples. Reject an in-range misrouting, an altered branch sign, overlapping views, missing control evidence and a lost or duplicated root. |
| Generation | Compare one pure helper across all three uses. For `qfor static`, check explicit and implicit `yield` with `carry mut` and reject a plain exclusive carry. Exercise both quantum runtime loops with tuple and single-owner cases. |
| Families | Replay the base, step and fold rules. Include a positive-width base and a domain with gaps. Compare small exact instances and record large structural costs. Mutate a child, substitution, phase and ordered port separately. |
| Cross-qrate | Check imported static use, synthesis, hidden private effects and derived reference origins. Repeat a locked workflow twice offline with unchanged lock bytes. Refuse altered captured inputs, incompatible tools and forged replies. |
| Pipeline | Compare independent exact semantics across stages, including unnormalized outcome maps and joint reference states. Report the first divergent stage and retain both artifacts. |
| REPL startup | Capture two independent launches of bare `qleisli`. Check the ASCII banner, column alignment and blank line before the first prompt. Check that subsequent prompts, subcommands and JSON output omit the banner. |
| Analysis | Run the QLT protocol fixtures, QDB-5 offline qualification, QCP target and capacity checks, and interactive versus batch replay on the selected toolchain. |

**Ownership fixtures.** Keep the v0.3.5 expectations versioned. Check
the following cases on every applicable v0.4 route.

| Case | Accept | Reject |
| --- | --- | --- |
| Classical transfer | An unused ordinary binding, a chain of moves and two shared reads followed by a move | A second move of `Unit`, an indexed integer, a tuple, a nominal value, an affine field or a measured bit. Moving out of a loan also fails. |
| Unrestricted values | Check `divrem` and `reuse` in all three classical uses. Test repeated field reads and both round trips for all eleven pairs. Include both bits, integer extrema, wraparound and signed Euclidean division. | Implicit conversions, wrong widths, signedness changes, reuse of the moved input or copying a tuple of primitives |
| Generic register | One structural transfer of `Bit<N>` for symbolic `N` and at 0, 1, 255, 256 and 2048. Check that no step allocates space exponential in `N`. | Two by-value identity calls on the same input, even if the calls disappear during specialization |
| Paths and cleanup | One move per mutually exclusive arm, a replaced carry and one release of a moved resource | Use after a conditional move, a stale value on a back edge or a lost release duty |
| Mixed product | Leave a bit unused and return the accompanying `Q<Unit>` | Lose the zero-width quantum owner or transfer it twice |
| Explicit fanout | Check both inputs in all three uses. Both `fanout` and `reuse` on one fair measurement yield `00` and `11` with probability 1/2 each and zero mass elsewhere. | Reject a double move at the source. Check the single measurement in the history and detect independent resampling in the joint law. |

**Cross-qrate phase.** Replace `I` with `−I` at the same signature,
specialization and public effect. Without an exact identity promise,
both pass the ordinary channel check. Reject the old control receipt
for `−I`. The caller can succeed if the checker independently derives
fresh evidence. Where control is supported,
use phase-correct evidence for each provider. Prepare the control in
`|+⟩` and measure it in the X basis after positive control. Require
`+` for `I` and `−` for `−I` with certainty. Separately, if the provider
promises the exact identity operator, reject `−I` even without control.

**Cross-qrate access.** In a separate fixture, publish a bit flip and
specialize explicitly. Its independent distribution reference is
constant in precision `m` and assigns all mass to `1 − x` for input
`x`. Check exact equality to `flip_kernel` and application access
separately. Require an executable adjoint and both inverse equations
for reverse access. Withhold public control evidence and derivation
rules. Accept `requires { IsControllable(f) }` on the consumer but
reject the specializing call even if the private body admits control.
Then export the correct control operation and phase law. Reuse the
same `f` for control and a controlled square. Freeze these explicit
cases for later inference comparisons.

**Experimental loop fixture.** Compare 15-to-1 distillation using
`qloop` and `qwhile` with the same finite `qfor static` attempt.
For independent Z errors of probability `p`, ideal Clifford operations
and fresh trials, the syndrome is the XOR of the faulty nonzero
four-bit masks. A zero syndrome accepts. An odd number of faults gives
a logical Z error. Check the signed phase and all masks, one- and
two-error rejection and 35 undetected triples. The reference acceptance
probability is `a = (1 + 15(1−2p)^8)/16`. After `N` attempts the unfinished
mass is `(1−a)^N`. At zero attempts the dummy owner is no successful
output. Compare the complete terminating instruments, keeping the
conditional error probability distinct from the joint error mass.

Here `N` counts attempts, each a complete call to `distill15_once`.
In the [header recurrence](#runtime-loops), compare `W_N` for `qloop`
with `W_{N+1}` for `qwhile` on their initial states, projecting
away the classical flag on exit. After the last allowed attempt
evaluate the `qwhile` guard once more. On retry keep the unfinished
owner and stop before the next body. Charge no extra attempt.

| Attempt budget | `qloop` exit mass | `qwhile` exit mass after the final test |
| --- | --- | --- |
| 0 | 0 | 0 |
| 1 | `a` | `a` |
| 2 | `a + (1−a)a` | `a + (1−a)a` |

At `p = 1/2` the one-attempt exit mass is `1/16`. Stopping `qwhile`
before the final guard would report zero.

Test the syndrome once. End the loan on a carried success flag before
each edge. On retry explicitly discard the rejected quantum candidate
even when the old flag goes unused.

### Ecosystem and release evidence

Follow **Ecosystem as Harness**. Authors record dependencies, contracts
and evidence. The compiler and verifier enforce the same rules on human
and generated programs. Project tools preserve locked identities,
analysis tools disclose assumptions and CI rechecks the packaged
combination. The longer-term sustainability, security and alignment
principles guide compatibility, provenance and common tooling.

- Keep the conformance suite separate from the [external corpus](https://github.com/MGYamada/Qleisli/blob/main/corpus/POLICY.md)
  and from protected historical regressions. Replace obsolete conformance
  expectations only after review. Exercise admitted QuantumKatas,
  Qualtran Bloqs and PennyLane Demos inputs with pinned provenance
  and notices. Prefer corpus evidence before expanding the library.
- Require a machine-checked library admission record covering semantic
  home, foundational need, effect and ownership contract, independent
  tests, evidence, examples and applicable analysis checks. Explain
  exceptions. Specialist algorithms belong in ordinary qrates.
- Reserve official identities including `qleisli`, `std`, `qlt`, `qdb`,
  `qcp`, `qlirgo`, `qlilint`, `qlifmt`, `qlidoc` and `qleisliup`.
  Reserve the [30 community names](#community-name-reservations) separately.
  Reservation confers no semantic authority or package delivery promise.
- Supply a clean first-run sequence, a tested 30-minute guide, a small
  formatted golden example set and an editable playground prototype
  with a QLT result and explicit unsupported or unavailable states.
  Use the [selected Qleisli logo](https://github.com/MGYamada/Qleisli/tree/main/assets).
  Check the vector master, wordmark, monochrome and small light/dark exports.
- Distinguish required, preferred, equivalent and discouraged forms in
  machine-retrievable authoring examples. Pair common mistakes with
  diagnostics. On held-out tasks record first-pass success, bounded
  retries, recurring errors, assistance and diagnostic ablations. Run
  a smoke subset in CI and record the full benchmark separately.
- The v0.4 process target is a pull-request limit of 25,000 changed
  lines, counting additions and deletions. Verify enforcement independently
  of the compiler and the current repository budget.

### Scope boundaries

Additional shorthand for controlled identity arms, symmetric diagonal
phase notation and richer coherent `qmatch` patterns need individual
review. Any controlled shorthand must preserve the +1 identity arm,
disjoint ports and checked access. Symmetric phase syntax must preserve
sign, power, reference action and output order. Coherent patterns must
partition the finite input exhaustively and disjointly, with compatible
owner flow, phase and access on every arm.

The shared Lean proof and classical computation DSL and the separate
Lean interop program are scheduled across v0.4.1–v0.4.9. Preserve
the clause sources, typed statements, checked subjects and executable
projections for [the v0.5.0 extension](#extending-the-clauses-in-v050).
At that transition replay the same sources with the extended elaborator
and compare the reconstructed goals. Include `ensures { result == x }`,
a final write-back and a full distribution law. Check a named dependent
relation such as `ensures { R(x, result) }` separately.

The v0.4.0 premise `requires { IsControllable(f) }` keeps its spelling
and meaning. In v0.5.0 the selected `ControlProvider(f)` supplies
executable data and its `ensures` clauses state the laws. A further
requirement such as `requires { IsAdjointable(f) }` needs the selected
executable reverse operation and its checked laws. Keep the full
distribution theorem whenever `law` is requested.

The [v0.4.0 uncomputation experiment](#qlt-qdb-and-qcp) proposes edits.
Deterministic construction of certified cleanup belongs to the opt-in
v0.5.0 qRAII profile. Neither grants an implicit quantum `Drop`.

Broader classical indices, `!{...}`, broader inference and runtime
`for` and `qfor` belong to later work. No
v0.4.0 requirement depends on their completion or on delivering the
[six v1 algorithm families](../imaginary-v1/index.md).

## History

### Runtime loop carry

[#885](https://github.com/MGYamada/Qleisli/issues/885) and
[#988](https://github.com/MGYamada/Qleisli/issues/988) leave `carry mut`
and implicit `yield` open for `qloop` and classically guarded `qwhile`.
The decision to support tuple carry in these loops is independent of
the `carry mut` rule for `qfor static`.

### Issue coverage by stage

As of 29 December 2026, 135 issues carry the `0.4.0 TODO` label.
Of the 128 open issues, 125 have stage markers in their titles.
The tables group these by the stage at which the work should reach
its stated scope. Three open issues have no stage marker.
The review includes [seven closed records](#closed-design-records).
Earlier work carries forward. An experiment is due as an experiment.
A stage conveys neither completion nor a separate release gate.

- **[alpha]** defines the language, the independent obligations and the
  interfaces that consumers need. Freeze these rules before integrating
  the dependent features.
- **[beta]** exercises them together across the compiler, library, tools
  and example programs, including the explicitly limited experiments.
- **[release]** checks the combined candidate, negative regressions,
  onboarding, distribution and policy. Start prerequisite work earlier.
  For example, QDB development runs alongside QLT, while the mandatory
  offline repair qualification belongs to release.

The maintainer settled the named-call view forms, the two oracle lift
spellings, ordinary surface extensions and binary
callable combinators in the 18 December review. Both classical loops return
`Unit`. Division and remainder take only a static positive divisor and
round Euclidean, and runtime divisors move to v0.5.0
([#1303](https://github.com/MGYamada/Qleisli/issues/1303)). The selected CLI starts the REPL with bare `qleisli`
and displays the ASCII banner before the first prompt. It keeps counts text-only and uses
`qlirgo check-interface` for the online check. These decisions take
precedence over conflicting examples in the linked discussions.

The 24 December [function contract decision](#function-contracts)
in [#744](https://github.com/MGYamada/Qleisli/issues/744) supersedes
the 18 December reference declaration syntax. [#332](https://github.com/MGYamada/Qleisli/issues/332)
checks both clauses in v0.4.0. [#1060](https://github.com/MGYamada/Qleisli/issues/1060)
and [#1113](https://github.com/MGYamada/Qleisli/issues/1113) extend their
interpretation in v0.5.0.

The 25 December [QDTS clause design](#clauses-as-qdts-propositions)
connects the frontend in [#61](https://github.com/MGYamada/Qleisli/issues/61)
to the [v0.4.9 handoff](https://github.com/MGYamada/Qleisli/issues/1103).
The [shared elaborator](https://github.com/MGYamada/Qleisli/issues/1127)
and [provider checks](https://github.com/MGYamada/Qleisli/issues/1129)
extend the same rules in v0.5.0.

The 21 December [ownership decision](#classical-and-quantum-ownership)
in [#1374](https://github.com/MGYamada/Qleisli/issues/1374) ends the
temporary copy exceptions in [#1373](https://github.com/MGYamada/Qleisli/issues/1373).
On 24 December [#1431](https://github.com/MGYamada/Qleisli/issues/1431)
introduced the [eleven unrestricted primitives](#unrestricted-primitives)
and their explicit conversions. The indexed types in
[#325](https://github.com/MGYamada/Qleisli/issues/325) and
[#604](https://github.com/MGYamada/Qleisli/issues/604) keep their affine rule.
The [source-to-Core checks](#source-to-core-convergence) in
[#382](https://github.com/MGYamada/Qleisli/issues/382) M3 and
[#625](https://github.com/MGYamada/Qleisli/issues/625) extend the
v0.3.5 matrix from [#1366](https://github.com/MGYamada/Qleisli/issues/1366).

The [capacity regressions](#capacity-regressions) connect the accounting
rules in [#94](https://github.com/MGYamada/Qleisli/issues/94) to
structured powers in [#749](https://github.com/MGYamada/Qleisli/issues/749)
and checked cleanup in [#358](https://github.com/MGYamada/Qleisli/issues/358).

The [quantum access rules](#scoped-views-and-finite-iteration) carry
the exclusive and coherent roles from
[#29](https://github.com/MGYamada/Qleisli/issues/29) and
[#69](https://github.com/MGYamada/Qleisli/issues/69) into the scoped
views of [#863](https://github.com/MGYamada/Qleisli/issues/863).
The v0.4.0 `mut` requirement applies to exclusive roots.

### Open issues without a stage marker

- [#664](https://github.com/MGYamada/Qleisli/issues/664) covers
  [ordinary conditionals](#ordinary-expressions-and-modules) in all three uses.
- [#470](https://github.com/MGYamada/Qleisli/issues/470) covers the
  [qualified Fast checker](#proof-checking-and-the-analytic-boundary).
- [#1423](https://github.com/MGYamada/Qleisli/issues/1423) tracks the
  shared Lean toolchain for Qleisli and QPTL.

Outside the labelled set, [#739](https://github.com/MGYamada/Qleisli/issues/739)
proposes named module-level `Nat` constants. If adopted, repeated index
references would leave the ownership rules for registers unchanged.
This proposal carries no release gate.

### Alpha

| 60 issues · language and verification foundations | Design records |
| --- | --- |
| [Shared lowering and the source CLI](#one-program-across-commands) | [#1435](https://github.com/MGYamada/Qleisli/issues/1435) |
| [Work and memory budgets](#work-and-memory-budgets) | [#1439](https://github.com/MGYamada/Qleisli/issues/1439) |
| [Source structure and specialization](#source-structure-and-specialization) | [#1442](https://github.com/MGYamada/Qleisli/issues/1442) |
| [Classical and quantum ownership](#classical-and-quantum-ownership) | [#1374](https://github.com/MGYamada/Qleisli/issues/1374) |
| [Unrestricted primitives](#unrestricted-primitives) | [#1431](https://github.com/MGYamada/Qleisli/issues/1431) |
| [Static generation and the shared frontend](#one-definition-three-uses) | [#60](https://github.com/MGYamada/Qleisli/issues/60), [#61](https://github.com/MGYamada/Qleisli/issues/61), [#66](https://github.com/MGYamada/Qleisli/issues/66), [#669](https://github.com/MGYamada/Qleisli/issues/669), [#671](https://github.com/MGYamada/Qleisli/issues/671), [#1125](https://github.com/MGYamada/Qleisli/issues/1125) |
| [Generic functions and type migration](#breaking-changes) | [#251](https://github.com/MGYamada/Qleisli/issues/251), [#325](https://github.com/MGYamada/Qleisli/issues/325), [#326](https://github.com/MGYamada/Qleisli/issues/326), [#327](https://github.com/MGYamada/Qleisli/issues/327), [#396](https://github.com/MGYamada/Qleisli/issues/396), [#402](https://github.com/MGYamada/Qleisli/issues/402), [#425](https://github.com/MGYamada/Qleisli/issues/425) |
| [Integer families and exact phases](#finite-types-and-notation) | [#604](https://github.com/MGYamada/Qleisli/issues/604), [#836](https://github.com/MGYamada/Qleisli/issues/836) |
| [Ordinary statements, punctuation, aliases and newtypes](#ordinary-expressions-and-modules) | [#729](https://github.com/MGYamada/Qleisli/issues/729), [#730](https://github.com/MGYamada/Qleisli/issues/730), [#737](https://github.com/MGYamada/Qleisli/issues/737), [#738](https://github.com/MGYamada/Qleisli/issues/738) |
| [Classical loans, result origins and automatic release](#borrowing-mutation-and-release) | [#704](https://github.com/MGYamada/Qleisli/issues/704), [#705](https://github.com/MGYamada/Qleisli/issues/705), [#706](https://github.com/MGYamada/Qleisli/issues/706) |
| [Callable model, application, specialization and erasure](#callables) | [#328](https://github.com/MGYamada/Qleisli/issues/328), [#329](https://github.com/MGYamada/Qleisli/issues/329), [#330](https://github.com/MGYamada/Qleisli/issues/330), [#331](https://github.com/MGYamada/Qleisli/issues/331), [#333](https://github.com/MGYamada/Qleisli/issues/333), [#338](https://github.com/MGYamada/Qleisli/issues/338), [#401](https://github.com/MGYamada/Qleisli/issues/401) |
| [Product coherence, owner boundaries and axis order](#shape-order-and-phase) | [#197](https://github.com/MGYamada/Qleisli/issues/197), [#855](https://github.com/MGYamada/Qleisli/issues/855) |
| [View syntax, exclusive access and static iteration](#scoped-views-and-finite-iteration) | [#36](https://github.com/MGYamada/Qleisli/issues/36), [#863](https://github.com/MGYamada/Qleisli/issues/863), [#870](https://github.com/MGYamada/Qleisli/issues/870) |
| [Partial channels, runtime loops and ordered exits](#runtime-loops) | [#344](https://github.com/MGYamada/Qleisli/issues/344), [#885](https://github.com/MGYamada/Qleisli/issues/885), [#980](https://github.com/MGYamada/Qleisli/issues/980) |
| [First-order oracle accounting](#oracle-calls-and-exact-query-counts) | [#1208](https://github.com/MGYamada/Qleisli/issues/1208) |
| [Function contracts](#function-contracts), [quantum obligations and actual providers](#what-is-being-checked) | [#332](https://github.com/MGYamada/Qleisli/issues/332), [#341](https://github.com/MGYamada/Qleisli/issues/341), [#744](https://github.com/MGYamada/Qleisli/issues/744), [#838](https://github.com/MGYamada/Qleisli/issues/838) |
| [Proof environment, analytic completion and proof-only choice](#proof-checking-and-the-analytic-boundary) | [#677](https://github.com/MGYamada/Qleisli/issues/677), [#886](https://github.com/MGYamada/Qleisli/issues/886), [#1000](https://github.com/MGYamada/Qleisli/issues/1000) |
| [Indexed representation and structural induction](#nat-indexed-qirf) | [#884](https://github.com/MGYamada/Qleisli/issues/884) |
| [Canonical IR, generic contracts and rewrite authority](#one-core-and-a-distinct-circuit-ir) | [#153](https://github.com/MGYamada/Qleisli/issues/153), [#273](https://github.com/MGYamada/Qleisli/issues/273), [#382](https://github.com/MGYamada/Qleisli/issues/382), [#625](https://github.com/MGYamada/Qleisli/issues/625) |
| [Library architecture and semantic naming](#standard-library) | [#324](https://github.com/MGYamada/Qleisli/issues/324), [#405](https://github.com/MGYamada/Qleisli/issues/405) |
| [Public promises across qrates](#versioned-interfaces) | [#672](https://github.com/MGYamada/Qleisli/issues/672) |
| [Subject identity and protocol](#shared-analysis-contract) | [#105](https://github.com/MGYamada/Qleisli/issues/105), [#106](https://github.com/MGYamada/Qleisli/issues/106) |

### Beta

| 42 issues · integrated features and experiments | Design records |
| --- | --- |
| [Classical loans, result origins and automatic release](#borrowing-mutation-and-release) | [#336](https://github.com/MGYamada/Qleisli/issues/336) |
| [Callable model, application, specialization and erasure](#callables) | [#865](https://github.com/MGYamada/Qleisli/issues/865) |
| [Product coherence, owner boundaries and axis order](#shape-order-and-phase) | [#408](https://github.com/MGYamada/Qleisli/issues/408) |
| [View syntax, exclusive access and static iteration](#scoped-views-and-finite-iteration) | [#864](https://github.com/MGYamada/Qleisli/issues/864), [#871](https://github.com/MGYamada/Qleisli/issues/871) |
| [Indexed representation and structural induction](#nat-indexed-qirf) | [#888](https://github.com/MGYamada/Qleisli/issues/888) |
| [Library architecture and semantic naming](#standard-library) | [#152](https://github.com/MGYamada/Qleisli/issues/152), [#335](https://github.com/MGYamada/Qleisli/issues/335), [#398](https://github.com/MGYamada/Qleisli/issues/398) |
| [Pattern matching, expressions, imports, records and visibility](#ordinary-expressions-and-modules) | [#655](https://github.com/MGYamada/Qleisli/issues/655), [#656](https://github.com/MGYamada/Qleisli/issues/656), [#657](https://github.com/MGYamada/Qleisli/issues/657), [#658](https://github.com/MGYamada/Qleisli/issues/658), [#659](https://github.com/MGYamada/Qleisli/issues/659), [#731](https://github.com/MGYamada/Qleisli/issues/731), [#733](https://github.com/MGYamada/Qleisli/issues/733) |
| [Classical result types and register-wide operations](#standard-library) | [#409](https://github.com/MGYamada/Qleisli/issues/409), [#742](https://github.com/MGYamada/Qleisli/issues/742), [#1247](https://github.com/MGYamada/Qleisli/issues/1247) |
| [Controlled and symmetric phase design review](#scope-boundaries) | [#19](https://github.com/MGYamada/Qleisli/issues/19), [#20](https://github.com/MGYamada/Qleisli/issues/20) |
| [Scalability and bounded structural builds](#scale-and-assurance) | [#751](https://github.com/MGYamada/Qleisli/issues/751) |
| [Structured realization, synthesis and proof-carrying rewrites](#rewrites-and-targets) | [#132](https://github.com/MGYamada/Qleisli/issues/132), [#179](https://github.com/MGYamada/Qleisli/issues/179), [#282](https://github.com/MGYamada/Qleisli/issues/282) |
| [Command ownership and project integration](#entry-points) | [#107](https://github.com/MGYamada/Qleisli/issues/107), [#232](https://github.com/MGYamada/Qleisli/issues/232) |
| [REPL startup](#repl-startup) | [#436](https://github.com/MGYamada/Qleisli/issues/436) |
| [Interactive evaluation and sampling](#interactive-evaluation-and-sampling) | [#220](https://github.com/MGYamada/Qleisli/issues/220), [#442](https://github.com/MGYamada/Qleisli/issues/442) |
| [Mathematical testing and resource profiling](#qlt-qdb-and-qcp) | [#50](https://github.com/MGYamada/Qleisli/issues/50), [#103](https://github.com/MGYamada/Qleisli/issues/103) |
| [QLT suite accounting](#qlt-suite-accounting) | [#1443](https://github.com/MGYamada/Qleisli/issues/1443) |
| [Source diagnostics, call frames and check scope](#diagnostics) | [#216](https://github.com/MGYamada/Qleisli/issues/216), [#217](https://github.com/MGYamada/Qleisli/issues/217), [#218](https://github.com/MGYamada/Qleisli/issues/218), [#219](https://github.com/MGYamada/Qleisli/issues/219), [#702](https://github.com/MGYamada/Qleisli/issues/702), [#712](https://github.com/MGYamada/Qleisli/issues/712) |
| [Cleanup studies and experimental suggestions](#qlt-qdb-and-qcp) | [#496](https://github.com/MGYamada/Qleisli/issues/496), [#746](https://github.com/MGYamada/Qleisli/issues/746) |
| [Distillation study](#required-checks) | [#887](https://github.com/MGYamada/Qleisli/issues/887) |

### Release

| 23 issues · qualification, distribution and documentation | Design records |
| --- | --- |
| [Source diagnostics, call frames and check scope](#diagnostics) | [#112](https://github.com/MGYamada/Qleisli/issues/112) |
| [Independent repair qualification](#qlt-qdb-and-qcp) | [#51](https://github.com/MGYamada/Qleisli/issues/51) |
| [Conformance, differential checks and cross-qrate regressions](#required-checks) | [#177](https://github.com/MGYamada/Qleisli/issues/177), [#178](https://github.com/MGYamada/Qleisli/issues/178), [#334](https://github.com/MGYamada/Qleisli/issues/334), [#728](https://github.com/MGYamada/Qleisli/issues/728), [#745](https://github.com/MGYamada/Qleisli/issues/745) |
| [Theorem scope and arithmetic illustration](#proof-scope) | [#345](https://github.com/MGYamada/Qleisli/issues/345) |
| [Corpus, library quality and experimental code namespace](#ecosystem-and-release-evidence) | [#175](https://github.com/MGYamada/Qleisli/issues/175), [#176](https://github.com/MGYamada/Qleisli/issues/176), [#410](https://github.com/MGYamada/Qleisli/issues/410) |
| [First use, learning path, examples and playground](#ecosystem-and-release-evidence) | [#110](https://github.com/MGYamada/Qleisli/issues/110), [#111](https://github.com/MGYamada/Qleisli/issues/111), [#113](https://github.com/MGYamada/Qleisli/issues/113), [#114](https://github.com/MGYamada/Qleisli/issues/114) |
| [Authoring guidance and convergence benchmarks](#ecosystem-and-release-evidence) | [#227](https://github.com/MGYamada/Qleisli/issues/227), [#228](https://github.com/MGYamada/Qleisli/issues/228), [#229](https://github.com/MGYamada/Qleisli/issues/229) |
| [Ecosystem guidance and official and community names](#ecosystem-and-release-evidence) | [#233](https://github.com/MGYamada/Qleisli/issues/233), [#399](https://github.com/MGYamada/Qleisli/issues/399), [#414](https://github.com/MGYamada/Qleisli/issues/414) |
| [Change budget and paired distribution](#ecosystem-and-release-evidence) | [#417](https://github.com/MGYamada/Qleisli/issues/417), [#700](https://github.com/MGYamada/Qleisli/issues/700) |

### Community name reservations

The 30 community names reserved by [#414](https://github.com/MGYamada/Qleisli/issues/414) are listed below.

```text
quantum entanglement resource internet errorcorrection
physics chemistry biology information mathematics
optimization simulation cryptography learning computation
algorithm complexity measurement thermodynamics topology
geometry communication network sensing metrology
control optics photonics material gravity
```

### Closed design records

The release-stage [#108](https://github.com/MGYamada/Qleisli/issues/108)
records the [visual identity](#ecosystem-and-release-evidence) work.
The other six closed issues keep their historical titles and carry no stage.
[#42](https://github.com/MGYamada/Qleisli/issues/42) records the punctuation decision tracked under [#730](https://github.com/MGYamada/Qleisli/issues/730).
[#49](https://github.com/MGYamada/Qleisli/issues/49) gave way to [#61](https://github.com/MGYamada/Qleisli/issues/61) while QLT and QDB continued under [#50](https://github.com/MGYamada/Qleisli/issues/50) and [#51](https://github.com/MGYamada/Qleisli/issues/51).
[#744](https://github.com/MGYamada/Qleisli/issues/744) and [#838](https://github.com/MGYamada/Qleisli/issues/838)
superseded the trait-style `impl` designs for registration
([#62](https://github.com/MGYamada/Qleisli/issues/62)), lookup
([#98](https://github.com/MGYamada/Qleisli/issues/98)) and locality
([#495](https://github.com/MGYamada/Qleisli/issues/495)).
[#403](https://github.com/MGYamada/Qleisli/issues/403)'s declarative
macro experiment was withdrawn in favor of ordinary checked generation.
