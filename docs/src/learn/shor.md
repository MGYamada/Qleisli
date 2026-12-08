# Shor's algorithm in Qleisli

Build a controlled operation, measure an order-finding register, and use the
result to split a small composite number. The examples use the owners and
measurement results from [Measuring your first qubit](first-qubit.md) and
[Building a Bell pair](bell-pair.md). The mathematical reference is
Mathpedia's [Shorのアルゴリズム (Shor's algorithm)](https://math.jp/glossaries/vjKm1cbhjie1hz8OwN32).
It derives the circuit, explains the continued-fraction step and analyzes the
probability of success.

## Control a work qubit

Create a `controlled-x` directory and give it this `Qlirgo.toml`.

```toml
schema-version = 2

[qrate]
edition = "2026"
```

Save this program as `controlled-x/main.qli`.

```qli
use std::gate::x;
use std::state::init0;

observe fn main() -> (Bit, Bit) {
    let control = x(init0());
    let work = init0();
    let (control, work) = controlled(x)(control, work);
    (measure_z(control), measure_z(work))
}
```

`controlled(x)` takes both owners and returns the updated pair. The two
bindings on the left take ownership of those results. The first measurement
returns the control bit. The other returns the work bit.

```sh
qleisli check controlled-x
qleisli run controlled-x
```

The run reports `11` with probability one. Change the control preparation to
`let control = init0();`, then check and run again. The result is `00`.

## Find the order of 2 modulo 15

Open the [Shor 15 project](https://github.com/MGYamada/Qleisli/tree/main/examples/shor15_lesson).
The work register has type `Q<Bits<4>>` and starts at basis label 1.
Its labels cycle through 1, 2, 4 and 8 under multiplication by 2 modulo 15.
The order is four. Rotating the four wires moves each input bit to the next
higher position and moves the highest bit to position zero. This implements
multiplication by 2 modulo 15 on labels below 15 and fixes the padding
label 15. The entire basis map is reversible.

One phase bit controls `multiply_by_two`. The other controls its square
through `power(multiply_by_two, 2)`. Each call returns the updated work owner.
After both calls, `discard(work)` explicitly gives up that register.

The example represents an eight-bit readout. On this prepared period-four
input, higher controlled powers act as identity. The inverse Fourier
transform puts weight only on multiples of 64. Apply `adjoint(qft2)` to the
two active phase bits and put their measurements at positions six and seven.
The six low output positions are zero. The shortcut uses the period-four
input and its supported output subspace.

```sh
qleisli check examples/shor15_lesson
qleisli run examples/shor15_lesson
```

Read the printed word from lowest to highest weight. The simulator reports
each of the four outcomes at about 0.25.

| Printed word | Integer y |
| --- | --- |
| `00000000` | 0 |
| `00000010` | 64 |
| `00000001` | 128 |
| `00000011` | 192 |

The source returns the measurements. For example, `64/256 = 1/4` supplies a
candidate denominator of four. Checking `2^4 mod 15 = 1` and taking `gcd(4−1,15)`
gives 3. The [independent Julia calculation](https://github.com/MGYamada/Qleisli/blob/main/julia/examples/shor15.jl)
computes the same distribution with exact coefficients.

## Split 21 using a measured word

Use `N = 21`, base `a = 8`, and two phase bits, so `Q = 4`. Open the three
checked projects in [the Shor 21 exercise](https://github.com/MGYamada/Qleisli/tree/main/examples/shor21).
Run the phase project first.

```sh
qleisli check examples/shor21/phase
qleisli run examples/shor21/phase
qleisli sample examples/shor21/phase --shots=16 --seed=21
```

The work register has five bits. The permutation takes `z < 21` to
`8z mod 21` and fixes labels 21 through 31. The second controlled power is
identity because `8² mod 21 = 1`. The source applies `qft2`, which has the
positive Fourier sign. The occupied output labels are 0 and 2. The
Fourier phase on each of those output labels is real, so the inverse
sign gives the same result on this period-two input.

`run` prints `00` and `01` at about 0.5 each. `sample` gives a finite set
of trials from that distribution. For the next step, use the displayed
tuple order. `01` means `(0, 1)` and therefore `y = 2`.

Put that pair in the last line of `examples/shor21/period/main.qli`.
The helper `decode_le_bits` records the order explicitly. The convergent
of `2/4` gives denominator 2. The program checks the even denominator with
`std::classical::pow_mod` and returns the residue of the half-power with a
validity Bit.

```sh
qleisli check examples/shor21/period
qleisli run examples/shor21/period
```

The default input prints `010100010`. Read it in three groups
`010 1 00010`. These are the candidate 2, its valid flag, and the
half-power `x = 8`. A zero word gives no usable candidate.

Put the flag and the five-bit half-power in
`examples/shor21/factors/main.qli`. The last project tries
`gcd(x−1,21)` and `gcd(x+1,21)`. For a square root of one modulo the odd
number 21, the prime-power factors split between these two GCDs.
The project accepts both proper divisors and returns the first divisor
and its cofactor.

```sh
qleisli check examples/shor21/factors
qleisli run examples/shor21/factors
```

The result `11110011000` reads as `1 11100 11000`, a success flag and
the factors 7 and 3. A candidate of four passes the modular period
check, but its half-power is one. The GCDs are 21 and 1, so the factor
project reports failure for that input. The checked programs stay in
three source projects so each stage fits the finite source expansion budget.

## Connect the exercise to the general algorithm

For a general integer, classical preprocessing can recognize primes,
split even inputs and reduce perfect powers. For an odd composite input
and a chosen base, a GCD with the input can already expose a factor.
Otherwise prepare the phase register, apply the controlled powers of
modular multiplication, apply the inverse Fourier transform, and measure.
Read the candidate from a convergent, check the modular power and try the
two GCDs. A trivial divisor or an inconclusive word calls for another
reading or a different base. For a full prime factorization, repeat on
each composite factor.

The general precision condition is `Q >= N²`. The smaller choice `Q = 4`
in the exercise works because the order is two and divides four.
Mathpedia's `N = 21, a = 2, Q = 512` example gives a mathematical comparison.
Its order is six. The peaks lie near multiples of `512/6` because six
does not divide 512.
