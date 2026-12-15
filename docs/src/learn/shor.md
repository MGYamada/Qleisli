# Factoring 15 with Shor's algorithm

<a id="shors-algorithm-in-qleisli"></a>

How can a measurement help us find a divisor? We'll split 15 by hand,
then see how a quantum circuit gives us the information we used.
By the end you'll be able to tell which readings lead to 3 and 5
and which ones call for another try.

Keep the [two-control phase experiment](qpe.md#decode-the-phase) handy.
For the derivation and the probability of success, see Mathpedia's
[Shorのアルゴリズム (Shor's algorithm)](https://math.jp/glossaries/vjKm1cbhjie1hz8OwN32).

## Control a work qubit

Start with a switch you can test. The work qubit starts at 0. If the
control is 1, what should happen to the work qubit?

```sh
cd "$HOME/qleisli-lessons"
mkdir -p controlled-x
cp bit-lab/Qlirgo.toml controlled-x/
```

Save this in `controlled-x/main.qli`.

```qli
observe fn main() -> (Bit, Bit) {
    let control = x(init0());
    let work = init0();
    let (control, work) = controlled(x)(control, work);
    (measure_z(control), measure_z(work))
}
```

```sh
qleisli check controlled-x
qleisli run controlled-x
```

The answer is `11`. Change the first line inside `main` to
`let control = init0();`. Check and run again. You get `00`.
`controlled(x)` does the same job as the CNOT from the Bell circuit.

We'll give the control a larger job. The work register will hold a
number. The operation will multiply that number by 2 and keep the
remainder after division by 15.

## Find the order of 2 modulo 15

Start with 1. Double it, divide by 15 and keep the remainder. Repeat
until you return to 1. Try filling in the last two entries.

| Number of doublings | Power of 2 | Remainder modulo 15 |
| --- | --- | --- |
| 0 | 1 | 1 |
| 1 | 2 | 2 |
| 2 | 4 | 4 |
| 3 | 8 | 8 |
| 4 | 16 | 1 |

All later values repeat. The smallest positive exponent that brings
us back to 1 is the **order** of 2 modulo 15. Here the order, or
period, is `r = 4`.

## Why go halfway around the cycle?

The number halfway around is `x = 2² = 4`. Its square leaves remainder
1, so 15 divides `x² − 1`. Factor that expression into `(x − 1)(x + 1)`.
A factor of 15 can be hiding in either neighbour of 4.

The **greatest common divisor** (GCD) of two numbers is the largest
positive integer that divides both. Try both neighbours.

| Neighbour | Common divisor with 15 |
| --- | --- |
| 4 − 1 = 3 | gcd(3, 15) = 3 |
| 4 + 1 = 5 | gcd(5, 15) = 5 |

The product is 15. This is the classical part of Shor's algorithm.
The quantum part helps us find the period that gave us 4.

## Get a working copy of the examples

Use the Qleisli source that matches your tools. If you installed just
the tools, open the [repository](https://github.com/MGYamada/Qleisli).
Use the version selector to match your release. Choose **Code**, then
**Download ZIP**, and extract the archive.

Run these commands **from the repository root**, the directory that
contains `examples`. We'll make edits in the practice copy.

```sh
mkdir -p "$HOME/qleisli-lessons/shor-lab"
cp -R examples/shor15_lesson examples/shor21 "$HOME/qleisli-lessons/shor-lab/"
cd "$HOME/qleisli-lessons/shor-lab"
```

All commands below start in `$HOME/qleisli-lessons/shor-lab`. You
should have these four project directories, each with its own
`Qlirgo.toml` and `main.qli`.

```text
shor15_lesson/
shor21/phase/
shor21/period/
shor21/factors/
```

## Follow the moving bit

Open [`shor15_lesson/main.qli`](https://github.com/MGYamada/Qleisli/blob/main/examples/shor15_lesson/main.qli).
Start at the four `put_bit` calls in `main`. Only axis 0 starts at 1.
In order of increasing weight the register reads `1000`.
The other three axes have weights 2, 4 and 8.

Find `multiply_by_two`. Its three calls to `transpose_axes` exchange
positions 2 and 3, then 1 and 2, then 0 and 1. Follow the single 1
through a complete call, then start again.

| Input, low axis first | Output | Arithmetic |
| --- | --- | --- |
| `1000` | `0100` | 1 doubles to 2 |
| `0100` | `0010` | 2 doubles to 4 |
| `0010` | `0001` | 4 doubles to 8 |
| `0001` | `1000` | 16 leaves remainder 1 |

This works for every label below 15. Each bit moves up one weight,
and the bit of weight 8 wraps to weight 1 because 16 and 1 have
the same remainder. The unused label 15 has four ones and stays
fixed. We can undo the rotation, so it gives a reversible operation.

## Measure a doubling on its own

Can you see that cycle in the simulator? Make a separate copy so
you can measure the work register without disturbing the Shor circuit.

```sh
mkdir -p rotation-lab
cp shor15_lesson/Qlirgo.toml shor15_lesson/main.qli rotation-lab/
```

In `rotation-lab/main.qli`, keep everything above `observe fn main`.
Replace that function, including its signature, with the following.
The four insertions and removals work just like the ones in
[the register lesson](registers.md#give-the-qubits-positions).

```qli
observe fn main() -> ((Bit, Bit), (Bit, Bit)) {
    let work = put_bit[1, 0](x(init0()), empty());
    let work = put_bit[2, 1](init0(), work);
    let work = put_bit[3, 2](init0(), work);
    let work = put_bit[4, 3](init0(), work);
    let work = multiply_by_two(work);
    let (a, work) = take_bit[4, 0](work);
    let (b, work) = take_bit[3, 0](work);
    let (c, work) = take_bit[2, 0](work);
    let (d, rest) = take_bit[1, 0](work);
    std::structure::consume_empty(rest);
    ((measure_z(a), measure_z(b)), (measure_z(c), measure_z(d)))
}
```

Predict the position of the 1. Check and run after each edit.

```sh
qleisli check rotation-lab
qleisli run rotation-lab
```

1. With one doubling, expect `0100`, the number 2.
2. Change `multiply_by_two(work)` inside `main` to
   `power(multiply_by_two, 2)(work)`. Two doublings give `0010`, or 4.
3. Change the exponent in `power` to 4. Four doublings return `1000`,
   our starting value. That's the period we found by hand.

Each run starts from 1. The exponent counts applications of the
operation. The next experiment lets the controls choose that count
in superposition.

## Find the phase estimation circuit

Return to the unedited `shor15_lesson/main.qli`. Compare the middle
of `main` with the
[quarter-turn experiment](qpe.md#make-a-quarter-turn-visible-on-two-controls).
Call one application of `multiply_by_two` U.

| Part of QPE | In the experiment | In the 15 circuit |
| --- | --- | --- |
| Work input | One qubit set to 1 | Four qubits representing 1 |
| First control | S | U, one doubling |
| Second control | S² | `power(multiply_by_two, 2)`, two doublings |
| Readout | [Inverse QFT on two controls](qft.md#read-the-pattern-back) | The same `adjoint(qft2)` |

One important detail changed. S leaves the target 1 in place up to a
phase. U sends 1 to 2. The four possible control values are attached
to four **different** work labels, 1, 2, 4 and 8. The work register
and controls are entangled.

`discard(work)` gives up the work register. It does not select one
of the four labels for us. For the controls alone, each of the four
basis labels has weight 1/4 and there is no interference between
different work labels. Each such input to the inverse QFT spreads
evenly across its four outputs. So all four readings are equally likely.

Why do these readings say anything about a period? Four applications
of U bring the work state back. A phase step that returns to its
starting point after four steps can be 0, 1/4, 2/4 or 3/4 of a turn.
The starting state combines all four possibilities. A single run of
phase estimation can give any of them.

## Read two bits in an eight-bit word

This is a **compiled** example of Shor's algorithm. It uses the known
period of four to shrink the circuit to two active controls. Finding
an unknown period in general needs more work. See Smolin, Smith and
Vargo, [Oversimplifying quantum factoring](https://doi.org/10.1038/nature12290).

Why eight bits? A common choice for a number N is to use at least
N² possible labels. For 15 we need at least 225, and eight bits
give us 256. In an eight-control version the higher powers would start at U⁴.
They act as the identity on this cycle. The exact fractions above
fit on the four-point grid. On a grid of 256 points the same
fractions occur at multiples of 64.

Find `output_word`. It keeps the two measured bits and prepends six
zeros. Since the lowest weight prints first, the measured bits have
weights 64 and 128. Those six zeros come from ordinary code. Only two
qubits are measured.

Predict the four printed words, then check the project and run it.

```sh
qleisli check shor15_lesson
qleisli run shor15_lesson
```

Match each line with a row by its printed word. Each has probability 1/4.

| Measured pair | Printed word | Integer y | Fraction y/256 |
| --- | --- | --- | --- |
| `00` | `00000000` | 0 | 0 |
| `10` | `00000010` | 64 | 1/4 |
| `01` | `00000001` | 128 | 1/2 |
| `11` | `00000011` | 192 | 3/4 |

For an independent calculation, compare the
[Julia example](https://github.com/MGYamada/Qleisli/blob/main/julia/examples/shor15.jl).

## Test a denominator before using it

Take `00000010`. Reducing 64/256 gives 1/4. The denominator suggests
4. Check it by hand. The remainder of 2⁴ on division by 15 is 1.
We can use the halfway value 2² and recover 3 and 5.

Try `00000001` instead. Its fraction reduces to 1/2. Does 2 work?
The remainder of 2² is 4, so this candidate fails. The fraction lost
a factor of two when we reduced it. In this exercise, take another
reading. You can also explain why 3/4 works and why 0 gives no useful
information.

## Optional exercise: rebuild the two-control readout

Work on a copy of `shor15_lesson`. Keep `multiply_by_two` and the
four lines that prepare the work register. Use your QPE program to
build the two controlled calls and the inverse QFT. Give up the work
register and return just the two measurements as `(Bit, Bit)`.

Predict the four probabilities. Compare your result with the
**measured pair** column of [the eight-bit table](#read-two-bits-in-an-eight-bit-word).
Which two readings give a denominator of four? To check your wiring,
compare with [the original source](https://github.com/MGYamada/Qleisli/blob/main/examples/shor15_lesson/main.qli).

<a id="split-21-using-a-measured-word"></a>
<a id="connect-the-exercise-to-the-general-algorithm"></a>

## From one circuit to three programs

You checked a candidate period and found the factors by hand. Next,
[use Qleisli to factor 21](shor21.md). You'll pass the measured bits
to a program that checks the period, then use its output to find the
factors. We'll also see [how to handle a peak between two labels](shor21.md#connect-the-exercise-to-the-general-algorithm).
