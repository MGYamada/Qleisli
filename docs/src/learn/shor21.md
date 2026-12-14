# Factoring 21 with Shor's algorithm

When we [factored 15](shor.md), we checked the period and calculated
two greatest common divisors by hand. Can we get Qleisli to do those
steps too? We'll follow a single measurement through three programs,
then change the measurement to see when to try again.

Use the [working copy of the examples](shor.md#get-a-working-copy-of-the-examples)
from the previous lesson. If you're returning to the project, start here.

```sh
cd "$HOME/qleisli-lessons/shor-lab"
```

We'll multiply by 8 modulo 21. The three projects below each fit within
the source expansion limit. You'll copy ordinary bits between them.

| Project | Input | Output to keep |
| --- | --- | --- |
| `phase` | A work register starting at 1 | Two measured bits |
| `period` | Those two bits | A validity bit and a five-bit number |
| `factors` | The validity bit and the number | A success bit and two factors |

## 1. Get a reading

Compute the first two remainders. One multiplication gives 8. The
next gives 64, which is 1 modulo 21. Predict the period.

Open `shor21/phase/permutation.qli` and start at `phase_word21` near
the end. `mul8` multiplies labels below 21 by 8 modulo 21 and leaves
21 through 31 fixed. Since 8² gives 1 modulo 21, the second controlled
power would do nothing. The second control only needs its H gate.

```sh
qleisli check shor21/phase
qleisli run shor21/phase
qleisli sample shor21/phase --shots=16 --seed=21
```

`run` gives `00` and `01` with probability ½ each. `sample` draws
16 readings. Their counts need not be equal. Work through `01` first,
then we'll try `00`.

Why only those two readings? After zero or two multiplications the
work label is 1. After one or three it is 8. Within each pair of
control labels, the labels are two places apart. On the four-point
Fourier grid their contributions reinforce at 0 and 2 and cancel
at 1 and 3.

This also explains the `qft2` call in this project. The peaks are at
zero and half a turn. A half turn has the same effect in either
direction, so reversing the Fourier sign keeps these two peaks in
place. For a quarter turn, [the direction matters](qft.md#read-the-pattern-back).

## 2. Check the period candidate

The pair `01` means `(0, 1)`. Its value is 0 × 1 + 1 × 2 = 2.
Divide by the four possible labels to get 2/4 = 1/2. Which denominator
should the next program test?

Open `shor21/period/main.qli`. In the last expression of `main`,
make sure the argument of `validate[8, 21]` is `(0, 1)`. The supplied
file already uses that reading.

```sh
qleisli check shor21/period
qleisli run shor21/period
```

Read `010100010` in three groups, starting from the left.

| Bits | Meaning | Value |
| --- | --- | --- |
| `010` | Candidate denominator | 2 |
| `1` | The check succeeded | Yes |
| `00010` | 8 raised to half the candidate, modulo 21 | 8 |

Find the three calls inside `validate`. `decode_le_bits` computes the
integer we just read. `continued_fraction_candidates` finds simple
fractions that approximate the reading. Here 1/2 already fits exactly.
`pow_mod` tests the candidate by modular exponentiation. The test
passes because 8² leaves remainder 1. The halfway value is 8¹ = 8.

## 3. Recover the factors

Open `shor21/factors/main.qli`. Pass on just the last two groups.
The first binding in `main` should read as follows.

```qli
    let (valid, root) = (1, (0, 0, 0, 1, 0));
```

Calculate the two GCDs before you run the program. The neighbours of
8 are 7 and 9. Both have a common divisor with 21, but only one of
them divides 21 itself.

```sh
qleisli check shor21/factors
qleisli run shor21/factors
```

Split `11110011000` as `1 11100 11000`. The first 1 indicates success.
The next five bits give 1 + 2 + 4 = 7. The last five give 1 + 2 = 3.
Compare with gcd(7, 21) = 7 and gcd(9, 21) = 3. Multiply the answers
to check that you have split 21.

## 4. Try the other reading

In `shor21/period/main.qli` change only `(0, 1)` in the last call to
`(0, 0)`. Which bit in the result decides whether to continue?

```sh
qleisli check shor21/period
qleisli run shor21/period
```

The first three bits are `000` and the validity bit is 0. Stop here
and take another reading. Trying the factor step with the previous
run's value of 8 would mix two different trials.

There is a second way to fail. As a **manual test input** only, try
`(1, 0)` in the period project. The phase circuit above never produces
it. The candidate 4 passes the power test, but its halfway value
is 8² modulo 21, or 1. The two GCDs are 21 and 1. Neither splits 21.
This is why the factors project checks for proper divisors too.
Restore `(0, 1)` in the period project when you finish.

## Connect the exercise to the general algorithm

The circuits for 15 and 21 both used a period that divides four. What happens
when it doesn't? Keep 21 but change the base to 2 **on paper**.
Successive remainders are 1, 2, 4, 8, 16, 11, 1. The order is six.

In [Mathpedia's example](https://math.jp/glossaries/vjKm1cbhjie1hz8OwN32)
the counting register has 512 possible labels.
The first nonzero peak is near 512/6, between 85 and 86. A reading of
85 gives 85/512. Reducing it does not give a useful denominator.
A continued fraction instead gives a sequence of approximations.
Here 512 = 6 × 85 + 2, so the first nonzero approximation is 1/6.
Test 6 before using it. The halfway value 2³ is 8, which gives us
the same GCDs as before.

For a general odd composite N, first take the GCD of your chosen
base and N. If they share a proper divisor, you have already found
a factor. Otherwise, use controlled powers of modular multiplication
and the [inverse QFT](qft.md#read-the-pattern-back). The usual
precision choice gives the counting register at least N² labels.
Check each candidate, use an even period and try both neighbours
of the halfway value. An inconclusive reading can call for another
trial. An odd order or a trivial split can call for a different base.

A complete factoring procedure also handles even numbers, primes and
perfect powers classically, and repeats on composite factors.

Why did the reading land near 85 instead of giving us 1/6 exactly?
Try a [smaller phase experiment](precision.md) where you can see
every possible reading.
