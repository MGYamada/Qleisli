# When the phase falls between two values

In [factoring 21](shor21.md#connect-the-exercise-to-the-general-algorithm),
a phase of 1/6 of a turn gave a peak near 85/512. Why did the circuit
give us a nearby fraction? We can see the effect with just two controls.
We will keep the target in one eigenstate so we know it has only one phase.

## Read four marks on a dial

Start with the quarter turn from [phase estimation](qpe.md#decode-the-phase).
From `$HOME/qleisli-lessons`, make a separate project. You can start here
even if you skipped the eighth-turn exercise.

```sh
cd "$HOME/qleisli-lessons"
mkdir -p precision-lab
cp bit-lab/Qlirgo.toml precision-lab/
```

Put the gate in `precision-lab/evolution.qli` so we can change it
without editing the controls.

```qli
use std::gate::s;

pub unitary fn evolve(q: Q<Bit>) -> Q<Bit> {
    s(q)
}
```

Save this as `precision-lab/main.qli`.

```qli
use evolution::evolve;
use std::transform::qft2;

observe fn main() -> ((Bit, Bit), Bit) {
    let target = x(init0());
    let (a, target) = controlled(evolve)(h(init0()), target);
    let (b, target) = controlled(power(evolve, 2))(h(init0()), target);
    let (a, b) = split(adjoint(qft2)(join(a, b)));
    ((measure_z(a), measure_z(b)), measure_z(target))
}
```

The first two digits give a number \\(y = a + 2b\\). The last digit
measures the target. Which two digits should encode a quarter turn?

```sh
qleisli check precision-lab
qleisli run precision-lab
```

The checker accepts the project. Read `101` as `10` followed by `1`.
The controls give \\(y=1\\) on a dial with four marks. That is
\\(1/4\\) of a turn. The target stayed at 1.

## Put the phase halfway between marks

In `evolution.qli` replace `use std::gate::s;` with `use std::gate::t;`
and `s(q)` with `t(q)`. T makes an eighth turn on 1. Which two marks
are closest to 1/8?

Check and run again. Group the lines by the value of \\(y\\).
The table rounds the probabilities.

| Output | \\(y\\) | Turns | Probability |
| --- | --- | --- | --- |
| `001` | 0 | 0 | 42.68% |
| `101` | 1 | 1/4 | 42.68% |
| `011` | 2 | 1/2 | 7.32% |
| `111` | 3 | 3/4 | 7.32% |

The inverse QFT compares the pattern of phases on the controls
with four [Fourier patterns](qft.md#give-four-outputs-different-phases).
A perfect match adds up in one output and cancels in the others.
Here there is no perfect match. The nearest two patterns tie, and
even the other two have some overlap. All four lines end in `1`.

## Take more shots, then add a control

Try eight shots. Can any shot give you 1/8 on this dial?

```sh
qleisli sample precision-lab --shots=8 --seed=0
```

Try `--shots=32`. More shots help you estimate how often each line
occurs. Each shot has the same four marks to choose from. An eighth
turn sits exactly halfway between the first two.

\\[
  \frac18-0 = \frac14-\frac18 = \frac18.
\\]

The spacing depends on the number of controls. With \\(m\\) controls
the dial has \\(2^m\\) marks, spaced \\(1/2^m\\) of a turn apart.

Keep T. To add the mark at 1/8 we need eight marks, so add a third
control with weight 4. Save this file as `precision-lab/meter.qli`.

```qli
use evolution::evolve;
use std::transform::qft3;

pub observe fn phase3(q: Q<Bit>) -> (((Bit, Bit), Bit), Q<Bit>) {
    let (a, q) = controlled(evolve)(h(init0()), q);
    let (b, q) = controlled(power(evolve, 2))(h(init0()), q);
    let (c, q) = controlled(power(evolve, 4))(h(init0()), q);
    let (ab, c) = split(adjoint(qft3)(join(join(a, b), c)));
    let (a, b) = split(ab);
    (((measure_z(a), measure_z(b)), measure_z(c)), q)
}
```

Follow the added control `c`. It selects four applications of `evolve`.
The inverse QFT takes `((a, b), c)`, so we join twice and split twice.
The function measures the three controls and returns the target owner
to the caller. We will reuse that choice in [amplitude estimation](amplitude-estimation.md).

Replace `precision-lab/main.qli` with the following. Predict the first
three digits using \\(y = a + 2b + 4c\\).

```qli
use meter::phase3;

observe fn main() -> (((Bit, Bit), Bit), Bit) {
    let (reading, target) = phase3(x(init0()));
    (reading, measure_z(target))
}
```

```sh
qleisli check precision-lab
qleisli run precision-lab
```

You get `1001` with probability 1. The reading `100` gives 1/8 and
the last `1` is the target. Compare the first half of each dial.
The orange dots sit at the same angle.

![An eighth turn falls between 0 and 1/4 with two controls. With three controls it lands on the first mark after zero.](diagrams/phase-marks.svg)

On paper, add one more control. Which of
the sixteen marks would represent the same turn? It is 2/16.
Keep `meter.qli` for later.

## Go back to 85

For the last example in the Shor lesson, work on paper. A sixth of
512 is 85 and a third. A reading of 85 lands just below 1/6. How many
more controls would make the dial land exactly on 1/6?

Each added control doubles the number of marks. A power of two can
never contain the factor 3 in the denominator 6. We can get closer
without ever landing on that fraction.

This is why the [continued fraction step](shor21.md#connect-the-exercise-to-the-general-algorithm)
gives us a candidate to test. For 85/512, the division
512 = 6 × 85 + 2 suggests 1/6. Check the candidate period 6 by
computing 2⁶ = 64, which leaves remainder 1 modulo 21.

We will meet 1/6 again in a surprising place. Start with
[the four candidates from Grover search](amplification.md).
