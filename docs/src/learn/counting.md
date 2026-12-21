# Quantum counting

How many of the four pairs open the lock? In [Grover search](search.md)
we measured a candidate. In **quantum counting** we measure the phase
of a Grover step and use it to estimate how many candidates are marked.
We will try a lock with two answers, then keep just one of them.

## Count the answers by hand

From `$HOME/qleisli-lessons`, copy the [Grover step](amplification.md#start-with-zero-steps).
Keep the original project for comparison.

```sh
mkdir -p count-lab
cp amplify-lab/Qlirgo.toml amplify-lab/grover.qli count-lab/
```

In `count-lab/grover.qli` change the body of `marked` from `a and b`
to `not a`. Work out the answers before building the phase circuit.

| Pair | `not a` |
| --- | --- |
| `00` | 1 |
| `01` | 1 |
| `10` | 0 |
| `11` | 0 |

There are two answers. With a uniform start the chance of a match
is 2/4. We will use that fact to check the circuit.

## Read a probability from a turn

Picture the [arrow from the last lesson](amplification.md#see-a-step-as-a-rotation).
Half the probability is in each group. The two components have
equal length, so the arrow starts at 45°. One Grover step rotates
it by twice that angle, or 90°. How much of a full turn is that?

A quarter turn. There are two ways a rotation shows up in phase
estimation. The starting arrow combines two eigenstates of the step.
One gains a phase of +1/4 of a turn and the other gains −1/4.
Going back 1/4 lands at the same mark as going forward 3/4.
Either reading gives the same height when we halve the angle.

![Halving a quarter turn gives 45 degrees. Halving three quarters of a turn gives 135 degrees. The two arrows reach the same height.](diagrams/counting-height.svg)

| Turns | Angle | Half | \\(\text{Height}^2\\) |
| --- | --- | --- | --- |
| 1/4 | 90° | 45° | 1/2 |
| 3/4 | 270° | 135° | 1/2 |

Let \\(y\\) be the integer on the controls and \\(M\\) the number of
marks on the dial. The phase reading \\(\phi=y/M\\) is a fraction of a
turn. The height of a unit arrow is the **sine** of its angle. Halve
the angle of the turn, then square the height.

\\[
  \begin{aligned}
    \hat p &= \sin^2(\pi\phi),\\
    \hat K &= 4\hat p.
  \end{aligned}
\\]

The hats mark estimates. The first line estimates the probability
of a match. The second estimates the number of answers because all
four pairs start equally likely. If your calculator uses degrees,
enter \\(180^\circ\phi\\) in place of \\(\pi\phi\\).

## Measure the controls

Save this as `count-lab/main.qli`. The target of
[phase estimation](qpe.md#make-a-quarter-turn-visible-on-two-controls)
is a pair this time. We prepare it once and control only `step`
and its powers.

```qli
use grover::step;
use std::transform::hadamard2;
use std::transform::qft2;

observe fn main() -> (Bit, Bit) {
    let work = hadamard2(join(init0(), init0()));
    let (a, work) = controlled(step)(h(init0()), work);
    let (b, work) = controlled(power(step, 2))(h(init0()), work);
    discard(work);
    let (a, b) = split(adjoint(qft2)(join(a, b)));
    (measure_z(a), measure_z(b))
}
```

We give up the pair with `discard(work)` after its last use.
The inverse QFT acts on the two controls. Predict their printed
digits for 1/4 and 3/4, with the weight-1 bit first.

```sh
qleisli check count-lab
qleisli run count-lab
```

The checker accepts the project. The simulator prints

```text
10: 5.000000000000e-1
11: 5.000000000000e-1
```

Neither line is a pair that opens the lock! The controls `10` give
\\(y=1\\) and `11` gives \\(y=3\\). Both readings give the same answer.

\\[
  \begin{aligned}
    \hat p &= \sin^2(\pi/4)=\sin^2(3\pi/4)=\tfrac12,\\
    \hat K &= 4\times\tfrac12=2.
  \end{aligned}
\\]

<details>
<summary>Why does a single step give two possible phases?</summary>

For this lock a step rotates the arrow through \\(90^\circ\\).
Call the step \\(G\\). It sends the horizontal and vertical components
\\((u,v)\\) to \\((-v,u)\\). Try this with the imaginary unit
\\(i\\), where \\(i^2=-1\\). We can omit a common scale factor.

\\[
  \begin{aligned}
    G(1,-i) &= (i,1) = i(1,-i),\\
    G(1,i) &= (-i,1) = -i(1,i).
  \end{aligned}
\\]

The factor \\(i\\) gives a quarter turn. The factor \\(-i\\) gives a
negative quarter turn.

Each output is its input times one factor. These are the two
[eigenstates](qpe.md#make-a-quarter-turn-visible-on-two-controls)
that the meter can distinguish. The starting arrow has equal weight
in the two directions, so the readings have equal probabilities.

</details>

## Keep just one answer

In `grover.qli` change only `not a` to `not a and b`. Which pair
survives? How far does one step turn the arrow?

Only `01` survives. As in the last lesson, one marked pair means
a 60° rotation. The two phases are 1/6 and 5/6. Check and run
`count-lab` again. Read the output in order of \\(y\\).

| Bits | \\(\phi\\) | Chance of this line | \\(\hat K\\) |
| --- | --- | --- | --- |
| `00` | 0 | 18.75% | 0 |
| `10` | 1/4 | 37.50% | 2 |
| `01` | 2/4 | 6.25% | 4 |
| `11` | 3/4 | 37.50% | 2 |

For example, `10` occurs in 37.50% of trials. Once you see that line,
use its position on the dial to estimate the chance of a match.

\\[
  \begin{aligned}
    P(\text{reading }10) &= 0.375,\\
    \hat p &= \sin^2(\pi/4)=0.5,\\
    \hat K &= 4\times0.5=2.
  \end{aligned}
\\]

The first number tells you how often you see this line. The second
is the estimate you infer from it.

Look for 1 in the last column. With four marks, no single reading
can give that count by this recipe. Taking more shots leaves the
last column unchanged.

## Double the number of marks

Keep `01` as the only answer. Add the control for the fourth
power and switch to the three-qubit inverse QFT, just as in
[the precision experiment](precision.md#take-more-shots-then-add-a-control).
Replace `count-lab/main.qli` with this version.

```qli
use grover::step;
use std::transform::hadamard2;
use std::transform::qft3;

observe fn main() -> ((Bit, Bit), Bit) {
    let work = hadamard2(join(init0(), init0()));
    let (a, work) = controlled(step)(h(init0()), work);
    let (b, work) = controlled(power(step, 2))(h(init0()), work);
    let (c, work) = controlled(power(step, 4))(h(init0()), work);
    discard(work);
    let (ab, c) = split(adjoint(qft3)(join(join(a, b), c)));
    let (a, b) = split(ab);
    ((measure_z(a), measure_z(b)), measure_z(c))
}
```

Which eighths are closest to 1/6 and 5/6? Predict their bit strings.

```sh
qleisli check count-lab
qleisli run count-lab
```

The two largest lines are `100` and `111`. Try the first one by hand.

| Step | Result |
| --- | --- |
| Read `100` with weights 1, 2 and 4 | \\(y=1\\) |
| Divide by eight | \\(\phi=1/8\\) |
| Find the height squared | \\(\sin^2(22.5^\circ)\approx 0.1464\\) |
| Multiply by four | About 0.586 |
| Round to the nearest integer | 1 |

For `111`, the angle after halving is 157.5°. It gives the same
height. Both readings lead to the right count after rounding.
The probability estimate of 14.64% is quite far from the true
1/4, even though the rounded count is right.

## Check another reading

Try `010`. Work out the count before reading the last column.
The table groups readings that give the same estimate.

| Bits | Chance per line | \\(\hat K\\) before rounding |
| --- | --- | --- |
| `000` | 4.69% | 0 |
| `100`, `111` | 35.32% | 0.586 |
| `010`, `011` | 9.38% | 2 |
| `110`, `101` | 2.18% | 3.414 |
| `001` | 1.56% | 4 |

The middle bit of `010` gives \\(y=2\\). A quarter turn gives a count
of 2, so this trial misses. Only `100` and `111` round to 1.
Add their probabilities before rounding the display values.
Together they account for about 70.65% of trials.

We used a uniform start to convert a probability into a count.
What if all we want is the probability itself?
In [amplitude estimation](amplitude-estimation.md) we will stop
one step earlier and revisit a single qubit.
