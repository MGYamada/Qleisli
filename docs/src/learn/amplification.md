# Amplitude amplification

In [Searching four inputs](search.md), one Grover step found `11`
with certainty. What happens if we take a second step?
**Amplitude amplification** uses two reflections to move amplitude
toward a chosen group of outcomes. We will see how a step can
also take us past the best place to stop.

## Start with zero steps

From `$HOME/qleisli-lessons`, make a project. We will use `11` as
the answer even if you changed the combination in the earlier lesson.

```sh
mkdir -p amplify-lab
cp bit-lab/Qlirgo.toml amplify-lab/
```

Save `amplify-lab/grover.qli`. The first two functions
[mark the answer](search.md#mark-one-candidate). The last function
names one round of the search.

```qli
use std::gate::z;
use std::reflection::reflect_uniform2;

classical fn marked((a, b): (Bit, Bit)) -> Bit { a and b }

pub unitary fn mark(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> {
    with_computed(q, marked) { |flag| z(flag) }
}

pub unitary fn step(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> {
    reflect_uniform2(mark(q))
}
```

Save `amplify-lab/main.qli`. What chance does `11` have before we use
either function?

```qli
use grover::mark;
use grover::step;
use std::measurement::measure_z2;
use std::transform::hadamard2;

observe fn main() -> (Bit, Bit) {
    let prepared = hadamard2(join(init0(), init0()));
    measure_z2(prepared)
}
```

```sh
qleisli check amplify-lab
qleisli run amplify-lab
```

The checker accepts the project. Each pair has probability 1/4.
Replace `measure_z2(prepared)` with `measure_z2(mark(prepared))`.
Predict the line for `11` and run both commands again. It has
probability \\(1/4\\) again. Its amplitude changed from \\(+1/2\\) to
\\(-1/2\\).

## Take one step

Change the last line of the body to `measure_z2(step(prepared))`.
Read `step` from the inside out. First `mark` changes a sign.
Then `reflect_uniform2` reflects the four amplitudes about their
[mean](search.md#turn-the-sign-into-a-measurable-difference).
Which three lines should disappear?

Check and run. You get `11` with probability 1. Its amplitude is +1
and the other three amplitudes are zero.

Notice where we put `init0()` and `measure_z2`. Only `main` prepares
and measures. The `unitary` function `step` takes a pair and returns
a pair, so we can feed its result directly into another step.

## Take a second step

Replace the final expression with `measure_z2(step(step(prepared)))`.
Before running, mark `11` again on paper. Read the amplitudes in the
order `00`, `01`, `10`, `11`. Marking takes the last amplitude from
\\(+1\\) to \\(-1\\), so the mean changes sign too.

\\[
  \mu=\frac{0+0+0-1}{4}=-\frac14.
\\]

Apply the [same reflection](search.md#turn-the-sign-into-a-measurable-difference)
as before, \\(a\mapsto 2\mu-a\\). Use the negative mean this time.

\\[
  \begin{aligned}
    \text{Marked} &\quad -\tfrac12-(-1)=+\tfrac12,\\
    \text{Unmarked} &\quad -\tfrac12-0=-\tfrac12.
  \end{aligned}
\\]

Square each result. Should the distribution match the one at
the start or the one after a single step?

```sh
qleisli check amplify-lab
qleisli run amplify-lab
```

All four pairs have probability 1/4, just as they did at the start.
The three unmarked amplitudes have the opposite sign from their
starting values. Equal probabilities can hide that difference.

Try the same two steps with `measure_z2(power(step, 2)(prepared))`.
Check and run to compare the distributions. Keep `grover.qli` for
the next lesson.

## See a step as a rotation

The three unmarked amplitudes always agree in this example. We can
draw one horizontal component for the uniform combination of the
three unmarked pairs, and one vertical component for `11`.
The squared length of each component gives the probability of its
whole group. The arrow has length 1.

![After zero, one and two steps the arrow points at 30, 90 and 150 degrees. Its height goes from one half to one and back to one half.](diagrams/grover-steps.svg)

At the start the height is 1/2, which puts the arrow 30° above
the horizontal. Marking flips it down from 30° to −30°. The second
reflection uses the **starting direction** at 30° as its mirror.
The arrow was 60° below the mirror, so it ends 60° above it, at 90°.

Try this again from 90°. Marking sends the arrow to −90°.
Reflecting across the same 30° line sends it to 150°. We passed
the vertical and the height fell to 1/2. That explains why the
second step brought the success probability back to 1/4.

Each pair of reflections turns the arrow by twice the starting
angle. Here that is \\(60^\circ\\), or **1/6 of a turn**. Write
\\(r\\) for the number of steps. Read the height from the diagram
as the sine of the angle, then square it to predict success.

\\[
  P_r(11)=\sin^2(30^\circ + r\cdot60^\circ).
\\]

Try \\(r=0,1,2\\). The three probabilities are \\(1/4,1,1/4\\).
If the starting angle tells us how many pairs are marked, can we
learn it by measuring the turn? Try [quantum counting](counting.md).
