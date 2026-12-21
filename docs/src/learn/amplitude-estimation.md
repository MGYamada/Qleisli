# Quantum amplitude estimation

You can estimate the chance of measuring 1 even when the starting
state gives the two outcomes different weights. **Quantum amplitude
estimation** uses phase estimation to find the squared length of
the successful component. We will check the method against a familiar
probability, then try it before looking at the answer.

## Measure the preparation directly

From `$HOME/qleisli-lessons`, make a project for the two experiments.

```sh
mkdir -p estimate-lab
cp bit-lab/Qlirgo.toml estimate-lab/
```

Start `estimate-lab/evolution.qli` with the circuit from
[Making a phase visible](phase.md#choose-the-size-of-the-turn).
Call the preparation A. We will need its inverse, so `prepare`
takes a qubit and leaves initialization to the caller.

```qli
pub unitary fn prepare(q: Q<Bit>) -> Q<Bit> {
    h(phase[1, 3](h(q)))
}
```

Save this as `estimate-lab/main.qli`. We count a measurement of 1 as
success. Which line do you expect to have the smaller probability?

```qli
use evolution::prepare;

observe fn main() -> Bit {
    measure_z(prepare(init0()))
}
```

```sh
qleisli check estimate-lab
qleisli run estimate-lab
```

The checker accepts the project. The line for 1 has probability
about 0.1464. Check the value with the
[formula for a turn between Hadamards](phase.md#choose-the-size-of-the-turn).
The gate `phase[1, 3]` makes one eighth of a turn.

\\[
  \begin{aligned}
    P(1)&=\sin^2(\pi/8)\\
        &=\frac{2-\sqrt{2}}{4}\approx 0.1464.
  \end{aligned}
\\]

Write down **14.64%** for comparison. This run measured the target
immediately after preparation.

## Build a step around the preparation

The Grover step needs two reflections. For one qubit we can use
the same gate twice. Z changes the sign of 1 and leaves 0 alone.
It marks success. It can also reflect about 0. To reflect about
the prepared state, undo A, reflect about 0 and redo A.

Add `use std::gate::z;` at the top of `evolution.qli`.
Keep `prepare` and append this function below it.

```qli
pub unitary fn evolve(q: Q<Bit>) -> Q<Bit> {
    let q = z(q);
    let q = adjoint(prepare)(q);
    let q = z(q);
    prepare(q)
}
```

Read the four calls from top to bottom.

| Call | What it does |
| --- | --- |
| First `z` | Mark success |
| `adjoint(prepare)` | Take the prepared direction back to 0 |
| Second `z` | Reflect about 0 |
| `prepare` | Take 0 back to the prepared direction |

Write \\(A\\) for `prepare` and \\(\adj{A}\\) for `adjoint(prepare)`.
To match the calls in the table, read the product from right to left.

\\[
  G = \underbrace{A Z \adj{A}} _{\text{reflect about }A\ket{0}}
      \quad\underbrace{Z} _{\text{mark}}.
\\]

The rightmost \\(Z\\) is the first call. The three gates grouped on the
left play the role of `reflect_uniform2` in
[amplitude amplification](amplification.md#take-one-step).

Run the two commands again. Should the probability have changed?
It is 14.64% as before. We have defined the step, but `main` has
only called `prepare`.

## Read the phase of the step

Copy the [three-control meter](precision.md#take-more-shots-then-add-a-control).
It imports `evolve` from `evolution.qli`, where we just defined the step.

```sh
cp precision-lab/meter.qli estimate-lab/
```

Replace `estimate-lab/main.qli` with the following. The target
starts in the state prepared by A. The meter calls `evolve` for
the controlled step and its powers. We only need the three controls,
so give up the target when it comes back.

```qli
use evolution::prepare;
use meter::phase3;

observe fn main() -> ((Bit, Bit), Bit) {
    let target = prepare(init0());
    let (reading, target) = phase3(target);
    discard(target);
    reading
}
```

In [quantum counting](counting.md#double-the-number-of-marks), which
two readings gave us a probability estimate of 14.64%?

```sh
qleisli check estimate-lab
qleisli run estimate-lab
```

Look for `100` and `111`. Each has probability 1/2. You may also
see lines of order `1e-31` from floating-point roundoff. Their
theoretical probability is zero.

Divide the control reading \\(y\\) by eight to get the phase
\\(\phi\\). As in [quantum counting](counting.md#read-a-probability-from-a-turn),
halve the angle and square its sine to estimate the probability \\(\hat p\\).

| Bits | \\(y\\) | \\(\phi\\) | \\(\hat p\\) |
| --- | --- | --- | --- |
| `100` | 1 | 1/8 | \\(\sin^2(22.5^\circ)\\) |
| `111` | 7 | 7/8 | \\(\sin^2(157.5^\circ)\\) |

The two angles add to \\(180^\circ\\), so they have the same sine.
Either reading predicts the **14.64%** you measured directly.
Stop here because the quantity we want is a probability.

Why was 14.64% too low in the previous lesson? There we measured
phases of 1/6 and 5/6 on an eight-mark dial. Here the phases of G
are 1/8 and 7/8. Both land on marks. Only the decimal display
needs rounding.

## Change one rotation

In `estimate-lab/evolution.qli` change `phase[1, 3]` to `phase[3, 3]`.
This changes A everywhere it occurs, including inside the inverse.
Leave `main.qli` and `meter.qli` alone.

Do you expect the chance of 1 to rise or fall? Check and run the
project. Write down the two readings with probability close to 1/2.
Fill in one row for each before measuring directly. For bits `abc`,
compute \\(y=a+2b+4c\\), then \\(\phi=y/8\\). The angle to use for
the sine is \\(180^\circ\phi\\).

| Bits | \\(y\\) | \\(\phi\\) | Angle | \\(\hat p\\) |
| --- | --- | --- | --- | --- |
| … | … | … | … | … |
| … | … | … | … | … |

## Check your prediction

Return to the [first version of main.qli](#measure-the-preparation-directly).
Keep the changed rotation in `evolution.qli`. Prepare a fresh qubit
and measure it directly. Which line should agree with your estimate?

```sh
qleisli check estimate-lab
qleisli run estimate-lab
```

<details>
<summary>Compare your two calculations with the direct run</summary>

| Bits | \\(y\\) | \\(\phi\\) | Angle | \\(\hat p\\) |
| --- | --- | --- | --- | --- |
| `110` | 3 | 3/8 | 67.5° | ≈ 0.8536 |
| `101` | 5 | 5/8 | 112.5° | ≈ 0.8536 |

The weight-1 bit comes first, so `110` means 1 + 2, and `101`
means 1 + 4. Both estimates agree with the line for 1 in the
direct run, about **85.36%**. Compare the two experiments.

\\[
  \begin{aligned}
    P_{\text{meter}}(110)&=\tfrac12,\\
    P_{\text{target}}(1)&=\sin^2(3\pi/8)\\
      &=\frac{2+\sqrt{2}}{4}\approx 0.8536.
  \end{aligned}
\\]

The first probability describes how often the meter gives one
particular reading. The second describes a direct measurement of
the prepared qubit.

</details>

You used the same meter to read a gate in the precision lesson
and a pair of reflections here. Changing the operation it controls
changed what you could learn from the same three bits.

**Optional exercise.** Choose a different entry from the
[table of turns](phase.md#choose-the-size-of-the-turn).
Build both readouts yourself. Predict the phase readings first,
then compare your estimate with the direct probability of 1.
