# Reading an angle with phase estimation

In [the Fourier experiment](qft.md#give-four-outputs-different-phases)
we started with the number 1 and made a sequence of quarter turns.
Can we start with a gate that makes a quarter turn and recover the
number 1? **Quantum phase estimation** (QPE) uses controlled applications
of a gate to make that sequence, then reads it with an inverse QFT.

## Look at the control

From `$HOME/qleisli-lessons` make a project with the same manifest as
before.

```sh
mkdir -p angle-lab
cp qft-lab/Qlirgo.toml angle-lab/
```

Save this as `angle-lab/main.qli`.

```qli
observe fn main() -> (Bit, Bit) {
    let target = x(init0());
    let control = h(init0());
    let (control, target) = controlled(z)(control, target);
    (measure_z(h(control)), measure_z(target))
}
```

The [phase experiment](phase.md#use-a-qubit-to-choose-whether-to-turn)
put the target in a superposition. This time the **control** is in a
superposition and the target starts at 1. Z makes a half turn on 1.
Will the last H return the control to 0?

```sh
qleisli check angle-lab
qleisli run angle-lab
```

You get `11` every time. Follow the two components just before the
last H. The first digit is the control.

| Bits | Action on target | Sign relative to \\(\ket{01}\\) |
| --- | --- | --- |
| `01` | Skip Z | Same sign |
| `11` | Apply Z to 1 | Opposite sign |

Both rows have the same target, \\(\ket{1}\\). Factor it out on the
right. The symbol \\(\otimes\\) joins the control state on the left
with the target state on the right.

\\[
  \frac{\ket{01}-\ket{11}}{\sqrt{2}}
  = \ket{-}\otimes\ket{1}.
\\]

The control is in the minus state. The last H takes it to
\\(\ket{1}\\), explaining the first digit of `11`. This transfer
of a phase to the control is called **phase kickback**.

Try `let target = init0();` instead. Z leaves 0 alone, so the signs
agree and the answer is `00`. Check and run to confirm.

## Make a quarter turn visible on two controls

An **eigenstate** of a gate is a state the gate returns unchanged
apart from an overall phase. For the S gate, \\(\ket{1}\\) is an
eigenstate with a quarter turn. Applying S twice gives a half turn.

\\[
  S\ket{1}=i\ket{1},\qquad
  S^2\ket{1}=-\ket{1}.
\\]

Let's find out how much one application contributes.

Replace `angle-lab/main.qli` with this program. It prepares two
controls, each with H, and uses the same target for both calls.

```qli
use std::gate::s;
use std::transform::qft2;

unitary fn evolve(q: Q<Bit>) -> Q<Bit> {
    s(q)
}

observe fn main() -> ((Bit, Bit), Bit) {
    let target = x(init0());
    let (a, target) = controlled(evolve)(h(init0()), target);
    let (b, target) = controlled(power(evolve, 2))(h(init0()), target);
    let pair = join(a, b);
    let (a, b) = split(pair);
    ((measure_z(a), measure_z(b)), measure_z(target))
}
```

The first control, `a`, has weight 1. The second, `b`, has weight 2.
`power(evolve, 2)` applies the same operation twice. Count how many
applications act on the target in each component.

| \\((a,b)\\) | Applications | Turns |
| --- | --- | --- |
| `(0, 0)` | 0 | 0 |
| `(1, 0)` | 1 | 1/4 |
| `(0, 1)` | 2 | 1/2 |
| `(1, 1)` | 1 + 2 | 3/4 |

The target stays at 1 in every row. Compare the last column with
[the four phases of input 1](qft.md#give-four-outputs-different-phases).
Which part of the output can you predict with certainty before using
the inverse QFT?

Run `qleisli check angle-lab` and `qleisli run angle-lab`. You should
see `001`, `011`, `101` and `111` with probability 1/4 each. The
last bit is always 1. The first two give no preference to any row yet.

## Decode the phase

Change only `let (a, b) = split(pair);` to the following line.

```qli
    let (a, b) = split(adjoint(qft2)(pair));
```

The inverse QFT receives the entire pattern before any measurement.
Which input produced that pattern in the previous chapter?

```sh
qleisli check angle-lab
qleisli run angle-lab
```

Expect `101` with probability one. Read the result in two groups.

| Printed bits | Meaning |
| --- | --- |
| `10` | The controls have weights 1 and 2, in that order |
| `1` | The target is 1 |

Two controls distinguish four evenly spaced angles. Write \\(\phi\\)
for the phase in turns. Use only the first two digits, \\(a\\) and
\\(b\\), to read the position \\(y\\) on that dial.

\\[
  \begin{aligned}
    y &= a+2b = 1+2\cdot 0 = 1,\\
    \phi &= \frac{y}{4} = \frac14.
  \end{aligned}
\\]

The last digit tells you about the target. Cover it before decoding
the next result.

## Try a different gate

In `evolve` replace `s(q)` with `z(q)`. Z makes a half turn on 1.
Which of the two controls should give a 1 after the inverse QFT?

Check and run. You get `011`. The first two bits are `01`, the integer
2, so the estimate is 2/4. Try changing the target to `init0()`. You
should see `000` because Z gives 0 no turn.

These angles fit the four available positions exactly. An angle
between positions can give several outcomes. A target made from
different eigenstates can also give several outcomes, even if each
angle fits exactly. We'll meet the second case in
[Shor's algorithm](shor.md).

## Optional exercise: read an eighth turn

Save your two-control version first. Change the operation to `t(q)`
with target 1. To read 1/8 exactly, build a third control for the
fourth power, join the three controls as `join(join(a, b), c)`, and
use the inverse of `std::transform::qft3`. Split the result twice.
Adapt the return type to include the third control.

Predict the first three bits, then check your work against the
[three-control example](https://github.com/MGYamada/Qleisli/tree/main/examples/phase_estimation).
The controls should read `100` and the target 1. The denominator is
eight. The next chapter uses just two controls.
