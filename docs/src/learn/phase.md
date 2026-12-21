# Making a phase visible

In [Searching four inputs](search.md#mark-one-candidate) a gate changed a
sign, but all four probabilities stayed the same. How could we tell that
the gate did anything? Let's try it with just one qubit. The circuit
will also give us the controlled rotations for the Fourier transform.

## Change a sign

From `$HOME/qleisli-lessons`, create a project.

```sh
mkdir -p phase-lab
cp bit-lab/Qlirgo.toml phase-lab/
```

Save this in `phase-lab/main.qli`.

```qli
observe fn main() -> Bit {
    let q = h(init0());
    let q = phase[1, 1](q);
    measure_z(q)
}
```

H gives the components for 0 and 1 equal positive amplitudes. Think of
each amplitude as an arrow. Its squared length gives the probability,
and its angle is its **phase**. The gate `phase[1, 1]` turns just the
arrow for 1 by half a turn. It points in the opposite direction.
Which probability changes?

```sh
qleisli check phase-lab
qleisli run phase-lab
```

Compare the states before and after the turn. The minus sign belongs
to the second term alone.

\\[
  \begin{aligned}
    \ket{+} &= \frac{\ket{0}+\ket{1}}{\sqrt{2}},\\
    \ket{-} &= \frac{\ket{0}-\ket{1}}{\sqrt{2}}.
  \end{aligned}
\\]

Neither arrow changed length. Both outcomes have probability one half.
Remove the line containing `phase[1, 1]` and run again to check.

## Let the amplitudes interfere

With the phase line removed, change `measure_z(q)` to `measure_z(h(q))`.
You have applied H twice. Predict the result from
[the first lesson](first-qubit.md#change-the-preparation), then check and
run. You should get 0 every time.

Put the half-turn line back between the two H gates. Run again.
This time you get 1 every time. Why?

Write the incoming state as \\(a\ket{0}+b\ket{1}\\). The second H adds
the two amplitudes for its 0 output and subtracts them for its 1 output.
It scales both results by the same factor.

\\[
  \begin{aligned}
    \text{Amplitude of }0 &= \frac{a+b}{\sqrt{2}},\\
    \text{Amplitude of }1 &= \frac{a-b}{\sqrt{2}}.
  \end{aligned}
\\]

Without the turn, \\(b=a\\) and the difference vanishes. With the
half turn, \\(b=-a\\) and the sum vanishes. This is **interference**.
The order matters. Add or subtract the amplitudes first, then square
the magnitude to get the probability.

## Choose the size of the turn

The rotation \\(R_k\\) adds \\(1/2^k\\) of a turn to the 1 component.
Write it as `phase[1, k]`. The first number counts steps. The second
tells us how many times to halve a full turn to get one step.

Change only the second number, check and run after each change, and
compare your prediction with the last column. Keep both H gates.

| Between the H gates | Turn | \\(P(1)\\) |
| --- | --- | --- |
| No gate | 0 | 0 |
| `phase[1, 1]` | 1/2 | 1 |
| `phase[1, 2]` | 1/4 | 1/2 |
| `phase[1, 3]` | 1/8 | About 0.1464 |

With a quarter turn the arrows are perpendicular. The sum and
difference have the same length. With an eighth turn the arrows are
closer together, so their difference is shorter.

<details>
<summary>Where does 0.1464 come from?</summary>

Write \\(\phi\\) for the fraction of a turn in the table.
After the first H each arrow has length \\(1/\sqrt{2}\\).
The distance between their tips is the length of their difference.
Bisect the angle between them to get two right triangles. Each has
angle \\(\pi\phi\\) radians at the centre.

\\[
  \begin{aligned}
    \lvert a-b\rvert &= \frac{2}{\sqrt{2}}\sin(\pi\phi),\\
    P(1) &= \frac{\lvert a-b\rvert^2}{2}
          = \sin^2(\pi\phi).
  \end{aligned}
\\]

For `phase[1, 3]` the turn is \\(\phi=1/8\\).
In degree mode, square the sine of \\(22.5^\circ\\) to get about
\\(0.1464\\).

</details>

## Use a qubit to choose whether to turn

[Give the gates their own module](functions-and-modules.md#move-the-function-into-a-module).
Save this file as `phase-lab/turns.qli`.

```qli
unitary fn rk[const k: Nat](q: Q<Bit>) -> Q<Bit> {
    phase[1, k](q)
}

pub unitary fn cphase[const k: Nat](control: Q<Bit>, target: Q<Bit>)
        -> (Q<Bit>, Q<Bit>) {
    controlled(rk[k])(control, target)
}
```

`const k: Nat` says the caller chooses a natural number when the
program is checked. `rk[2]` names the quarter turn. `controlled(rk[2])`
performs it on the component where the control is 1. The public function
`cphase` gives that two-qubit operation a name we can also call on axes
of a register. Both owners come back, control first.

Replace `phase-lab/main.qli` with the following. Which outcome should
you get with the control set to zero?

```qli
use turns::cphase;

observe fn main() -> (Bit, Bit) {
    let control = init0();
    let target = h(init0());
    let (control, target) = cphase[1](control, target);
    (measure_z(control), measure_z(h(target)))
}
```

```sh
qleisli check phase-lab
qleisli run phase-lab
```

The control selects no turn. The two H gates on the target cancel and
you get `00`. Change the first line inside `main` to
`let control = x(init0());`. Predict the second bit, then check and run.
You get `11`. Leave the control at 1 and try `cphase[2]`. This time
`10` and `11` are equally likely.

## Add a second control

Replace `phase-lab/main.qli` with this experiment. Start both controls
at 1 and put the third qubit between two Hadamards again.

```qli
use std::gate::z;

observe fn main() -> (Bit, Bit, Bit) {
    let a = x(init0());
    let b = x(init0());
    let c = h(init0());
    let (a, bc) = controlled(controlled(z))(a, join(b, c));
    let (b, c) = split(bc);
    (measure_z(a), measure_z(b), measure_z(h(c)))
}
```

The outer control is `a`. Its target is the entire inner operation's
input, so `join(b, c)` groups the inner control and its target into one
owner. Split that owner again before measuring. Only the `111` component
changes sign. Run the program and you should see `111`. Replace either
`x(init0())` with `init0()` and the last bit becomes 0. For a doubly
controlled X, the library provides `std::gate::toffoli`.

Keep `turns.qli`. In [the quantum Fourier transform](qft.md) you will
choose a different `k` for each distance between two axes.
