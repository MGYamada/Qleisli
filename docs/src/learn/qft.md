# Building the quantum Fourier transform

Suppose you send 1 or 2 into a circuit. In both cases you measure four
equally likely answers. Has the circuit lost the input? We'll recover
it, then build the same kind of circuit on three qubits.

The **quantum Fourier transform** (QFT) turns a basis label into a
pattern of phases. As you move from one output label to the next, the
phase advances by a fixed fraction of a turn. The input sets that
fraction. The inverse QFT reads the pattern back.

## Start with one qubit

A one-qubit QFT is H. Use the [phase project](phase.md) as a starting
point. From your practice directory, make a copy of its manifest and
the module defining `cphase`.

```sh
cd "$HOME/qleisli-lessons"
mkdir -p qft-lab
cp phase-lab/Qlirgo.toml phase-lab/turns.qli qft-lab/
```

Save this as `qft-lab/main.qli`.

```qli
observe fn main() -> Bit {
    let input = init0();
    let output = h(input);
    measure_z(output)
}
```

Run once with input 0. Then change the first line inside `main` to
`let input = x(init0());` and repeat. Can the two distributions tell
you which input you used?

```sh
qleisli check qft-lab
qleisli run qft-lab
```

Both runs give 0 and 1 with equal probability. Compare the two outputs
**before** measurement. For input 0 the amplitudes point the same way.
For input 1 they point in opposite directions, half a turn apart.

\\[
  \begin{aligned}
    H\ket{0}&=\tfrac1{\sqrt{2}}(\ket{0}+\ket{1}),\\
    H\ket{1}&=\tfrac1{\sqrt{2}}(\ket{0}-\ket{1}).
  \end{aligned}
\\]

With input 1, change the last expression to `measure_z(h(output))`.
Predict the answer and run both commands again. You get 1 with
probability one. H is its own inverse. The two gates must act in the
same run, with no measurement between them.

## Give four outputs different phases

With two qubits, axis 0 has weight 1 and axis 1 has weight 2. We'll
call them `low` and `high`. If the printed bits are \\((a,b)\\),
read the label as \\(a+2b\\). The pair `(1, 0)` represents the number
1. We want its four output amplitudes to advance by 1/4 turn at a time.

Replace `qft-lab/main.qli` with this program.

```qli
use turns::cphase;
use std::measurement::measure_z2;
use std::structure::permute_axes;
use std::transform::qft2;

unitary fn forward2(pair: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> {
    let (low, high) = split(pair);
    let high = h(high);
    let (low, high) = cphase[2](low, high);
    let low = h(low);
    permute_axes(join(low, high))
}

observe fn main() -> (Bit, Bit) {
    let input = join(x(init0()), init0());
    let output = forward2(input);
    measure_z2(output)
}
```

Follow `forward2` on input 1. Keep the order of the two names in view.

1. H on `high` gives two components with the same phase.
2. `low` is 1, so `cphase[2]` turns the component with `high` equal to 1
   by a quarter turn.
3. H on `low` turns its input 1 into two components half a turn apart.
4. `permute_axes` exchanges the output positions. The quarter turn
   goes to the position of weight 1 and the half turn to weight 2.

A quarter turn multiplies an amplitude by the imaginary unit \\(i\\).
Two quarter turns give \\(i^2=-1\\). When both bits are 1, add the
two turns. What amplitude belongs in the last row?

| Label | Pair | Turns | Amplitude |
| --- | --- | --- | --- |
| 0 | `00` | 0 | \\(1/2\\) |
| 1 | `10` | 1/4 | \\(i/2\\) |
| 2 | `01` | 1/2 | \\(-1/2\\) |
| 3 | `11` | 3/4 | \\(-i/2\\) |

Read down the last column in **label order**. The two middle rows
show why the printed order matters. The quarter turn goes with `10`.

Predict what a measurement of these four equal-length amplitudes can
show. Run `qleisli check qft-lab` and `qleisli run qft-lab`. Each pair
has probability 1/4. Keep the table for the next chapter.

## Read the pattern back

Replace the last expression in `main` with
`measure_z2(adjoint(qft2)(output))`. The library's `qft2` is the
forward transform on a pair. `adjoint(qft2)` applies its inverse.

```sh
qleisli check qft-lab
qleisli run qft-lab
```

You get `10`, the original 1. Try these changes one at a time. Check
and run after each edit.

| Change in `main` | Predict, then compare |
| --- | --- |
| Prepare `join(init0(), x(init0()))` | `01`, the number 2 |
| Restore `join(x(init0()), init0())` | `10`, the number 1 |
| Replace `adjoint(qft2)` with `qft2` | `11`, the number 3 |

Write \\(F_4\\) for the transform on four labels. The dagger in
\\(\adj{F_4}\\) stands for `adjoint(qft2)`. Use decimal labels inside
the kets in these two equations. Here \\(\ket{1}\\) means the pair
printed as `10`, and \\(\ket{3}\\) means `11`.

\\[
  \begin{aligned}
    \adj{F_4}F_4\ket{1} &= \ket{1},\\
    F_4 F_4\ket{1} &= \ket{3}.
  \end{aligned}
\\]

The inverse cancels the quarter-turn steps. A second forward transform
reads them with the opposite sign. Going back one place around a circle
of four labels lands on 3. Unlike H, the two-qubit QFT can tell the
two directions apart.

## Trace the three-qubit circuit

Open Figure 5.1 in Nielsen and Chuang, *Quantum Computation and
Quantum Information*, p. 219, or follow the table below. The figure
starts at the highest weight. For \\(n\\) qubits its wire \\(\ket{j_m}\\)
is `reg[n - m]`. In our register axis \\(i\\) has weight \\(2^i\\).
For three qubits the top wire is axis 2.

Each stage applies H to one target. Then lower axes control rotations
on that target, starting at its nearest neighbour. How many controls
will the last stage need?

| Stage | Target `hi` | After H, in order |
| --- | --- | --- |
| 0 | 2 | Axis 1 controls \\(R_2\\) (1/4 turn), then axis 0 controls \\(R_3\\) (1/8 turn) |
| 1 | 1 | Axis 0 controls \\(R_2\\) |
| 2 | 0 | No controls |

Read this circuit from left to right. Each dot controls the rotation
above it. The two crosses mark the final exchange of positions.

```text
axis 2 ──H──R₂──R₃─────────────────×──
            │   │                  │
axis 1 ─────●───┼───H──R₂──────────┼──
                │      │           │
axis 0 ─────────●──────●───H───────×──
```

The distance from control to target is `hi - lo`. Add 1 to get the
index of the rotation. In the first row, the two distances are 1
and 2. That gives `cphase[2]` and `cphase[3]`.

## Turn the table into two loops

Save this as `qft-lab/fourier.qli`. Read `qft_stages` first. Its outer
[static loop](static-loops.md) visits rows. Its inner loop visits the
controls in one row.

```qli
use turns::cphase;
use std::structure::transpose_axes;

pub unitary fn qft_stages[const n: Nat](q: Q<Bits<n>>) -> Q<Bits<n>>
        requires n >= 1 {
    qfor static stage in 0..n carry reg = q {
        static let hi = n - 1 - stage;
        h(excl reg[hi]);
        yield qfor static step in 0..hi carry reg = reg {
            static let lo = hi - 1 - step;
            cphase[hi - lo + 1](ctrl reg[lo], excl reg[hi]);
            yield reg;
        };
    }
}

pub unitary fn forward3(q: Q<Bits<3>>) -> Q<Bits<3>> {
    transpose_axes[3, 0, 2](qft_stages[3](q))
}
```

`requires n >= 1` rules out an empty input. `static let` names an
index known at checking time. Trace stage 0 with `n = 3`. The outer
loop sets `hi = 2`. The inner loop takes steps 0 and 1, giving `lo = 1`
and then `lo = 0`. Its `yield reg;` passes the register along the row.
The outer `yield` passes the result of the whole row to the next one.

For `hi = 0` the inner range is empty. The register passes through
unchanged after H. Compare this case with the last row of the table.

## Reverse the axes and test the result

The figure leaves the final swaps out of the drawing. Read `forward3`
separately. The stages put the smallest phase step on axis 2. To get
the expected output order, exchange axes 0 and 2. Axis 1 stays in
place. `transpose_axes[3, 0, 2]` changes which output position each
wire occupies.

Replace `qft-lab/main.qli` with the following. Here `qft[3]` takes a
register. The earlier `qft2` took a pair. Both use weight 1 for the
first axis.

```qli
use fourier::forward3;
use std::structure::{empty, consume_empty};
use std::transform::qft;

observe fn main() -> ((Bit, Bit), Bit) {
    let reg = put_bit[1, 0](x(init0()), empty());
    let reg = put_bit[2, 1](init0(), reg);
    let reg = put_bit[3, 2](init0(), reg);
    let reg = adjoint(qft[3])(forward3(reg));
    let (a, reg) = take_bit[3, 0](reg);
    let (b, reg) = take_bit[2, 0](reg);
    let (c, rest) = take_bit[1, 0](reg);
    consume_empty(rest);
    ((measure_z(a), measure_z(b)), measure_z(c))
}
```

The input is 1. Which of the three printed positions will hold the 1
after the round trip?

```sh
qleisli check qft-lab
qleisli run qft-lab
```

Expect `100` with probability one. To see why the reversal matters,
remove the outer `transpose_axes[3, 0, 2]` call in `forward3`. Keep
its argument, the call to `qft_stages[3]`, as the function's result.
Run the same commands. The inverse receives the
right turns on the wrong axes. The probability of `100` falls to
about 0.0214. Which output has the largest probability? Look for
`001` at about 0.4268. Restore the call to `transpose_axes` and
check that `100` returns on its own.

## What did the round trip check?

We tested a particular input. To compare two three-qubit transforms
exactly, we need the complex amplitudes for all eight inputs in the
same axis order. The [lesson test](https://github.com/MGYamada/Qleisli/blob/main/tests/qft_hierarchy/book.rs)
compares the complete operation with the standard QFT. It also tries
the inverse, skips the reversal and omits \\(R_3\\) in three separate checks.
Each change must break equality. A table of measurement probabilities
alone would miss phase differences.

In [phase estimation](qpe.md) we'll produce the quarter-turn pattern
without calling `forward2`. The inverse QFT will tell us the angle.
[Shor's algorithm](shor.md) uses the same idea to find a period.
