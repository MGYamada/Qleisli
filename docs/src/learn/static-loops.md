# Repeating a gate across a register

How many different answers can three measurements give if each qubit
controls a flip of its neighbour? Start with the two gates from
[Choosing qubits in a register](registers.md), then follow the state
through one more gate. We'll use a loop to describe the repeating part.

## Leave one qubit alone

Work in `$HOME/qleisli-lessons`. Make a separate project so that you can
compare the two circuits.

```sh
mkdir -p chain-lab
cp register-lab/Qlirgo.toml chain-lab/
```

Save this as `chain-lab/main.qli`. Look for the extra insertion and
removal. The circuit between them acts on just two axes.

```qli
use std::structure::{empty, consume_empty};

observe fn main() -> ((Bit, Bit), Bit) {
    let reg = put_bit[1, 0](init0(), empty());
    let reg = put_bit[2, 1](init0(), reg);
    let reg = put_bit[3, 2](init0(), reg);
    h(excl reg[0]);
    cnot(ctrl reg[0], excl reg[1]);
    let (a, reg) = take_bit[3, 0](reg);
    let (b, reg) = take_bit[2, 0](reg);
    let (c, rest) = take_bit[1, 0](reg);
    consume_empty(rest);
    ((measure_z(a), measure_z(b)), measure_z(c))
}
```

The result groups the first two measurements into a pair, then pairs
that with the third. Which digit should always be zero?

```sh
qleisli check chain-lab
qleisli run chain-lab
```

You get `000` and `110` with equal probability. Axis 2 has yet to take
part in a gate.

## Pass the control along

After the `cnot` line add `cnot(ctrl reg[1], excl reg[2]);`. For each
row in the previous run, look at its middle digit. What happens to the
last digit? Check and run again.

| Before the extra gate | Control on axis 1 | After the extra gate |
| --- | --- | --- |
| `000` | 0 | `000` |
| `110` | 1 | `111` |

Read each row of the table as one part of the same state. The two
`cnot` calls act in sequence, with no measurement between them.

\\[
  \begin{aligned}
    \text{After }H &\quad \frac{\ket{000}+\ket{100}}{\sqrt{2}},\\
    0\to 1 &\quad \frac{\ket{000}+\ket{110}}{\sqrt{2}},\\
    1\to 2 &\quad \frac{\ket{000}+\ket{111}}{\sqrt{2}}.
  \end{aligned}
\\]

The arrows name the control and target axes. The last line is a
three-qubit **GHZ state**. Its two amplitudes are equal and positive.
Measuring gives `000` or `111`, each with probability one half.

## Replace the two calls with a loop

Keep H and the readout. Replace just the two `cnot` lines with this block.

```qli
    let reg = qfor static i in 0..2 carry reg = reg {
        cnot(ctrl reg[i], excl reg[i + 1]);
        yield reg;
    };
```

A `qfor static` loop uses a range known when the program is checked.
The upper limit is excluded. Fill in the two axis numbers for each
iteration before you run it.

| `i` | Control `i` | Target `i + 1` |
| --- | --- | --- |
| 0 | 0 | 1 |
| 1 | 1 | 2 |

In `carry reg = reg` the right side supplies the initial register.
The left side names the owner inside one iteration. Each `yield reg;`
passes the updated register to the next iteration. The outer `let reg`
receives the last one. There's one register throughout.

```sh
qleisli check chain-lab
qleisli run chain-lab
```

You should recover `000` and `111`. Change only `0..2` to `0..1`.
Which gate disappears? Verify that `110` returns in place of `111`.
Restore `0..2` for later use.

In the Fourier circuit we'll repeat gates with different amounts of
rotation. First, [make a phase change visible](phase.md).
