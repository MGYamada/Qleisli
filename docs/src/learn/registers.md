# Choosing qubits in a register

In [Building a Bell pair](bell-pair.md), two measurements always agreed.
Can we get the same result if one name holds both qubits? We'll put the
qubits in a **register**, a collection of qubits with numbered positions.
Each position is an **axis**. We'll use the same numbers to read the
answers in Shor's algorithm.

## Start with two separate owners

From the [practice directory](first-qubit.md#prepare-and-measure), make a
project for these experiments. Keep `bit-lab` and `bell-lab` as they are.

```sh
cd "$HOME/qleisli-lessons"
mkdir -p register-lab
cp bit-lab/Qlirgo.toml register-lab/
```

Save the original Bell circuit in `register-lab/main.qli`.

```qli
observe fn main() -> (Bit, Bit) {
    let (a, b) = cnot(h(init0()), init0());
    (measure_z(a), measure_z(b))
}
```

Which pairs should be absent from the distribution?

```sh
qleisli check register-lab
qleisli run register-lab
```

Only `00` and `11` occur, each with probability ½. The first qubit
controls a flip of the second. Keep that result for comparison.

## Give the qubits positions

First leave out the flip. Replace `register-lab/main.qli` with this file.

```qli
use std::structure::{empty, consume_empty};

observe fn main() -> (Bit, Bit) {
    let reg = put_bit[1, 0](init0(), empty());
    let reg = put_bit[2, 1](init0(), reg);
    h(excl reg[0]);
    let (a, reg) = take_bit[2, 0](reg);
    let (b, rest) = take_bit[1, 0](reg);
    consume_empty(rest);
    (measure_z(a), measure_z(b))
}
```

Read the middle line first. `h(excl reg[0]);` applies H to axis 0.
`excl` gives the gate exclusive access to that position for this call.
The updated qubit stays in `reg`. Can the second measurement ever be 1?

Run the same two commands. You should see `00` and `10`, each with
probability one half. We return axis 0 first, so the **left** digit
changes. Write the two digits in that same order inside a ket.

\\[
  \ket{00}\xrightarrow{H\text{ on axis }0}
  \frac{\ket{00}+\ket{10}}{\sqrt{2}}.
\\]

Cover the first digit in each ket. The second digit is zero in both,
so the second measurement is certain.

Here is how the lines around the gate keep track of the register.

| Call | What comes back |
| --- | --- |
| `empty()` | A register with zero qubits |
| `put_bit[1, 0]` | A register of width 1 with the supplied qubit at axis 0 |
| `put_bit[2, 1]` | A register of width 2 with the next qubit at axis 1 |
| `take_bit[2, 0]` | The qubit at axis 0 and the other qubit in a register of width 1 |
| `take_bit[1, 0]` | The last qubit and an empty register |

The first number is the width of the larger register. The second is
the position to insert or remove. After removing axis 0, the old axis 1
moves down to 0. That's why both removals use index 0.
`consume_empty(rest)` finishes the empty owner.

The register with two qubits has type `Q<Bits<2>>`. You can choose
positions inside it while the checker tracks the whole owner.

## Put the flip back

Immediately after `h(excl reg[0]);` insert this line.

```qli
    cnot(ctrl reg[0], excl reg[1]);
```

Predict which of the two outcomes changes. Check and run again.

```sh
qleisli check register-lab
qleisli run register-lab
```

The `00` component stays put. The `10` component becomes `11`.
That gives the same two probabilities as the original Bell circuit.

`ctrl` uses the first axis as a quantum control. It does not read a
classical bit or measure that axis. The second axis can flip, so the
call takes exclusive access to it. The two positions must be distinct.
After the call you can use `reg` again, even when its qubits are entangled.

Keep the file with the flip in place. Next, [extend the correlation to
three qubits](static-loops.md).
