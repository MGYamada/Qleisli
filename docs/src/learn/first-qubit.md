# Measuring your first qubit

A qubit is a quantum system with two basis states, called zero and one.
What bit do you expect to see when you prepare the zero state and measure
in that basis? Write a program to find out, then change its preparation.

## Set up the tools

Follow [Installing Qleisli](install.md) to set up the CLI and its matching
native verifier. Keep the configured shell open for the lessons.

## Prepare and measure

Create a practice directory. In the following lessons, run the commands
from `qleisli-lessons`, the parent of your projects.

```sh
mkdir -p "$HOME/qleisli-lessons/bit-lab"
cd "$HOME/qleisli-lessons"
```

Save this manifest as `bit-lab/Qlirgo.toml`. It tells Qleisli which edition
to use when reading this directory.

```toml
schema-version = 2

[qrate]
edition = "2026"
```

In `bit-lab/main.qli`, write a function that prepares a qubit and measures it.

```qli
observe fn main() -> Bit {
    let q = init0();
    measure_z(q)
}
```

Read the first line as a promise to the caller. The function is named
`main`, the empty parentheses mean it takes no arguments, and `-> Bit`
says it returns one ordinary bit. The word `observe` allows this
function to measure a qubit. [Choosing an effect](effects.md) covers the
other words that can stand there.

Execution starts inside the braces. `init0()` prepares a qubit in the
zero state. The `let` binding names its owner `q`. The final expression,
`measure_z(q)`, measures in the computational basis and returns the
measured bit. Let's see what that looks like in the terminal.

```sh
qleisli check bit-lab
qleisli run bit-lab
```

The checker accepts the project. The simulator prints one line.

```text
0: 1.000000000000e0
```

Read the bit on the left and its probability on the right. Write
\\(\ket{0}\\) and \\(\ket{1}\\) for the two basis states. Read
\\(\ket{0}\\) aloud as "ket zero". A **ket** describes a quantum state.
Here `init0()` prepares \\(\ket{0}\\), so `measure_z` returns the ordinary
bit `0` with probability one.

## Change the preparation

Replace `let q = init0();` with `let q = h(init0());`. The Hadamard gate
`h`, written \\(H\\), prepares an equal superposition. Read the left
side as the call `h(init0())` and the right side as its result.

\\[
  H\ket{0} = \frac{1}{\sqrt{2}}\ket{0}
           + \frac{1}{\sqrt{2}}\ket{1}.
\\]

The number multiplying each ket is its **amplitude**. To predict a
`measure_z` result, square the magnitude of its amplitude. Write
\\(P(0)\\) for the probability of reading `0`. The vertical bars give
the magnitude. Here both amplitudes are positive, so you can square
each one directly.

\\[
  P(0)=P(1)=\left|\frac{1}{\sqrt{2}}\right|^2=\frac12.
\\]

Run `qleisli run bit-lab` again and compare the two lines with your
prediction. Use `sample` to see eight individual measurements, called shots.

```sh
qleisli sample bit-lab --shots=8 --seed=0
```

Each shot starts with a fresh preparation. Eight shots can give unequal
counts even when the probabilities are equal.

Try `h(h(init0()))` and predict what `run` will show. Applying Hadamard
twice returns the qubit to its starting state, \\(H(H\ket{0})=\ket{0}\\).
The two gates act before any measurement. In [Making a phase visible](phase.md)
you'll see how the amplitude for `1` cancels.

Next, [follow the owner through a measurement](ownership.md).
