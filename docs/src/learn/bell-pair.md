# Building a Bell pair

In the previous lesson both output bits came from a single measurement.
Here you will measure two qubits, one time each. First predict whether
their results can disagree.

## Entangle two qubits

From the [practice directory](first-qubit.md#prepare-and-measure), make
another project using the same edition.

```sh
mkdir -p bell-lab
cp bit-lab/Qlirgo.toml bell-lab/Qlirgo.toml
```

Save the following function as `bell-lab/main.qli`.

```qli
observe fn main() -> (Bit, Bit) {
    let control = h(init0());
    let target = init0();
    let (control, target) = cnot(control, target);
    (measure_z(control), measure_z(target))
}
```

`cnot` takes the control first and the target second. Here the control is in
an equal superposition and the target starts at zero. A controlled-NOT flips
the target on the component where the control is one. The returned pair has
the same order, so the pattern binds the first owner to `control` and the
second to `target`.

```sh
qleisli check bell-lab
qleisli run bell-lab
```

The checker accepts the program. The simulator assigns probability one half
to `00` and one half to `11`. Where did the other two pairs go?

Read a two-qubit ket in the same order as the returned pair. For example,
\\(\ket{10}\\) has control one and target zero. Follow the two components
through `cnot`. Only the second component changes.

\\[
  \begin{aligned}
    \text{Before} &\quad \frac{\ket{00}+\ket{10}}{\sqrt{2}},\\
    \text{After}  &\quad \frac{\ket{00}+\ket{11}}{\sqrt{2}}.
  \end{aligned}
\\]

The second line is an entangled **Bell pair**. The two names give you
separate owners, but the state describes both qubits together. Neither
\\(\ket{01}\\) nor \\(\ket{10}\\) has any amplitude after the gate.

## Try two independent preparations

Replace the three `let` lines inside `main` with
`let (control, target) = (h(init0()), h(init0()));`. Keep the two measurement
calls and run the project again. This time the two Hadamards prepare

\\[
  \frac{\ket{00}+\ket{01}+\ket{10}+\ket{11}}{2}.
\\]

All four pairs have probability \\((1/2)^2=1/4\\). Either circuit gives
a fair bit if you look only at the control. Look at both bits and ask
how often they disagree. For the Bell pair the answer is zero. For the
independent pair, add the probabilities of `01` and `10` to get one half.

Next, [give the Bell circuit its own function and module](functions-and-modules.md)
so you can try different inputs.
