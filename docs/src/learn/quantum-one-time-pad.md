# Encrypting a qubit with a quantum one-time pad

In [BB84](bb84.md), Alice and Bob use qubits to obtain matching
classical bits. Here they already share two private bits. Alice uses
them to encrypt a qubit. Can Bob recover its state even when the
qubit belongs to a Bell pair?

A [**quantum one-time pad**](https://arxiv.org/abs/quant-ph/0003101)
encrypts one qubit using two fresh, independent, uniformly random
bits. The key is independent of the message. This exercise models
that assumption locally. It uses no bits from the BB84 simulation.

## Encrypt a minus state

Call the key bits `flip` and `sign`. Alice applies X when `flip`
is one, then Z when `sign` is one. She sends only the encrypted
qubit, the **ciphertext**. Bob uses his copy of the key to undo
the gates in reverse order.

Start with the minus state. An X measurement on this input gives
one with certainty. Predict the X measurement of the ciphertext
when the readout has no access to the key.

Copy the manifest from the [first lesson](first-qubit.md#prepare-and-measure).

```sh
cd "$HOME/qleisli-lessons"
mkdir -p pad-lab
cp bit-lab/Qlirgo.toml pad-lab/
```

Save this program in `pad-lab/main.qli`.

```qli
unitary fn encrypt(q: Q<Bit>, (flip, sign): (Bit, Bit)) -> Q<Bit> {
    let q = if flip { x(q) } else { q };
    if sign { z(q) } else { q }
}

unitary fn decrypt(q: Q<Bit>, (flip, sign): (Bit, Bit)) -> Q<Bit> {
    let q = if sign { z(q) } else { q };
    if flip { x(q) } else { q }
}

observe fn pad(q: Q<Bit>) -> ((Bit, Bit), Q<Bit>) {
    let key = (measure_z(h(init0())), measure_z(h(init0())));
    (key, encrypt(q, key))
}

observe fn main() -> Bit {
    let message = h(x(init0()));
    let (_, cipher) = pad(message);
    measure_z(h(cipher))
}
```

For each fixed key, `encrypt` and `decrypt` are unitary. The local
helper `pad` uses `observe` because it measures two fresh qubits
to simulate the shared bits. Its return value lets you choose what
the rest of the simulation sees. The `_` pattern in `main` leaves
the key out of the readout.

```sh
qleisli check pad-lab
qleisli run pad-lab
```

The checker accepts the program. The simulator prints two lines.

```text
0: 5.000000000000e-1
1: 5.000000000000e-1
```

X multiplies the minus state by −1. Z exchanges the
plus and minus states. Two of the four keys therefore give each
X outcome. Can you show that the ciphertext has the same state
for *every* input?

## Sum the four branches

Let `f` and `s` stand for `flip` and `sign`. Matrix products act
from right to left, so Alice applies \\(U_{fs}=Z^s X^f\\).
Each key labels one branch of the [instrument](bb84.md#see-what-a-measurement-leaves-behind)
for `pad`. The branch includes the key's probability.

\\[
  \mathcal E_{fs}(\rho)=\tfrac14 U_{fs}\rho \adj{U_{fs}}.
\\]

When `main` leaves out the key, all four branches contribute to
the same quantum output. Their sum is a **quantum channel**, a
completely positive, trace-preserving map. It takes a valid state
to a valid state even when it acts on one part of an entangled pair.

Write the input density matrix in the Z basis. Its diagonal entries
are the probabilities of zero and one. The off-diagonal entries
describe coherence. For any input qubit, the two diagonal entries
sum to one.

\\[
  \rho = \begin{pmatrix} p & c \\ \bar c & 1-p \end{pmatrix}.
\\]

Average over `sign` first. For either choice of `flip`, conjugating
by Z reverses the signs of both off-diagonal entries. They cancel
in the average. The two choices of `flip` give opposite orders
of the diagonal entries, each with weight 1/2.

\\[
  \begin{aligned}
    \sum_{f,s}\mathcal E_{fs}(\rho)
      &= \tfrac12\begin{pmatrix}p&0\\0&1-p\end{pmatrix} \\
      &\quad + \tfrac12\begin{pmatrix}1-p&0\\0&p\end{pmatrix} \\
      &= \tfrac{I}{2}.
  \end{aligned}
\\]

This is the **maximally mixed state**. The calculation explains
why every input gives the same ciphertext state after averaging
over the key. The first run checks just one input in one basis.

## Let Bob use the key

Replace only `main` in `pad-lab/main.qli`. Predict which line
disappears when Bob decrypts before measuring.

```qli
observe fn main() -> Bit {
    let message = h(x(init0()));
    let (key, cipher) = pad(message);
    let restored = decrypt(cipher, key);
    measure_z(h(restored))
}
```

```sh
qleisli check pad-lab
qleisli run pad-lab
```

```text
1: 1.000000000000e0
```

Bob uses the same two bits that Alice used. In each branch,
the two Z gates cancel first, then the two X gates cancel.

\\[
  \adj{U_{fs}} U_{fs} = X^f Z^s Z^s X^f = I.
\\]

The order of operations matters. In the first run, the readout
averages the encrypted states. Here Bob applies the matching
inverse inside each branch. Averaging the four restored states
gives back the input.

## Check the joint state

Encrypt one half of a [Bell pair](bell-pair.md). Keep the other
half as a reference. Either half alone already has state \\(I/2\\).
How can you check that decryption restores the correlations too?

Replace `main` once more. The last two lines undo the Bell
preparation and measure both qubits. Predict the two output bits.

```qli
observe fn main() -> (Bit, Bit) {
    let (reference, message) = cnot(h(init0()), init0());
    let (key, cipher) = pad(message);
    let restored = decrypt(cipher, key);
    let (reference, restored) = cnot(reference, restored);
    (measure_z(h(reference)), measure_z(restored))
}
```

```sh
qleisli check pad-lab
qleisli run pad-lab
```

<details>
<summary>Check the two-bit result</summary>

```text
00: 1.000000000000e0
```

The reference never enters `pad` or `decrypt`. In each branch
the joint operation is \\(I\otimes(\adj{U_{fs}}U_{fs})\\),
the identity on the pair. The final CNOT and Hadamard therefore
take the original Bell state back to two zeros.

If you test individual keys by hand, the simulator can print a tiny
second line for `10` from floating-point roundoff. The identity
above gives that outcome probability zero for every key.

</details>
