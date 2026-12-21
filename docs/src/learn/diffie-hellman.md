# Diffie–Hellman key exchange

In **Diffie–Hellman (DH) key exchange**, Alice and Bob each send
a public value and compute the same shared secret. You'll play both
parts. Can you make two different messages lead to the same result?

This is a classical calculation. The program puts both private inputs
in one file so you can check the arithmetic by hand. Use these small
values only for the exercise.

## Compute the two messages

Alice and Bob agree on a prime `p = 23` and a base `g = 3`.
They each choose a private exponent. To get a public value, each
raises `g` to that exponent and takes the remainder after division
by `p`. We write that last step as `mod p`.

| Person | Private exponent | Public value to send |
| --- | --- | --- |
| Alice | `a = 2` | `A = 3² mod 23` |
| Bob | `b = 3` | `B = 3³ mod 23` |

Work out both remainders. Which power needs a reduction?

Copy the manifest from the [first lesson](first-qubit.md#prepare-and-measure).

```sh
cd "$HOME/qleisli-lessons"
mkdir -p dh-lab
cp bit-lab/Qlirgo.toml dh-lab/
```

Save this program in `dh-lab/main.qli`.

```qli
use std::classical::pow_mod;

unitary fn main() -> ((Bit, Bit, Bit, Bit, Bit), (Bit, Bit, Bit, Bit, Bit)) {
    let a = (0, 1, 0);
    let b = (1, 1, 0);
    let (_, alice, _) = pow_mod[3, 23](a);
    let (_, bob, _) = pow_mod[3, 23](b);
    (alice, bob)
}
```

The [`pow_mod` function](../reference/stdlib.md#stdclassical) takes the
base and modulus in square brackets. The exponent goes in parentheses
as three bits with weights 1, 2 and 4, in that order. So `(0, 1, 0)`
means 2 and `(1, 1, 0)` means 3.

The function accepts exponents from 0 through 4 as valid. Both inputs
fit, so we take just the middle result, the five bits of the
remainder. The two `_` patterns skip the validity bit and an auxiliary
power. The program uses only ordinary bits and needs no qubits.

```sh
qleisli check dh-lab
qleisli run dh-lab
```

The checker accepts the program. The simulator prints one line.

```text
1001000100: 1.000000000000e0
```

Split the string after five bits. Each half starts with the weight-1
bit. The weights increase from left to right through 2, 4, 8 and 16.

| Sender | Bits | Public value | Recipient |
| --- | --- | --- | --- |
| Alice | `10010` | 1 + 8 = 9 | Bob |
| Bob | `00100` | 4 | Alice |

## Use the other person's public value

Alice sends `A = 9` and Bob sends `B = 4`. Neither sends an exponent.
Each uses the received value as the base and keeps their own exponent. Predict
Alice's `4² mod 23` and Bob's `9³ mod 23` before running the program.

The base of `pow_mod` is a static argument, so you carry the two
messages between runs by hand. In `dh-lab/main.qli`, replace just
the two lines that call `pow_mod`.

```qli
    let (_, alice, _) = pow_mod[4, 23](a);
    let (_, bob, _) = pow_mod[9, 23](b);
```

```sh
qleisli check dh-lab
qleisli run dh-lab
```

```text
0000100001: 1.000000000000e0
```

Both halves read `00001`. The last bit has weight 16. Alice gets 16
directly. Bob gets 729 and subtracts 31 × 23 to get 16.

## Why do the halves agree?

Substitute the two public values `A = g^a mod p` and `B = g^b mod p` into the
[DH calculation](https://www.rfc-editor.org/rfc/rfc2631.html#section-2.1.1).
Here `^` means exponentiation. You can take remainders after each
multiplication or at the end.

| Person | Computation modulo `p` | Substitute the received value |
| --- | --- | --- |
| Alice | `B^a` | `(g^b)^a = g^(b × a)` |
| Bob | `A^b` | `(g^a)^b = g^(a × b)` |

The products `b × a` and `a × b` agree. Each person can therefore
compute the same value using only their own exponent and the public
message they receive. A protocol can use that value as input to key
derivation. This exercise stops at agreement.

Try the exchange again with `g = 2`. Start both calls with
`pow_mod[2, 23]` and keep the same exponents. Pass the messages
across. Do the two powers agree even before you take remainders?

<details>
<summary>Check the second exchange</summary>

Alice sends 4 and Bob sends 8. Alice computes 8² and Bob computes
4³. Both powers give 64. Taking the remainder modulo 23 gives 18,
so each half of the output reads `01001`.

</details>
