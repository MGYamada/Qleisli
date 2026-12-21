<a class="qleisli-logo" href="https://github.com/MGYamada/Qleisli" aria-label="Qleisli on GitHub">
{{#include ../../assets/lockup/qleisli-horizontal.svg}}
</a>

# Qleisli Programming Language

Qleisli is an experimental language for structured quantum algorithms. A
Qleisli program prepares qubits, applies gates to them and measures them to
obtain ordinary bits. The checker reads the whole program before any of that
happens. It rejects a program that uses a qubit twice, loses one, or measures
where its signature promised not to.

## Three ideas

You will meet three ideas again and again in this book.

- A quantum value has one owner, and the program uses that owner once. A gate
  takes an owner and returns one. A measurement takes an owner and returns a
  bit. The checker follows every owner to the place where the program gives
  it up.
- A function declares its effect. The word before `fn` says whether the
  function computes on ordinary data, applies gates, prepares qubits or
  measures. The checker compares that word with the body.
- A separate verifier decides acceptance. The compiler translates your source
  and proposes a result. An independent native program, built from Lean,
  checks the proposal before anything runs. A program you write and a program
  a tool generates pass through the same checks.

## How to use this book

**Beginner** starts with nine lessons. If you can read a function
and use a terminal, start with [Measuring your first qubit](learn/first-qubit.md).
You'll meet the quantum operations as you use them. Each lesson tells you
which file to open, asks you to predict a result, and lets you run the
program to check.

| Lesson | What you learn |
| --- | --- |
| [Measuring your first qubit](learn/first-qubit.md) | Set up the tools, write a function, read a distribution |
| [Following a quantum owner](learn/ownership.md) | Why the checker rejects a reused or forgotten qubit, and how to repair each case |
| [Building a Bell pair](learn/bell-pair.md) | Operations on two owners, and correlated measurements |
| [Writing functions and modules](learn/functions-and-modules.md) | Parameters, results, files and `pub` |
| [Choosing an effect](learn/effects.md) | What `classical`, `unitary`, `isometry` and `observe` promise |
| [Teleporting a qubit](learn/teleportation.md) | Measurement results that steer later gates |
| [Searching four inputs](learn/search.md) | The standard library and a small Grover search |
| [Stating what an operation means](learn/contracts.md) | A meaning, two implementations and a caller that accepts either |
| [Working with the tools](learn/tools.md) | Every `qleisli` command you need, on the projects you built |

The last three **Beginner** lessons prepare you for the Fourier
transform. Keep the practice directory you used above.

| Lesson | What you learn |
| --- | --- |
| [Choosing qubits in a register](learn/registers.md) | Make a Bell pair by selecting two axes of one register |
| [Repeating a gate across a register](learn/static-loops.md) | Pass a register through a loop to entangle three qubits |
| [Making a phase visible](learn/phase.md) | Use interference to see the effect of a controlled rotation |

**Intermediate** has eight lessons. The first four show how a
measurement can reveal a repeating pattern and help us find factors.

| Lesson | What you learn |
| --- | --- |
| [Building the quantum Fourier transform](learn/qft.md) | Encode a number in phases and recover it with the inverse transform |
| [Reading an angle with phase estimation](learn/qpe.md) | Turn controlled applications of a gate into a two-bit estimate |
| [Factoring 15 with Shor's algorithm](learn/shor.md) | Read the measured bits, check a period by hand and recover 3 and 5 |
| [Factoring 21 with Shor's algorithm](learn/shor21.md) | Pass a reading between programs and decide when to measure again |

The next four connect phase estimation to the Grover search you built
in Beginner. How can measuring a rotation tell us how many inputs
match a rule, or how often a circuit will succeed?

| Lesson | What you learn |
| --- | --- |
| [When the phase falls between two values](learn/precision.md) | Compare taking more shots with adding a control |
| [Amplitude amplification](learn/amplification.md) | See why a second Grover step can undo the gain from the first |
| [Quantum counting](learn/counting.md) | Estimate how many pairs open a lock and spot a misleading reading |
| [Quantum amplitude estimation](learn/amplitude-estimation.md) | Estimate the probability of 1 and check it with a direct measurement |

**Advanced** explores quantum cryptography in two lessons. Follow a
quantum state through a protocol and decide which classical results
to keep. How does that choice change the quantum channel you see?

| Lesson | What you learn |
| --- | --- |
| [Measurement instruments in BB84](learn/bb84.md) | Derive the probabilities of sifted bits and reproduce them with a Bell pair |
| [Encrypting a qubit with a quantum one-time pad](learn/quantum-one-time-pad.md) | Average over a private key and check that decryption restores entanglement |

Use **Reference** whenever you need a language rule, an API, or an
explanation of the implementation.
[System architecture](architecture/system.md) names the parts.
[Compiler architecture](architecture/compiler.md) shows where the diagnostics
you repaired come from. [Verifier architecture](architecture/verifier.md)
explains what an accepted check establishes and what it leaves open.

| Reference topic | Content |
| --- | --- |
| Language Reference | The rules of the language, from [source text](reference/source-text.md) and [types](reference/type-model.md) to the [standard library](reference/stdlib.md) and [realization](reference/realization.md) |
| Design history | The decisions arising from two retired design packets and the proposals that were never adopted |
| Roadmap | The [six algorithm goals](imaginary-v1/index.md) for Qleisli 1.0.0 |
| Constitutional authority | The adopted records that bound what a check may claim, starting from the [authority hierarchy](reference/authority.md) |
| Contributing | The [build guide](building.md) and the style guide for the chapters |

The [roadmap](https://github.com/MGYamada/Qleisli/blob/main/ROADMAP.md) records
planned language features and their status.

## About Qleisli

Qleisli and its tools are independent projects. They are not affiliated with,
endorsed by, or sponsored by the Rust Project or the Rust Foundation.

**Qleisli is pronounced exactly like Kleisli.** Its initial Q marks the
classical-to-quantum ecosystem lift without changing the pronunciation. See
the canonical [project name and pronunciation](reference/project-identity.md).

The Qleisli Constitution establishes the Qleisli Soundness Theorem, the
Physical Realizability Theorem, and the Resource Safety Theorem as its three
fundamental proof obligations.
