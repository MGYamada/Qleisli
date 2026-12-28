"""A small independent phase oracle and explicit joint-wire controls."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Case:
    width: int
    scratch: int
    word: str
    target: str

    @property
    def axes(self):
        return "prt"[:self.width] + "ab"[:self.scratch]

    def inverse(self, indices):
        # D denotes the adjoint of S. The other gates are involutions.
        return [self.word.split()[i].replace("S", "D") for i in indices]


# Each token is the gate followed by its ordered wires, target last.
CASES = {
    "bell": Case(1, 1, "Cpa Za", "Z"),
    "two_bells": Case(2, 1, "Tpra Za", "CZ"),
    "phase_first": Case(1, 1, "Zp Cpa", "Z"),
    "quarter": Case(1, 1, "Cpa Sa", "S"),
    "subset": Case(2, 1, "Cpa Za", "ZI"),
    "reverse": Case(2, 1, "Trpa Za", "CZ"),
    "parity": Case(2, 1, "Cpa Cra Za", "ZZ"),
    "masked": Case(2, 1, "Cpa Tpra Cpa Za", "CZ"),
    "chain": Case(1, 2, "Cpa Cab Zb", "Z"),
    "parity3": Case(3, 1, "Cpa Cra Cta Za", "ZZZ"),
    "negated": Case(1, 1, "Cpa Za", "-Z"),
    "erased": Case(2, 1, "Tpra Za", "II"),
}


def target_phase(target, bits):
    """Return the exponent of i for the required diagonal action."""
    p, r, t = (bits.get(axis, 0) for axis in "prt")
    return {
        "Z": 2*p, "S": p, "CZ": 2*p*r, "ZI": 2*p, "ZZ": 2*(p+r),
        "ZZZ": 2*(p+r+t), "-Z": 2*(1+p), "II": 0,
    }[target] % 4


def fits(case, indices):
    operations = case.word.split() + case.inverse(indices)
    for data in product((0, 1), repeat=case.width):
        initial = dict(zip(case.axes, data + (0,)*case.scratch, strict=True))
        bits, phase = initial.copy(), 0
        for op in operations:
            if op[0] in "CT":
                bits[op[-1]] ^= all(bits[axis] for axis in op[1:-1])
            else:
                phase += {"Z": 2, "S": 1, "D": -1}[op[0]] * bits[op[1]]
        if bits != initial or phase % 4 != target_phase(case.target, initial):
            return False
    return True


def shortest(case):
    for length in range(4):
        words = product(range(len(case.word.split())), repeat=length)
        found = [list(indices) for indices in words if fits(case, indices)]
        if found:
            return found
    return []


GATES = {"C": "cnot", "T": "toffoli", "Z": "z", "S": "s", "D": "sdg"}


def statement(op):
    args = ", ".join(op[1:])
    binding = args
    if op[0] == "C":
        binding = f"({args})"
    elif op[0] == "T":
        binding = f"(({op[1]}, {op[2]}), {op[3]})"
    return f"let {binding} = {GATES[op[0]]}({args});"


def probe_goal(case):
    return dict(width=case.width, scratch=case.width, initial=0, logical=case.target,
                word=[dict(gate=GATES[op[0]], axes=[case.axes.index(a) for a in op[1:]])
                      for op in case.word.split()])


def block(header, lines):
    return header + " {\n    " + "\n    ".join(lines) + "\n}\n"


def control(case, source, indices, *, simulate=False):
    """Expose every wire. Check the full contract or execute the gates directly."""
    imports, body = source.split("unitary fn expected_map")
    specification, body = body.split("unitary fn mark")
    implementation, observer = body.split("observe fn main() -> ")
    operations = [statement(op) for op in case.word.split()]
    original = implementation.split("let a = init0();\n    ")[1]
    if case.scratch == 2:
        original = original.removeprefix("let b = init0();\n    ")
    if [s.strip() for s in original.strip().splitlines()[:-2]] != operations:
        raise ValueError("gate word differs from the original mark")

    ty, join, initial, readout = "Bit", "p", "h(init0())", "measure_z(p)"
    for axis in case.axes[1:]:
        ty = f"({ty}, Bit)"
        join = f"join({join}, {axis})"
        initial = f"join({initial}, h(init0()))"
        readout = f"({readout}, measure_z({axis}))"
    split = [f"let (q, {a}) = split(q);" for a in case.axes[:1:-1]]
    split.append(f"let (p, {case.axes[1]}) = split(q);")

    def unitary(name, gates):
        return block(f"unitary fn {name}(q: Q<{ty}>) -> Q<{ty}>", split + gates + [join])

    # Retain the independently written data specification. Extend its action
    # to nonzero workspace too, including the cross term for i^(p XOR a).
    spec = [s.strip() for s in specification.strip().splitlines()[1:-2]]
    spec = spec[2 if case.width == 3 else 1:]
    if case.target == "S":
        spec += ["let a = s(a);", "let (p, a) = controlled(z)(p, a);"]
    elif case.scratch == 2:
        spec += ["let a = z(a);", "let b = z(b);"]
    elif case.target != "II" and "Za" in case.word.split():
        spec.append("let a = z(a);")
    operations += [statement(op) for op in case.inverse(indices)]
    text = imports + unitary("ideal_joint", spec) + "\n" + unitary("complete_joint", operations) + "\n"
    if not simulate:
        lines = [f"let input = {initial};",
                 "let q = apply_contract(complete_joint, ideal_joint, input);"]
        return text + block(f"observe fn main() -> {ty}", lines + split + [readout])

    # Reuse the original Bell preparation and decoder, bypassing contract
    # extraction so the simulator has to run the actual physical gates.
    result, body = observer.split(" {\n", 1)
    lines = [s.strip() for s in body.strip().splitlines()[:-1]]
    site = lines.index("let output = apply_contract(mark, expected_map, input);")
    setup = ["let joint = join(input, init0());"]
    if case.scratch == 2:
        setup.append("let joint = join(joint, init0());")
    setup.append("let joint = complete_joint(joint);")
    if case.scratch == 2:
        setup.append("let (joint, b) = split(joint);")
    setup.append("let (output, a) = split(joint);")
    lines[site:site+1] = setup
    for bit in "ab"[:case.scratch]:
        result = f"({result}, Bit)"
        lines[-1] = f"({lines[-1]}, measure_z({bit}))"
    return text + block(f"observe fn main() -> {result}", lines)
