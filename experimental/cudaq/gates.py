"""Exact gate expansion for the supported finite QIRF2 fragment."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0


def phase(axis, exponent):
    # Eighth-turn coefficients. Never quotient scalar phase inside a contract.
    return [(gate, axis) for bit, gate in ((4, "z"), (2, "s"), (1, "t"))
            if exponent % 8 & bit]


def inverse(gates):
    for gate in reversed(gates):
        if gate[0] == "scalar":
            yield ("scalar", -gate[1] % 8)
        elif gate[0] in ("s", "t", "cs", "ct"):
            # S and T have orders 4 and 8, including under coherent control.
            yield from [gate] * (3 if gate[0].endswith("s") else 7)
        else:
            yield gate


def controlled(gates, axis, positive):
    if not positive:
        yield ("x", axis)
    for name, *args in gates:
        if name == "scalar":
            yield from phase(axis, args[0])
        elif name in ("h", "x", "z", "s", "t", "cx"):
            yield ("c" + name, axis, *args)
        else:
            raise ValueError(f"unsupported control of {name}")
    if not positive:
        yield ("x", axis)


def diagonal(axes, phases):
    """Expand a diagonal phase table in Boolean monomials modulo eight."""
    coefficients = list(phases)
    for i in range(len(axes)):
        for mask in range(len(coefficients)):
            if mask & (1 << i):
                coefficients[mask] = (coefficients[mask] - coefficients[mask ^ (1 << i)]) % 8
    if coefficients[0]:
        yield ("scalar", coefficients[0])
    for mask, exponent in enumerate(coefficients[1:], 1):
        if not exponent:
            continue
        *controls, target = [a for i, a in enumerate(axes) if mask >> i & 1]
        gates = phase(target, exponent)
        for control in controls:
            gates = list(controlled(gates, control, True))
        yield from gates


def basis(axes, inputs, table):
    """Synthesize constant preparation, affine fanout and small permutations."""
    if not inputs:
        return [("x", bit) for i, bit in enumerate(axes) if table[0] >> i & 1]
    if inputs == 1 and table[0] & 1 != table[1] & 1:
        operations = [("cx", axes[0], bit) for i, bit in enumerate(axes[1:], 1)
                      if (table[0] ^ table[1]) >> i & 1]
        return operations + basis(axes, 0, table)
    if len(axes) == inputs:
        if table == list(range(1 << inputs)):
            return []
        # Infer a candidate permutation of wires, then verify every table row.
        columns = [table[1 << i] for i in range(inputs)]
        if (sorted(columns) == [1 << i for i in range(inputs)]
                and all(row == sum(col for i, col in enumerate(columns) if k >> i & 1)
                        for k, row in enumerate(table))):
            return list(reorder(axes, [axes[col.bit_length() - 1] for col in columns]))
        if inputs in (2, 3):
            for i, target in enumerate(axes):
                controls = [bit for bit in axes if bit != target]
                mask = ((1 << inputs) - 1) ^ (1 << i)
                if all(out == (k ^ (1 << i) if k & mask == mask else k)
                       for k, out in enumerate(table)):
                    return [("c" * len(controls) + "x", *controls, target)]
    raise ValueError(f"unsupported basis table {inputs} -> {len(axes)}")


def reorder(current, desired):
    """Move logical qubits to the requested slots by physical swaps."""
    positions = list(current)
    for i, dest in enumerate(desired):
        src = positions[i]
        if src != dest:
            yield ("swap", src, dest)
            if dest in positions:
                positions[positions.index(dest)] = src
            positions[i] = dest


def structural(q, op):
    tag = op["tag"]
    if tag == "join":
        q[op["output"]] = q.pop(op["left"]) + q.pop(op["right"])
    elif tag == "split":
        reg = q.pop(op["input"])
        cut = op["left_bits"]
        q[op["left"]], q[op["right"]] = reg[:cut], reg[cut:]
    elif tag == "pack_unit":
        q[op["output"]] = ()
    elif tag == "unpack_unit":
        if q.pop(op["input"]):
            raise ValueError("nonempty unit")
    else:
        return False
    return True


def unitary(doc, q, op):
    tag = op["tag"]
    if structural(q, op):
        return []
    if tag in ("cnot", "toffoli"):
        fields = ["control", "target"] if tag == "cnot" else ["control_a", "control_b", "target"]
        axes = []
        for field in fields:
            reg = q.pop(op[field])
            q[op[field + "_out"]] = reg
            axes.extend(reg)
        return [("cx" if tag == "cnot" else "ccx", *axes)]
    if tag == "certified_compute":
        # Native checking established the logical circuit for this workspace.
        reg = q.pop(op["source"])
        q[op["source_out"]] = reg
        return circuit(doc, reg, op["logical_steps"])
    if tag == "compute_use_uncompute" and not op["targets"]:
        reg = q.pop(op["source"])
        q[op["source_out"]] = reg
        phases = [0] * len(op["function"])
        for use in op["use_ops"]:
            if use["tag"] != "protected_gate" or use["gate"] not in ("z", "t"):
                raise ValueError("unsupported computed operation")
            bit = use["bit"]
            for i, value in enumerate(op["function"]):
                word = i if bit["region"] == "source" else value
                if word >> bit["index"] & 1:
                    phases[i] = (phases[i] + (4 if use["gate"] == "z" else 1)) % 8
        return list(diagonal(reg, phases))
    if tag not in ("apply_unitary", "gate", "lift_basis"):
        raise ValueError(f"unsupported operation {tag}")
    reg = q.pop(op["input"])
    q[op["output"]] = reg
    if tag == "gate":
        return [(op["gate"], *reg)]
    if tag == "lift_basis":
        if len(op["output_wires"]) != len(reg):
            raise ValueError("contract uses a growing basis lift")
        return basis(reg, len(reg), op["table"])
    return circuit(doc, reg, op["steps"])


def circuit(doc, reg, steps):
    gates = []
    for step in steps:
        action = step["action"]
        if action["tag"] == "hadamard":
            body = [("h", reg[action["target"]])]
        else:
            axes = tuple(reg[i] for i in action["indices"])
            if action["tag"] == "contract":
                body = contract(doc, action["evidence"], axes)
                if action["adjoint"]:
                    body = list(inverse(body))
            elif action["tag"] == "monomial":
                body = list(diagonal(axes, action["phases"]))
                body.extend(basis(axes, len(axes), action["permutation"]))
            else:
                raise ValueError(f"unsupported action {action['tag']}")
        for control in step["controls"]:
            body = list(controlled(body, reg[control["index"]], control["when_one"]))
        gates.extend(body)
    return gates


def contract(doc, index, axes):
    # Resolve the actual implementation, never a source or declaration name.
    program = doc["programs"][doc["evidence"][index]["implementation"]]
    if program["declared_effect"] != "unitary" or program["classical_inputs"]:
        raise ValueError("unsupported contract interface")
    q = {}
    offset = 0
    for port in program["quantum_inputs"]:
        end = offset + len(port["wires"])
        q[port["token"]] = axes[offset:end]
        offset = end
    if offset != len(axes):
        raise ValueError("contract input width mismatch")
    gates = []
    for i, op in enumerate(program["operations"]):
        try:
            gates.extend(unitary(doc, q, op))
        except ValueError as e:
            raise ValueError(f"evidence[{index}].operations[{i}]: {e}") from e
    actual = tuple(a for token in program["quantum_outputs"] for a in q[token])
    if sorted(actual) != sorted(axes):
        raise ValueError("contract output axes changed")
    gates.extend(reorder(actual, axes))
    # std::gate::x uses H Z H. Simplify the exact body before adding controls.
    if len(axes) == 1 and gates == [(g, axes[0]) for g in ("h", "z", "h")]:
        return [("x", axes[0])]
    return gates
