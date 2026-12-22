"""Lower freshly checked, closed observation programs to a numeric instruction tape."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
from dataclasses import dataclass, field
import json
import os
import shutil
import subprocess

from gates import basis, reorder, unitary


def read_artifact(path):
    with path.open("rb") as stream:
        data = stream.read((16 << 20) + 1)
    executable = os.environ.get("QLEISLI_BIN") or shutil.which("qleisli")
    if not executable:
        raise ValueError("set QLEISLI_BIN or put qleisli on PATH")
    # Both consumers use the same bytes, even if the path changes later.
    if len(data) > 16 << 20:
        raise ValueError("input exceeds the QIRF transport limit")
    result = subprocess.run(
        [executable, "interop", "check", "-", "--input=qirf", "--edition=2026",
         "--format=json"], input=data, capture_output=True, timeout=120)
    if result.returncode:
        message = (result.stderr or result.stdout).decode(errors="replace")
        raise ValueError(f"native QIRF check failed: {message[:1000]}")
    report = json.loads(result.stdout)
    if (report.get("format") != "qleisli.result" or report.get("version") != 1
            or report.get("command") != "interop check" or report.get("outcome") != "ok"
            or report.get("diagnostics") != [] or not report.get("result", {}).get("checker_path")):
        raise ValueError("unexpected response from qleisli interop check")
    doc = json.loads(data)
    if (doc["format"], doc["version"], doc["profile"]) != (
            "qleisli.finite-ir", 2, "finite-meaning-v1"):
        raise ValueError("expected finite QIRF2 from qleisli emit-ir")
    return doc


@dataclass
class State:
    quantum: dict = field(default_factory=dict)
    classical: dict = field(default_factory=dict)
    free: list = field(default_factory=list)
    width: int = 0

    def fork(self):
        return State(self.quantum.copy(), self.classical.copy(), self.free.copy(), self.width)


@dataclass
class Tape:
    target: str
    instructions: list = field(default_factory=list)
    slots: int = 2  # permanent false and true
    width: int = 0
    outputs: list = field(default_factory=list)

    def slot(self):
        self.slots += 1
        return self.slots - 1

    def add(self, guard, op, *args):
        if op == "scalar":
            # Only at the root, after expanding every coherent control.
            return
        if self.target == "stim" and op in ("t", "ccx", "ch", "cs", "ct"):
            raise ValueError(f"stim cannot execute {op}")
        self.instructions.append((op, *args, *(0,) * (3 - len(args)), guard))

    def allocate(self, state, guard):
        if state.free:
            axis = state.free.pop()
            self.add(guard, "reset", axis)
            return axis
        state.width += 1
        return state.width - 1

    def branch(self, doc, state, op, guard):
        flag = state.classical[op["condition"]]
        yes, no, neg = self.slot(), self.slot(), self.slot()
        self.add(guard, "xor", flag, 1, neg)
        self.add(guard, "and", flag, guard, yes)
        self.add(guard, "and", neg, guard, no)
        phis = [(p, self.slot()) for p in op["classical_phis"]]
        arms = []
        for side, enabled in (("then", yes), ("else", no)):
            arm = state.fork()
            self.block(doc, arm, op[side + "_ops"], enabled)
            remapped = {p["output"]: arm.quantum.pop(p[side + "_token"])
                        for p in op["quantum_phis"]}
            arm.quantum.update(remapped)
            for p, destination in phis:
                self.add(enabled, "copy", arm.classical[p[side + "_id"]], destination)
            arms.append(arm)
        left, right = arms
        if left.quantum.keys() != right.quantum.keys():
            raise ValueError("branch output owners do not match")
        # Preserve the left layout at the join, including fresh reset outputs.
        order = sorted(left.quantum)
        desired = [a for token in order for a in left.quantum[token]]
        current = [a for token in order for a in right.quantum[token]]
        for gate in reorder(current, desired):
            self.add(no, *gate)
        state.quantum = left.quantum
        state.width = max(left.width, right.width)
        state.free = sorted(set(range(state.width)) - set(desired), reverse=True)
        for p, slot in phis:
            state.classical[p["output"]] = slot

    def block(self, doc, state, operations, guard=1):
        q, bits = state.quantum, state.classical
        for index, op in enumerate(operations):
            tag = op["tag"]
            out = op.get("output")
            try:
                if tag == "init0":
                    q[out] = (self.allocate(state, guard),)
                elif tag == "lift_basis":
                    old = q.pop(op["input"])
                    extra = len(op["output_wires"]) - len(old)
                    axes = old + tuple(self.allocate(state, guard) for _ in range(extra))
                    q[out] = axes
                    for gate in basis(axes, len(old), op["table"]):
                        self.add(guard, *gate)
                elif tag == "measure_z":
                    axis, = q.pop(op["input"])
                    bits[out] = self.slot()
                    self.add(guard, "measure", axis, bits[out])
                    state.free.append(axis)
                elif tag == "discard":
                    # An ignored axis is traced out. Reset only before reuse.
                    state.free.extend(q.pop(op["input"]))
                elif tag == "reset":
                    q[out] = q.pop(op["input"])
                    self.add(guard, "reset", *q[out])
                elif tag == "classical_const":
                    bits[out] = int(op["value"])
                elif tag == "classical_not":
                    bits[out] = self.slot()
                    self.add(guard, "xor", bits[op["input"]], 1, bits[out])
                elif tag in ("classical_and", "classical_xor"):
                    bits[out] = self.slot()
                    self.add(guard, tag.split("_")[1], bits[op["left"]],
                             bits[op["right"]], bits[out])
                elif tag == "classical_branch":
                    self.branch(doc, state, op, guard)
                    q = state.quantum
                else:
                    for gate in unitary(doc, q, op):
                        self.add(guard, *gate)
            except (ValueError, KeyError, IndexError) as exc:
                raise ValueError(f"operations[{index}] {tag}: {exc}") from exc

    def terminal(self):
        """Return the fixed Clifford prefix and public axis order, if available."""
        measured = {}
        prefix = []
        for command in self.instructions:
            op, a, b, _, guard = command
            if guard != 1:
                return None
            if op == "measure":
                measured[b] = a
            elif not measured and op in ("h", "cx", "x", "z", "s", "swap", "cz"):
                prefix.append(command)
            else:
                return None
        if not measured or not all(slot in measured for slot in self.outputs):
            return None
        return prefix, [measured[slot] for slot in self.outputs]


def lower(doc, target):
    root = doc["programs"][doc["root"]]
    if root["quantum_inputs"] or root["classical_inputs"] or root["quantum_outputs"]:
        raise ValueError("expected a closed program with only classical results")
    state = State()
    tape = Tape(target)
    tape.block(doc, state, root["operations"])
    if state.quantum:
        raise ValueError("unconsumed quantum outputs")
    tape.width = state.width
    tape.outputs = [state.classical[i] for i in root["classical_outputs"]]
    return tape
