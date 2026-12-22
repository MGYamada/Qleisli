"""Small source circuits and an independent column-by-column exact reference."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
from pathlib import Path

SOURCE = Path("tests/fixtures/authoring_sessions/analysis-v035/survey/source")

# Written out from the source in matrix order, one word per input axis.
# These expectations never enter the model prompt or proof construction.
WIRES = {
    "idle": ("",), "phase": ("Z",), "radical": ("H",),
    "conjugate": ("HXH",), "skew": ("HXHZ",), "minus_z": ("XZX",),
    "minus_i": ("ZXZX",), "cycle": ("ZXZX"*2,),
    "uncompute": ("XHZZHX",), "residual": ("XHZHX",),
    "idle_pair": ("", ""), "low": ("Z", ""), "high": ("", "Z"),
    "uneven": ("H", "XZ"), "signs": ("ZXZX", "ZXZX"),
    "one_sign": ("ZXZX", ""), "cross": ("HXHZ", "ZHXH"),
    "back": ("HH", "ZZ"), "turned_phase": ("HH", "ZZZ"),
    "many": ("HXHZ"*48,), "long_phase": ("ZXZX"*33,),
    "round_trip": ("XHZ"*24+"ZHX"*24,),
}


def claim(name):
    return "Z" if name in ("phase", "conjugate", "minus_z") else "I"


def reference(wires):
    """Propagate basis vectors without using QDB's per-wire matrix products."""
    size = 1 << len(wires)
    columns = []
    exponent = sum(w.count("H") for w in wires)
    for column in range(size):
        state = [int(i == column) for i in range(size)]
        for axis, word in enumerate(wires):
            bit = 1 << axis
            for gate in reversed(word):
                if gate == "I":
                    continue
                for low in range(size):
                    if low & bit:
                        continue
                    high = low | bit
                    a, b = state[low], state[high]
                    if gate == "H":
                        state[low], state[high] = a+b, a-b
                    elif gate == "Z":
                        state[high] = -b
                    elif gate == "X":
                        state[low], state[high] = b, a
                    else:
                        raise ValueError("unknown gate")
        columns.append(state)
    entries = tuple(value for row in zip(*columns, strict=True) for value in row)
    while exponent >= 2 and all(n % 2 == 0 for n in entries):
        entries = tuple(n // 2 for n in entries)
        exponent -= 2
    return entries, exponent


def check(name, result):
    """Check the bound word, the requested target and any reported witness."""
    goal = result["obligation"]
    wires = WIRES[name]
    rows = goal["matrix_product"]
    if (goal["width"] != len(wires) or goal["axis_order"] != "low_first"
            or goal["subject"]["entry"] != "main::"+name or goal["claim"] != claim(name)
            or goal["phase"] != "exact" or goal["assumptions"]):
        raise ValueError(f"{name}: different subject or goal")
    actual = tuple("".join(wire) for wire in zip(*rows, strict=True))
    entries, exponent = reference(wires)
    if reference(actual) != (entries, exponent):
        raise ValueError(f"{name}: matrix differs from source reference")
    expected, _ = reference([claim(name)]*len(wires))
    width = 1 << len(wires)
    for i, (a, b) in enumerate(zip(entries, expected, strict=True)):
        # Both sides are real. Compare sign and squared magnitude separately.
        if (a < 0) == (b < 0) and a*a == (b*b << exponent):
            continue
        witness = dict(row=i//width, column=i%width, expected=str(b),
                       actual=f"{a}/sqrt(2)^{exponent}" if a and exponent else str(a))
        if result["status"] != "counterexample" or result.get("witness") != witness:
            raise ValueError(f"{name}: expected {witness}")
        return
    if "witness" in result or result["status"] == "counterexample":
        raise ValueError(f"{name}: spurious witness")
    if result["status"] == "proved" and result["reason"] != "kernel_checked":
        raise ValueError(f"{name}: missing proof check")
