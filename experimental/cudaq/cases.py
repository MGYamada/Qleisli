"""Inputs for end-to-end tests. Only the test driver handles Qleisli source."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import os
import subprocess

ROOT = Path(__file__).resolve().parents[2]
CLI = os.environ.get("QLEISLI_BIN", "qleisli")
EXAMPLES = {
    "bell", "feedback", "protocols", "bit_flip_code", "bernstein_vazirani",
    "grover", "phase_oracle", "phase_estimation", "iterative_phase_estimation",
    "operation_algorithms", "operation_contracts", "function_contracts", "semantic_contracts",
}
CASES = {
    "logic": """observe fn main() -> (Bit, Bit, Bit, Bit, Bit) {
    let a = measure_z(h(init0()));
    let b = measure_z(h(init0()));
    let r = if a { not b } else { b };
    (a, b, not a, a and b, r xor b)
}""",
    "toffoli": """use std::gate::x;
use std::gate::toffoli;
observe fn main() -> (Bit, Bit, Bit) {
    let ((a, b), c) = toffoli(x(init0()), x(init0()), init0());
    (measure_z(a), measure_z(b), measure_z(c))
}""",
    "discard": """use std::gate::cnot;
observe fn main() -> Bit {
    let (a, b) = cnot(h(init0()), init0());
    discard(a);
    measure_z(b)
}""",
    "hth": """use std::gate::t;
observe fn main() -> Bit { measure_z(h(t(h(init0())))) }""",
    "inverse": """use std::gate::t;
observe fn main() -> Bit { measure_z(h(adjoint(t)(t(h(init0()))))) }""",
    "reset": """use std::gate::cnot;
use std::gate::x;
use std::state::reset;
observe fn main() -> (Bit, Bit) {
    let (a, b) = cnot(h(init0()), init0());
    let a = reset(a);
    let flag = measure_z(b);
    let a = if flag { x(a) } else { a };
    (flag, measure_z(a))
}""",
    "conditional_reset": """use std::gate::cnot;
use std::state::reset;
observe fn main() -> (Bit, (Bit, Bit)) {
    let (a, r) = cnot(h(init0()), init0());
    let b = measure_z(h(init0()));
    let r = if b { reset(r) } else { r };
    (b, (measure_z(a), measure_z(r)))
}""",
    "reverse": """use std::gate::x;
observe fn main() -> (Bit, Bit, Bit) {
    let a = measure_z(x(init0()));
    let b = measure_z(init0());
    (b, a, b)
}""",
}


def product(fields):
    # Use a shallow product even when the output exceeds one tuple's arity.
    while len(fields) > 1:
        fields = [f"({', '.join(fields[i:i+32])})" if len(fields[i:i+32]) > 1
                  else fields[i] for i in range(0, len(fields), 32)]
    return fields[0]


def ghz(width):
    if width < 2:
        raise ValueError("GHZ width must be at least two")
    lines = [
        "isometry fn spread(q: Q<Bit>) -> Q<(Bit, Bit)> { basis q as b { (b, b) } }",
        f"observe fn main() -> {product(['Bit'] * width)} {{",
        "    let q0 = h(init0());",
    ]
    for i in range(1, width):
        lines.append(f"    let (q{i}, b{i}) = split(spread(q{i-1}));")
    outputs = [f"measure_z(q{width-1})"] + [f"measure_z(b{i})" for i in range(1, width)]
    return "\n".join([*lines, "    " + product(outputs), "}"])


def project(directory, name, source=None):
    if name in EXAMPLES:
        return ROOT / "examples" / name
    folder = Path(directory) / name
    folder.mkdir()
    (folder / "Qlirgo.toml").write_text('schema-version = 2\n\n[qrate]\nedition = "2026"\n')
    body = CASES[name] if source is None else source
    (folder / "main.qli").write_text("use std::state::init0;\n" + body + "\n")
    return folder


def emit(directory, name, source=None):
    path = Path(directory) / (name + ".qirf")
    root = project(directory, name, source)
    subprocess.run([CLI, "emit-ir", root, f"--output={path}"], check=True,
                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
    return path


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="Generate a GHZ test project and run emit-ir")
    parser.add_argument("--ghz", type=int, required=True, metavar="WIDTH")
    parser.add_argument("directory", type=Path, help="new output directory")
    args = parser.parse_args()
    args.directory.mkdir()
    try:
        print(emit(args.directory, f"ghz{args.ghz}", ghz(args.ghz)))
    except subprocess.CalledProcessError as exc:
        parser.error(exc.stderr.decode(errors="replace"))
