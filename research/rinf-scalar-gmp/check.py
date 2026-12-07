"""Exercise the same exact one-term phase bytes in the Rust and Lean pilots.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
HEADER = b"rinfty-sparse-v1\n1\n"
MAX_EXPONENT = 1_000_000
MAX_WIRE_BYTES = 256 * 1024


def expected(numerator, exponent, negative=False):
    while numerator and exponent and numerator % 2 == 0:
        numerator //= 2
        exponent -= 1
    remainder = 0
    if exponent and numerator:
        quotient, remainder = divmod(numerator, 1 << (exponent - 1))
        negative ^= bool(quotient % 2)
    coefficient = -1 if negative else 1
    return HEADER + f"{remainder} {exponent if remainder else 0} {coefficient} 0\n".encode()


def run(path, args, data=None, *, error=None):
    result = subprocess.run([str(path), *args], input=data, capture_output=True, timeout=15)
    if error is None:
        if result.returncode or result.stderr:
            raise RuntimeError(f"{path.name} {args[0]} failed: {result.stderr.decode(errors='replace')}")
        return result.stdout
    if result.returncode != 1 or result.stdout or result.stderr.strip() != error:
        raise RuntimeError(f"{path.name} {args[0]}: expected {error!r}, observed {result.returncode} {result.stderr!r}")


def require_equal(actual, expected, label):
    if actual != expected:
        raise RuntimeError(f"{label}: expected {expected!r}, observed {actual!r}")


def check(rust, lean, wire_file):
    def lean_wire(operation, wire, *, error=None):
        wire_file.write_bytes(wire)
        return run(lean, [operation, str(wire_file)], error=error)

    constructions = [
        (0, 0), (0, MAX_EXPONENT + 1), (12, 2), (-4, 3), (1, 2), (13, 5), (1, 66), (-1, 66),
        (2**64 - 1, 66), (2**64 + 1, 66), (-2**64 - 1, 66),
        (2**66 - 1, 66), (2**66 + 1, 66), (2**128 - 1, 128),
        (-(2**127), 128), (2**127 - 1, 128), (-(2**131 + 1), 134), (2**130, 195),
        (1, 2048), (-1, 2048), (-(2**230 + 5), 256), (2, MAX_EXPONENT + 1),
    ]
    for index, (n, e) in enumerate(constructions):
        args = ["construct", str(e), str(n)]
        value = expected(n, e)
        rust_wire, lean_bytes = run(rust, args), run(lean, args)
        require_equal(rust_wire, value, f"Rust construction {index}")
        require_equal(lean_bytes, value, f"Lean construction {index}")
        require_equal(lean_wire("round-trip", rust_wire), value, f"Rust to Lean {index}")
        require_equal(run(rust, ["round-trip"], lean_bytes), value, f"Lean to Rust {index}")
        # The last construction is a small key at the exponent limit. Its
        # reflection exceeds the wire limit and is checked as capacity below.
        if e <= 2048:
            reflected = expected(-n, e)
            rust_conjugate = run(rust, ["conjugate"], lean_bytes)
            lean_conjugate = lean_wire("conjugate", rust_wire)
            require_equal(rust_conjugate, reflected, f"Rust conjugate {index}")
            require_equal(lean_conjugate, reflected, f"Lean conjugate {index}")
            require_equal(run(rust, ["conjugate"], lean_conjugate), value, f"Lean to Rust double conjugate {index}")
            require_equal(lean_wire("conjugate", rust_conjugate), value, f"Rust to Lean double conjugate {index}")

    historical = (ROOT / "tests/fixtures/rinf_scalar/phase-negative.wire").read_bytes()
    require_equal(run(rust, ["round-trip"], historical), historical, "historical Rust bytes")
    require_equal(lean_wire("round-trip", historical), historical, "historical Lean bytes")

    for malformed in [b"01 3 1 0", b"0 3 1 0", b"4 4 1 0", b"5 3 -1 0", b"1 3 1 0 ", b"1 3 +1 0"]:
        wire = HEADER + malformed + b"\n"
        run(rust, ["round-trip"], wire, error=b"InvalidWire")
        lean_wire("round-trip", wire, error=b"PhasePilot.Error.invalidWire")
    excessive = [HEADER + b"1 1000001 1 0\n", b"0" * (MAX_WIRE_BYTES + 1)]
    for wire in excessive:
        run(rust, ["round-trip"], wire, error=b"Capacity")
        lean_wire("round-trip", wire, error=b"PhasePilot.Error.capacity")
    boundary = HEADER + b"1 1000000 1 0\n"
    run(rust, ["conjugate"], boundary, error=b"Capacity")
    lean_wire("conjugate", boundary, error=b"PhasePilot.Error.capacity")
    print(f"Verified {len(constructions)} constructions, two-way transport, historical bytes and typed refusals.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust", required=True, type=Path)
    parser.add_argument("--lean", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="qleisli-phase-pilot-") as tmp:
        check(args.rust.resolve(), args.lean.resolve(), Path(tmp) / "phase.wire")


if __name__ == "__main__":
    main()
