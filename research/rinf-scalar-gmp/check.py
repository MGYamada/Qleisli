"""Compare the Rust and Lean pilots with an exact rational reference.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import random
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
HEADER = b"rinfty-sparse-v1\n1\n"
MAX_EXPONENT = 1_000_000
MAX_WIRE_BYTES = 256 * 1024
LEAN_MEASUREMENT_TIMEOUT_SECONDS = 120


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


def run(path, args, data=None, *, error=None, timeout=15):
    result = subprocess.run([str(path), *args], input=data, capture_output=True, timeout=timeout)
    if error is None:
        if result.returncode or result.stderr:
            raise RuntimeError(f"{path.name} {args[0]} failed: {result.stderr.decode(errors='replace')}")
        return result.stdout
    if result.returncode != 1 or result.stdout or result.stderr.strip() != error:
        raise RuntimeError(f"{path.name} {args[0]}: expected {error!r}, observed {result.returncode} {result.stderr!r}")


def require_equal(actual, expected, label):
    if actual != expected:
        raise RuntimeError(f"{label}: expected {expected!r}, observed {actual!r}")


def phase(numerator, exponent):
    return Fraction(numerator, 1 << exponent)


def sparse_wire(terms):
    rows = [(key, coefficient) for key, coefficient in sorted(terms.items()) if coefficient]
    wire = f"rinfty-sparse-v1\n{len(rows)}\n"
    for key, coefficient in rows:
        exponent = key.denominator.bit_length() - 1
        scale = coefficient.denominator.bit_length() - 1
        wire += f"{key.numerator} {exponent} {coefficient.numerator} {scale}\n"
    return wire.encode()


def accumulated(terms):
    """Reduce modulo a half turn, retaining the sign of each original term."""
    result = {}
    for key, coefficient in terms:
        turns, remainder = divmod(key, Fraction(1, 2))
        if turns % 2:
            coefficient = -coefficient
        result[remainder] = result.get(remainder, 0) + coefficient
    return result


def check_sparse(rust, lean, wire_file):
    left_path = wire_file.with_name("left.wire")
    right_path = wire_file.with_name("right.wire")

    def run_pair(operation, left, right, expected_bytes=None, *, capacity=False):
        left_path.write_bytes(left)
        right_path.write_bytes(right)
        args = [operation, str(left_path), str(right_path)]
        if capacity:
            run(rust, args, error=b"Capacity")
            run(lean, args, error=b"PhasePilot.Error.capacity")
        else:
            require_equal(run(rust, args), expected_bytes, f"Rust {operation}")
            require_equal(run(lean, args), expected_bytes, f"Lean {operation}")

    fixtures = ROOT / "tests/fixtures/rinf_scalar"
    paths = sorted(fixtures.glob("*.wire"))
    for fixture in paths:
        data = fixture.read_bytes()
        wire_file.write_bytes(data)
        require_equal(run(rust, ["round-trip"], data), data, f"Rust {fixture.name}")
        require_equal(run(lean, ["round-trip", str(wire_file)]), data, f"Lean {fixture.name}")

    for operation, first, second, output in [
        ("add", "left", "right", "sum"),
        ("multiply", "product-left", "product-right", "product"),
    ]:
        run_pair(operation, *(fixtures.joinpath(name + ".wire").read_bytes()
                               for name in (first, second, output)))
    source = (fixtures / "conjugation-input.wire").read_bytes()
    wanted = (fixtures / "conjugation-output.wire").read_bytes()
    wire_file.write_bytes(source)
    require_equal(run(rust, ["conjugate"], source), wanted, "historical Rust conjugation")
    require_equal(run(lean, ["conjugate", str(wire_file)]), wanted, "historical Lean conjugation")

    mixed = [
        phase(0, 0), phase(1, 2048), phase(1, 129), phase(5, 12),
        phase(2**64 - 1, 66), phase(2**64 + 1, 66), phase(2**64 + 3, 66),
        phase(2**63 + 1, 65), phase(2**130 + 1, 135), phase(2**2047 - 1, 2048),
    ]
    examples = [
        ({mixed[5]: Fraction(1)}, {mixed[6]: Fraction(1)}),  # demotion and half-turn sign
        ({mixed[3]: Fraction(1)}, {mixed[1]: Fraction(1)}),  # large alignment of two words
        ({key: Fraction(1) for key in mixed}, {key: Fraction(-1) for key in mixed}),
        ({}, {mixed[-1]: Fraction(3, 8)}),
    ]
    choices = random.Random(823)
    for _ in range(20):
        examples.append(tuple({
            key: Fraction(choices.choice([-3, -1, 1, 3]), 2 ** choices.randrange(4))
            for key in choices.sample(mixed, choices.randrange(1, 7))
        } for _ in range(2)))

    for left, right in examples:
        left_wire, right_wire = sparse_wire(left), sparse_wire(right)
        run_pair("add", left_wire, right_wire, sparse_wire(accumulated([
            *left.items(), *right.items(),
        ])))
        run_pair("multiply", left_wire, right_wire, sparse_wire(accumulated(
            (a + b, c * d) for a, c in left.items() for b, d in right.items()
        )))
        negative = sparse_wire(accumulated((-key, c) for key, c in left.items()))
        wire_file.write_bytes(left_wire)
        require_equal(run(rust, ["conjugate"], left_wire), negative, "mixed Rust conjugation")
        require_equal(run(lean, ["conjugate", str(wire_file)]), negative, "mixed Lean conjugation")
        wire_file.write_bytes(negative)
        require_equal(run(lean, ["conjugate", str(wire_file)]), left_wire, "Rust to Lean conjugation")
        require_equal(run(rust, ["conjugate"], negative), left_wire, "Lean to Rust conjugation")

    coefficient_limit = sparse_wire({Fraction(0): Fraction(2**63 - 1)})
    one = sparse_wire({Fraction(0): Fraction(1)})
    run_pair("add", coefficient_limit, one, capacity=True)
    dense = sparse_wire({phase(2 * n + 1, 15): Fraction(1) for n in range(1001)})
    run_pair("multiply", dense, dense, capacity=True)
    wide_products = sparse_wire({phase(2 * n + 1, 10): Fraction(1) for n in range(40)})
    fine = sparse_wire({phase(1, MAX_EXPONENT): Fraction(1)})
    run_pair("multiply", wide_products, fine, capacity=True)
    reflections = sparse_wire({phase(2 * n + 1, MAX_EXPONENT): Fraction(1) for n in range(40)})
    wire_file.write_bytes(reflections)
    run(rust, ["conjugate"], reflections, error=b"Capacity")
    run(lean, ["conjugate", str(wire_file)], error=b"PhasePilot.Error.capacity")

    for body in [
        b"2\n18446744073709551617 66 1 0\n18446744073709551617 66 -1 0\n",
        b"2\n9223372036854775809 65 1 0\n18446744073709551617 66 1 0\n",
        b"1\n18446744073709551617 66 2 1\n",  # noncanonical coefficient
        b"1\n18446744073709551617 66 0 0\n",
        b"0\n1 66 1 0\n",
    ]:
        data = b"rinfty-sparse-v1\n" + body
        wire_file.write_bytes(data)
        run(rust, ["round-trip"], data, error=b"InvalidWire")
        run(lean, ["round-trip", str(wire_file)], error=b"PhasePilot.Error.invalidWire")
    print(f"Verified {len(paths)} historical wires and {len(examples)} sparse pairs with exact arithmetic and typed refusals.")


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
    check_sparse(rust, lean, wire_file)


BENCHMARK_ROW = re.compile(
    r"([a-z0-9/-]+) [0-9]+ ns/op; ([0-9]+) owned GMP integers; "
    r"([0-9]+) comparison temporaries; ([0-9]+) output bytes; ([0-9a-f]{64}) sha256"
)


def workload_outputs(left, right):
    return {
        "add": sparse_wire(accumulated([*left.items(), *right.items()])),
        "multiply": sparse_wire(accumulated(
            (a + b, c * d) for a, c in left.items() for b, d in right.items()
        )),
        "codec": sparse_wire(left),
    }


def benchmark_rows(data, expected, rounds):
    header, *lines = data.decode("ascii").splitlines()
    require_equal(header, f"{rounds} repetitions per workload", "benchmark repetitions")
    rows = {}
    for line in lines:
        match = BENCHMARK_ROW.fullmatch(line)
        if match is None:
            raise RuntimeError(f"invalid benchmark row: {line!r}")
        label, owners, temporaries, size, digest = match.groups()
        if label in rows or label not in expected:
            raise RuntimeError(f"unexpected benchmark workload: {label}")
        wire = expected[label]
        require_equal((int(size), digest), (len(wire), sha256(wire).hexdigest()),
                      f"{label} canonical output")
        rows[label] = (int(owners), int(temporaries))
    require_equal(set(rows), set(expected), "benchmark workloads")
    return rows


def heap_benchmark(path, args, rows, expected, rounds):
    result = subprocess.run([str(path), *args], capture_output=True, timeout=15, check=True)
    measured_rows = benchmark_rows(result.stdout, expected, rounds)
    require_equal(measured_rows, rows, "GMP object counts with heap instrumentation")
    counters = result.stderr.decode("ascii").splitlines()
    require_equal(len(counters), len(measured_rows), "GMP heap measurements")
    for label, line in zip(measured_rows, counters, strict=True):
        tag, *raw = line.split()
        if tag != "gmp-heap" or len(raw) != 6 or any(not item.isdecimal() for item in raw):
            raise RuntimeError(f"invalid GMP measurement for {label}: {line!r}")
        allocated, reallocated, freed, requested, before, after = map(int, raw)
        require_equal((allocated, before), (freed, after), f"{label} heap balance")
        totals = (allocated, reallocated, requested)
        if label.startswith("small/"):
            require_equal(totals, (0, 0, 0), f"{label} GMP heap requests")
        require_equal(tuple(value % rounds for value in totals), (0, 0, 0), f"{label} heap totals")
        allocations, reallocations, requested_bytes = (value // rounds for value in totals)
        print(f"{label} heap/op {allocations} allocate, {reallocations} reallocate, "
              f"{requested_bytes} requested bytes")


def benchmark(rust_benchmark, lean, scratch, rounds, *, heap=None):
    left = {
        phase(0, 0): Fraction(1),
        phase(1, 2048): Fraction(1, 2),
        phase(18446744073709551617, 66): Fraction(1),
        phase(2**2047 - 1, 2048): Fraction(3, 4),
    }
    right = {
        phase(1, 9): Fraction(-1, 2),
        phase(2**64 - 1, 66): Fraction(1),
        phase(18446744073709551617, 66): Fraction(-1),
        phase(2**63 + 1, 65): Fraction(1, 8),
    }
    paths = [scratch / "benchmark-left.wire", scratch / "benchmark-right.wire"]
    for path, value in zip(paths, (left, right), strict=True):
        path.write_bytes(sparse_wire(value))
    def small_terms(start, stop):
        return {phase(2 * i + 1, 8): Fraction(-1 if i % 3 == 0 else 1, 2 ** (i % 4))
                for i in range(start, stop)}

    small = workload_outputs(small_terms(0, 24), small_terms(16, 40))
    mixed = workload_outputs(left, right)
    outputs = {f"small/{name}/{backend}": wire for name, wire in small.items()
               for backend in ("word", "hybrid")}
    outputs.update({f"mixed/{name}/hybrid": wire for name, wire in mixed.items()})
    outputs.update({f"{exponent}/conjugate/hybrid": expected(-1, exponent) for exponent in (66, 2048)})
    args = [*map(str, paths), str(rounds)]
    report = run(rust_benchmark, args)
    rows = benchmark_rows(report, outputs, rounds)
    print(report.decode(), end="")
    if heap is not None:
        heap_benchmark(heap, args, rows, outputs, rounds)

    def lean_measure(label, operation, selected_left, wire):
        reference_args = {
            "codec": ["round-trip", str(selected_left)],
            "conjugate": ["conjugate", str(selected_left)],
        }.get(operation, [operation, str(selected_left), str(paths[1])])
        require_equal(run(lean, reference_args), wire, f"Lean {label} canonical output")
        data = run(lean, ["measure", operation, str(selected_left), str(paths[1]), str(rounds)],
                   timeout=LEAN_MEASUREMENT_TIMEOUT_SECONDS)
        nanos, total_bytes = map(int, data.split())
        require_equal(total_bytes, len(wire) * rounds, f"Lean {label} byte count")
        print(f"{label}/lean {nanos} ns/op; {len(wire)} output bytes")

    for name, wire in mixed.items():
        lean_measure(f"mixed/{name}", name, paths[0], wire)
    conjugate = scratch / "benchmark-conjugate.wire"
    for exponent in (66, 2048):
        conjugate.write_bytes(expected(1, exponent))
        label = f"{exponent}/conjugate"
        lean_measure(label, "conjugate", conjugate, outputs[f"{label}/hybrid"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust", required=True, type=Path)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--benchmark", type=Path)
    parser.add_argument("--heap-benchmark", type=Path, help="benchmark built with the isolated GMP heap patch")
    parser.add_argument("--repetitions", type=int, default=1000)
    args = parser.parse_args()
    if args.heap_benchmark is not None and args.benchmark is None:
        parser.error("--heap-benchmark requires --benchmark")
    with tempfile.TemporaryDirectory(prefix="qleisli-phase-pilot-") as tmp:
        check(args.rust.resolve(), args.lean.resolve(), Path(tmp) / "phase.wire")
        if args.benchmark is not None:
            if args.repetitions < 1:
                parser.error("--repetitions must be positive")
            heap = args.heap_benchmark.resolve() if args.heap_benchmark is not None else None
            benchmark(args.benchmark.resolve(), args.lean.resolve(), Path(tmp), args.repetitions, heap=heap)


if __name__ == "__main__":
    main()
