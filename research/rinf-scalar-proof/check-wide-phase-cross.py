"""Compare the compiled Lean and Rust/GMP phase tools against exact test coordinates.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random
import statistics
import subprocess
import sys
import time


def exact_phase(numerator, exponent):
    if numerator == 0:
        return Fraction(0), Fraction(1)
    magnitude = abs(numerator)
    cancelled = min(exponent, (magnitude & -magnitude).bit_length() - 1)
    exponent -= cancelled
    if exponent == 0:
        return Fraction(0), Fraction(1)
    quotient, remainder = divmod(numerator >> cancelled, 1 << (exponent - 1))
    return Fraction(remainder, 1 << exponent), Fraction(-1 if quotient % 2 else 1)


def wire(terms):
    rows = (f"{phase.numerator} {phase.denominator.bit_length() - 1} "
            f"{coefficient.numerator} {coefficient.denominator.bit_length() - 1}\n"
            for phase, coefficient in sorted(terms))
    return (f"rinfty-sparse-v1\n{len(terms)}\n" + "".join(rows)).encode("ascii")


def reflected_wire(terms):
    reflected = []
    for phase, coefficient in terms:
        key, sign = exact_phase(-phase.numerator, phase.denominator.bit_length() - 1)
        reflected.append((key, sign * coefficient))
    return wire(reflected)


def invoke(binary, arguments, source=None):
    return subprocess.run([binary, *arguments], input=source, capture_output=True, timeout=30)


def checked_call(binary, arguments, source=None):
    result = invoke(binary, arguments, source)
    if result.returncode != 0:
        raise RuntimeError(f"{binary.name} {arguments[0]} failed: {result.stderr[:240]!r}")
    return result.stdout


def require_exact(actual, expected, label):
    if actual != expected:
        raise RuntimeError(f"Unexpected result for {label}")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def compare(lean, rust, input_path, fixtures):
    def conjugate(lean_source, rust_source):
        input_path.write_bytes(lean_source)
        return (checked_call(lean, ["conjugate", str(input_path)]), checked_call(rust, ["conjugate"], rust_source))

    cancellation_bits = 200_000
    cancellation_case = (-(3 << cancellation_bits), cancellation_bits + 131)
    cases = [(0, 2**32 - 1), (-1, 0), (-1, 1), (1, 1), (3, 2), (-3, 5), (1, 66), (-1, 66),
             (2**64 - 1, 66), (2**64 + 1, 66), (-2**127, 127), (2**127 - 1, 128), (-(2**130 + 1), 133),
             ((2**129 + 1) << 257, 388), (2**2047 - 1, 2048), (1, 2048), (10**54 + 1, 182),
             (3 << 65_536, 65_665), cancellation_case]
    rng = random.Random(823)
    for bits in (7, 63, 64, 65, 127, 128, 129, 256, 512, 2048):
        for sign in (-1, 1):
            magnitude = (1 << (bits - 1)) | rng.getrandbits(bits - 1) | 1
            zeros = rng.randrange(75)
            cases.append((sign * (magnitude << zeros), bits + zeros + rng.randrange(4)))

    for index, (numerator, exponent) in enumerate(cases):
        args = ["construct", str(exponent), str(numerator)]
        lean_source = checked_call(lean, args)
        rust_source = checked_call(rust, args)
        terms = [exact_phase(numerator, exponent)]
        expected = wire(terms)
        require_exact((lean_source, rust_source), (expected, expected), f"construction {index}")
        lean_out, rust_out = conjugate(rust_source, lean_source)
        reflected = reflected_wire(terms)
        require_exact((lean_out, rust_out), (reflected, reflected), f"conjugation {index}")
        require_exact(conjugate(rust_out, lean_out), (expected, expected), f"double conjugation {index}")

    for fixture in fixtures:
        original = fixture.read_bytes()
        terms = []
        for row in original.decode("ascii").splitlines()[2:]:
            numerator, exponent, coefficient, scale = map(int, row.split(" "))
            terms.append((Fraction(numerator, 1 << exponent), Fraction(coefficient, 1 << scale)))
        expected = reflected_wire(terms)
        require_exact(conjugate(original, original), (expected, expected), fixture.name)
        require_exact(conjugate(expected, expected), (original, original), f"double {fixture.name}")

    terms = [(Fraction(0), Fraction(7)), (Fraction(1, 16), Fraction(5)),
             (Fraction(2**65 + 1, 2**67), Fraction(-3))]
    original, expected = wire(terms), reflected_wire(terms)
    require_exact(conjugate(original, original), (expected, expected), "mixed sparse conjugation")
    require_exact(conjugate(expected, expected), (original, original), "mixed sparse double conjugation")

    heavy = wire([(Fraction(2 * i + 1, 1 << 1_000_000), Fraction(1)) for i in range(40)])
    minimum = wire([(Fraction(1, 2**66), Fraction(-(2**63)))])
    too_long = wire([(Fraction(1, 1 << 1_000_000), Fraction(1))])
    refusals = [(["construct", "1000001", "1"], None, b"capacity"),
                (["construct", "66", "-0"], None, b"invalidwire"),
                (["construct", "66", "01"], None, b"invalidwire"),
                (["conjugate"], heavy, b"capacity"), (["conjugate"], minimum, b"capacity"),
                (["conjugate"], too_long, b"capacity")]
    for index, (args, source, kind) in enumerate(refusals):
        lean_args = args
        if source is not None:
            input_path.write_bytes(source)
            lean_args = [*args, str(input_path)]
        results = (invoke(lean, lean_args), invoke(rust, args, source))
        if not all(row.returncode == 1 and kind in row.stderr.lower() for row in results):
            raise RuntimeError(f"Unexpected error from comparison tools for refusal {index}")

    numerator, exponent = cancellation_case
    expected = wire([exact_phase(numerator, exponent)])
    benchmark = ["construct", str(exponent), str(numerator)]
    measurements = {}
    for name, binary in (("lean", lean), ("gmp_pilot", rust)):
        elapsed = []
        for _ in range(3):
            start = time.monotonic()
            require_exact(checked_call(binary, benchmark), expected, f"{name} benchmark")
            elapsed.append(time.monotonic() - start)
        measurements[name] = round(statistics.median(elapsed), 6)

    return {"signed_constructions": len(cases), "historical_sparse_conjugations": len(fixtures),
            "mixed_sparse_conjugations": 1, "typed_refusals": len(refusals), "cancellation_bits": cancellation_bits,
            "elapsed_medians_seconds": measurements, "binaries_sha256": {"lean": digest(lean), "gmp_pilot": digest(rust)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("gmp_pilot", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)
    fixtures = sorted((Path(__file__).resolve().parents[2] / "tests/fixtures/rinf_scalar").glob("*.wire"))
    if len(fixtures) < 14:
        raise RuntimeError("Missing the historical sparse wire fixtures")
    result = compare(args.lean.resolve(strict=True), args.gmp_pilot.resolve(strict=True), args.work / "cross.wire", fixtures)
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
