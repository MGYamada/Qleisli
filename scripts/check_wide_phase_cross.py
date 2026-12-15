#!/usr/bin/env python3
"""Compare the wide codec, exact rational arithmetic and the Lean checker on R∞ phases (#823).

The Rust side is `rinf-gmp/arithmetic/examples/wire_tool.rs`; the Lean side is a
built `qleisli-kernel`. For fixed and seeded coordinates:

- the codec's dyadic gates, adjoints, sums, differences, products and
  conjugates must equal the exact expectation computed here with fractions;
- the checker must accept each gate result as a phase computation (tag 3),
  refuse it with `format` when its sign is flipped or its coordinate lies
  outside [0, 2^exponent), and admit every result wire as an R∞ member (tag 1);
- the codec must decode each admitted wire back to the same bytes;
- capacity refusals must stay refusals.

The fixed cases' exact answers are also committed as goldens in the wire tool's
own request and answer lines, which the Julia BigInt reference replays
(`julia/test/test_rinf_scalar.jl`). `--write-goldens` regenerates them here from
fractions alone; the check refuses a golden file that differs.

This replaces the research cross check that PR 2 deleted with the research
phase tools.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random
import struct
import subprocess
import sys
import tomllib

from native_packet import envelope, parse_reply, verification_projection, verification_request

ROOT = Path(__file__).resolve().parents[1]
VERSION = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))["package"]["version"]
EDITION = "2026"
MODE = "--coefficient-check"
SEED = 823
HEADER = "rinfty-sparse-v1\n"
MAX_WIRE_BYTES = 256 * 1024
CAPACITY = "error capacity"
STREAM_FRAMES = 256
GOLDENS = "tests/fixtures/rinf_scalar/wide-goldens.txt"


class CrossError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise CrossError(message)


def exact_phase(numerator, exponent):
    """Reduce numerator / 2^exponent to its key in [0, 1/2) and the sign of the half-turn split."""
    if numerator == 0:
        return Fraction(0), Fraction(1)
    magnitude = abs(numerator)
    cancelled = min(exponent, (magnitude & -magnitude).bit_length() - 1)
    exponent -= cancelled
    if exponent == 0:
        return Fraction(0), Fraction(1)
    quotient, remainder = divmod(numerator >> cancelled, 1 << (exponent - 1))
    return Fraction(remainder, 1 << exponent), Fraction(-1 if quotient % 2 else 1)


def exponent_of(fraction):
    return fraction.denominator.bit_length() - 1


def wire(terms):
    ordered = sorted(terms)
    rows = (f"{phase.numerator} {exponent_of(phase)} {coefficient.numerator} {exponent_of(coefficient)}\n"
            for phase, coefficient in ordered)
    return (f"{HEADER}{len(ordered)}\n" + "".join(rows)).encode("ascii")


def rotation_wire(numerator, exponent, inverse):
    """The gate's wire, or the codec's capacity refusal when it exceeds the wire limit."""
    key, sign = exact_phase(-numerator if inverse else numerator, exponent)
    # A decimal has at least 0.301 digits per bit: refuse before converting a huge key.
    if key.numerator.bit_length() * 0.301 > MAX_WIRE_BYTES:
        return CAPACITY
    result = wire([(key, sign)])
    return result if len(result) <= MAX_WIRE_BYTES else CAPACITY


def conjugate_wire(terms):
    reflected = []
    for phase, coefficient in terms:
        key, sign = exact_phase(-phase.numerator, exponent_of(phase))
        reflected.append((key, sign * coefficient))
    return wire(reflected)


def product_wire(left, right):
    terms = {}
    for left_phase, left_coefficient in left:
        for right_phase, right_coefficient in right:
            combined = left_phase + right_phase
            key, sign = exact_phase(combined.numerator, exponent_of(combined))
            terms[key] = terms.get(key, Fraction(0)) + left_coefficient * right_coefficient * sign
    return wire((phase, coefficient) for phase, coefficient in terms.items() if coefficient)


def merge_wire(left, right, sign):
    terms = dict(left)
    for phase, coefficient in right:
        terms[phase] = terms.get(phase, Fraction(0)) + sign * coefficient
    return wire((phase, coefficient) for phase, coefficient in terms.items() if coefficient)


def mono(numerator, exponent, coefficient=1):
    return [(Fraction(numerator, 1 << exponent), Fraction(coefficient))]


def rotation_cases(count):
    fixed = [(1, 66), (1, 65), (2, 66), (2, 67), (3, 1069), (0, 5), (5, 0), (1, 1), (3, 2),
             (2**32 - 1, 66), (2**32 - 1, 128), (2**32 - 1, 129), (2**31, 1_000_000), (1, 1_000_000)]
    rng = random.Random(SEED)
    seeded = [(rng.randrange(2**32), rng.choice((rng.randrange(1, 70), rng.randrange(64, 200),
                                                  rng.randrange(1, 5000))))
              for _ in range(count)]
    return [(numerator, exponent, inverse) for numerator, exponent in fixed + seeded for inverse in (0, 1)]


def operation_cases(count):
    one = mono(0, 0)
    small = mono(1, 4)
    tiny = mono(1, 2048)
    near_half = mono(2**2047 - 1, 2048)
    wide = mono(2**66 + 3, 69)
    pairs = [([], wide), (one, wide), (small, tiny), (near_half, tiny), (near_half, wide),
             (mono(2**64 - 1, 65), mono(2**64 - 1, 128)), (mono(2**64 - 1, 66), mono(2**64 - 1, 130)),
             (mono(3, 3, -(2**62)), mono(3, 3, -2)), (one + tiny, mono(0, 0, -1) + tiny),
             (small + wide, one + mono(2**66 + 7, 69, -3))]
    rng = random.Random(SEED + 1)

    def random_terms(exponent):
        width = (1 << (exponent - 1)) // 3
        phases = [rng.randrange(i * width, (i + 1) * width) for i in range(3)]
        return [(Fraction(phase, 1 << exponent), Fraction(rng.choice((-5, -3, 1, 7)), 1 << rng.randrange(5)))
                for phase in phases]

    for index in range(count):
        exponent = (8, 65, 66, 129, 513)[index % 5]
        pairs.append((random_terms(exponent), random_terms(exponent)))
    cases = []
    for left, right in pairs:
        for a, b in ((left, right), (right, left)):
            cases.append((("mul", wire(a), wire(b)), product_wire(a, b)))
            cases.append((("add", wire(a), wire(b)), merge_wire(a, b, 1)))
            cases.append((("sub", wire(a), wire(b)), merge_wire(a, b, -1)))
        for terms in (left, right):
            cases.append((("conj", wire(terms)), conjugate_wire(terms)))
    return cases


def refusal_cases():
    heavy = [(Fraction(2 * i + 1, 1 << 1_000_000), Fraction(1)) for i in range(40)]
    many = [(Fraction(2 * i + 1, 1 << 13), Fraction(1)) for i in range(1001)]
    return [("rotation", "1", "1000001", "1"), ("mul", wire(mono(1, 2)), wire(heavy)),
            ("mul", wire(many), wire(many)), ("mul", wire(mono(3, 3, -(2**63))), wire(mono(3, 3)))]


def request_line(request):
    return " ".join(field.hex() if isinstance(field, bytes) else str(field) for field in request)


def golden_cases():
    """The fixed gate and operation cases that the codec accepts, with their exact wires."""
    rotations = [(("rotation", n, e, inverse), rotation_wire(n, e, inverse)) for n, e, inverse in rotation_cases(0)]
    return [(request, answer) for request, answer in rotations + operation_cases(0) if answer != CAPACITY]


def goldens_text():
    lines = ["# Exact answers to wire_tool requests for the fixed wide cases (#823): a request line, then",
             "# \"ok\" and the hexadecimal wire. Regenerate with scripts/check_wide_phase_cross.py --write-goldens."]
    for request, answer in golden_cases():
        lines += [request_line(request), "ok " + answer.hex()]
    return "\n".join(lines) + "\n"


def check_goldens(root=ROOT):
    path = root / GOLDENS
    require(path.read_text(encoding="ascii") == goldens_text(),
            f"{GOLDENS} differs from the exact answers; regenerate it with --write-goldens")
    return dict(path=GOLDENS, cases=len(golden_cases()), sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def run_tool(tool, requests):
    lines = [request_line(request) for request in requests]
    result = subprocess.run([str(tool)], input="\n".join(lines) + "\n", capture_output=True, text=True,
                            timeout=600)
    require(result.returncode == 0 and not result.stderr, f"wire tool failed: {result.stderr[:400]}")
    answers = result.stdout.splitlines()
    require(len(answers) == len(requests), "the wire tool answered a different number of requests")
    return [bytes.fromhex(answer[3:]) if answer.startswith("ok ") else answer for answer in answers]


def phase_packet(numerator, exponent, inverse, proposal):
    original = struct.pack("<BBII", 3, inverse, numerator, exponent) + proposal
    return verification_request(VERSION, MODE, envelope(EDITION, original))


def membership_packet(scalar):
    return verification_request(VERSION, MODE, envelope(EDITION, bytes([1]) + scalar))


def run_checker(checker, packets):
    """Send the requests through `--verify-request-stream` processes and split the replies."""
    replies = []
    # A stream carries at most 256 complete requests.
    for start in range(0, len(packets), STREAM_FRAMES):
        replies += run_stream(checker, packets[start:start + STREAM_FRAMES])
    return replies


def run_stream(checker, packets):
    frames = b"".join(struct.pack("<I", len(packet)) + packet for packet in packets)
    result = subprocess.run([str(checker), "--verify-request-stream"], input=frames, capture_output=True,
                            timeout=1800)
    require(result.returncode == 0 and not result.stderr, f"checker stream failed: {result.stderr[:400]!r}")
    replies, offset = [], 0
    for packet in packets:
        require(offset + 5 <= len(result.stdout), "the checker stream ended early")
        status, length = struct.unpack_from("<BI", result.stdout, offset)
        body = result.stdout[offset + 5:offset + 5 + length]
        offset += 5 + length
        reply = parse_reply(verification_projection(body, packet), edition=EDITION, product=VERSION,
                            mode=MODE, scope="inspection")
        replies.append((status, reply))
    require(offset == len(result.stdout), "the checker stream returned extra bytes")
    return replies


def check(tool, checker, *, rotations=200, operations=30):
    # The goldens are the fixed cases below, so the codec's answers bind them too.
    goldens = check_goldens()
    rotation = rotation_cases(rotations)
    operation = operation_cases(operations)
    refusal = refusal_cases()
    requests = [("rotation", n, e, inverse) for n, e, inverse in rotation]
    requests += [request for request, _ in operation] + refusal
    answers = run_tool(tool, requests)
    rotation_answers = answers[:len(rotation)]
    operation_answers = answers[len(rotation):len(rotation) + len(operation)]
    refusal_answers = answers[len(rotation) + len(operation):]

    mismatches = []
    for (n, e, inverse), actual in zip(rotation, rotation_answers):
        if actual != rotation_wire(n, e, inverse):
            mismatches.append(f"rotation {n} {e} {inverse}")
    for (request, expected), actual in zip(operation, operation_answers):
        if actual != expected:
            mismatches.append(f"{request[0]} #{operation.index((request, expected))}")
    require(not mismatches, "the codec differs from exact arithmetic: " + ", ".join(mismatches[:10]))
    require(refusal_answers == [CAPACITY] * len(refusal),
            f"capacity refusals changed: {refusal_answers}")

    packets, expected = [], []
    for (n, e, inverse), result in zip(rotation, rotation_answers):
        if result == CAPACITY:
            continue
        packets.append(phase_packet(n, e, inverse, result))
        if n >= 1 << e:
            # A gate coordinate lies in [0, 2^exponent): the checker refuses any other.
            expected.append((1, "error", ("format",)))
            continue
        expected.append((0, "coefficient-checked", ("R_infty", "phase-computation")))
        flipped = result.replace(b" 1 0\n", b" -1 0\n") if result.endswith(b" 1 0\n") \
            else result.replace(b" -1 0\n", b" 1 0\n")
        packets.append(phase_packet(n, e, inverse, flipped))
        expected.append((1, "error", ("format",)))
    members = sorted({answer for answer in (*rotation_answers, *operation_answers) if answer != CAPACITY})
    for scalar in members:
        packets.append(membership_packet(scalar))
        expected.append((0, "coefficient-checked", ("R_infty", "membership")))
    replies = run_checker(checker, packets)
    failures = [f"request {index}: exit {status}, {reply.claim} {reply.payload}"
                for index, ((status, reply), want) in enumerate(zip(replies, expected))
                if (status, reply.claim, reply.payload) != want]
    require(not failures, "the checker disagreed:\n" + "\n".join(failures[:10]))

    round_trip = run_tool(tool, [("decode", scalar) for scalar in members])
    require(round_trip == members, "the codec did not decode an admitted wire back to its bytes")
    return dict(format="qleisli.wide-phase-cross", version=1, seed=SEED, rotations=len(rotation),
                rotation_capacity_refusals=rotation_answers.count(CAPACITY),
                rotation_domain_refusals=sum(n >= 1 << e for n, e, _ in rotation),
                operations=len(operation), capacity_refusals=len(refusal), checker_requests=len(packets),
                admitted_members=len(members), goldens=goldens,
                members_sha256=hashlib.sha256(b"".join(members)).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--tool", type=Path, help="built wire_tool example")
    parser.add_argument("--checker", type=Path, help="built qleisli-kernel")
    parser.add_argument("--write-goldens", action="store_true", help=f"rewrite {GOLDENS} and stop")
    parser.add_argument("--rotations", type=int, default=200, help="seeded gate coordinates")
    parser.add_argument("--operations", type=int, default=30, help="seeded sparse operand pairs")
    args = parser.parse_args()
    if args.write_goldens:
        (ROOT / GOLDENS).write_text(goldens_text(), encoding="ascii")
        return
    if args.tool is None or args.checker is None:
        parser.error("--tool and --checker are required")
    try:
        report = check(args.tool, args.checker, rotations=args.rotations, operations=args.operations)
    except (CrossError, ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"wide phase cross check failed: {error}", file=sys.stderr)
        sys.exit(1)
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
