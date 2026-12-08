"""Compare the compiled Lean and Rust/GMP phase tools against exact test coordinates.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random
import re
import statistics
import struct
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
    ordered = sorted(terms)
    rows = (f"{phase.numerator} {phase.denominator.bit_length() - 1} "
            f"{coefficient.numerator} {coefficient.denominator.bit_length() - 1}\n"
            for phase, coefficient in ordered)
    return (f"rinfty-sparse-v1\n{len(ordered)}\n" + "".join(rows)).encode("ascii")


def reflected_wire(terms):
    reflected = []
    for phase, coefficient in terms:
        key, sign = exact_phase(-phase.numerator, phase.denominator.bit_length() - 1)
        reflected.append((key, sign * coefficient))
    return wire(reflected)


def product_wire(left, right):
    terms = {}
    for left_phase, left_coefficient in left:
        for right_phase, right_coefficient in right:
            combined = left_phase + right_phase
            key, sign = exact_phase(combined.numerator, combined.denominator.bit_length() - 1)
            terms[key] = terms.get(key, Fraction(0)) + left_coefficient * right_coefficient * sign
    return wire((phase, coefficient) for phase, coefficient in terms.items() if coefficient)


def merge_wire(left, right, sign):
    terms = dict(left)
    for phase, coefficient in right:
        terms[phase] = terms.get(phase, Fraction(0)) + sign * coefficient
    return wire((phase, coefficient) for phase, coefficient in terms.items() if coefficient)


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


def verify_claim(lean, arguments, path, claim):
    path.write_bytes(claim)
    verified = checked_call(lean, ["verify", str(path), *arguments])
    require_exact(verified, claim, f"verified {arguments[0]} bytes")


def compare_products(lean, rust, work):
    left_path = work / "left.wire"
    right_path = work / "right.wire"
    claim_path = work / "product-claim.wire"
    args = ["multiply", str(left_path), str(right_path)]

    def prepare(left, right):
        left_path.write_bytes(wire(left))
        right_path.write_bytes(wire(right))

    def mono(numerator, exponent, coefficient=1):
        return [(Fraction(numerator, 1 << exponent), Fraction(coefficient))]

    one = mono(0, 0)
    small = mono(1, 4)
    tiny = mono(1, 2048)
    near_half = mono(2**2047 - 1, 2048)
    wide = mono(2**66 + 3, 69)
    cases = [([], wide), (one, wide), (small, tiny), (near_half, tiny), (near_half, wide),
             (mono(2**64 - 1, 65), mono(2**64 - 1, 128)),
             (mono(2**64 - 1, 66), mono(2**64 - 1, 130)),
             (mono(3, 3, -(2**62)), mono(3, 3, -2)),
             (one + tiny, mono(0, 0, -1) + tiny),
             (small + wide, one + mono(2**66 + 7, 69, -3))]
    rng = random.Random(339)

    def random_terms(exponent):
        width = (1 << (exponent - 1)) // 3
        phases = [rng.randrange(i * width, (i + 1) * width) for i in range(3)]
        return [(Fraction(phase, 1 << exponent), Fraction(rng.choice((-5, -3, 1, 7)), 1 << rng.randrange(5)))
                for phase in phases]

    for index in range(30):
        exponent = (8, 65, 66, 129, 513)[index % 5]
        cases.append((random_terms(exponent), random_terms(exponent)))

    for index, (left, right) in enumerate(cases):
        expected = product_wire(left, right)
        for a, b in ((left, right), (right, left)):
            prepare(a, b)
            actual = (checked_call(lean, args), checked_call(rust, args))
            require_exact(actual, (expected, expected), f"sparse product {index}")
            verify_claim(lean, args, claim_path, actual[1])

    heavy = [(Fraction(2 * i + 1, 1 << 1_000_000), Fraction(1)) for i in range(40)]
    many = [(Fraction(2 * i + 1, 1 << 13), Fraction(1)) for i in range(1001)]
    refusals = [(mono(1, 2), heavy), (many, many), (mono(3, 3, -(2**63)), mono(3, 3)),
                (mono(1, 2), mono(1, 1_000_000))]
    for index, (left, right) in enumerate(refusals):
        prepare(left, right)
        results = (invoke(lean, args), invoke(rust, args))
        if not all(row.returncode == 1 and b"capacity" in row.stderr.lower() for row in results):
            raise RuntimeError(f"Unexpected error for product refusal {index}")
    return {"sparse_products_in_both_orders": len(cases), "typed_product_refusals": len(refusals)}


def compare_merges(lean, rust, work):
    left_path = work / "merge-left.wire"
    right_path = work / "merge-right.wire"
    claim_path = work / "merge-claim.wire"
    operands = [str(left_path), str(right_path)]
    add = ["add", *operands]
    subtract = ["subtract", *operands]
    tiny = Fraction(1, 1 << 1_000_000)
    wide = Fraction(2**65 + 1, 2**67)
    equal_leading_word = Fraction(3, 2**4)
    equal_leading_wide = Fraction(2**130 + 1, 2**133)
    full = [(Fraction(2 * i + 1, 2**14), Fraction(1)) for i in range(4096)]
    replacement = [(Fraction(0), Fraction(1)), (Fraction(1, 2**14), Fraction(-1))]
    cases = [
        ([], []),
        ([], [(wide, Fraction(-7))]),
        ([(tiny, Fraction(1)), (wide, Fraction(5, 2))], [(wide, Fraction(-5, 2))]),
        ([(Fraction(1, 8), Fraction(7, 4)), (wide, Fraction(3))],
         [(tiny, Fraction(-1)), (Fraction(1, 8), Fraction(7, 4))]),
        ([(equal_leading_word, Fraction(1))], [(equal_leading_wide, Fraction(1))]),
    ]
    rng = random.Random(860)
    for exponent in (8, 65, 66, 129, 513):
        keys = [Fraction(0), Fraction(1, 4), Fraction(2**(exponent - 2) + 1, 2**exponent)]
        for _ in range(4):
            left, right = ([(key, Fraction(rng.randrange(1, 17), 2**rng.randrange(8)))
                            for key in rng.sample(keys, 2)] for _ in range(2))
            cases.append((left, right))

    def compare(left, right, check_sum=True, check_difference=True):
        left_path.write_bytes(wire(left))
        right_path.write_bytes(wire(right))
        if check_sum:
            expected = merge_wire(left, right, 1)
            actual = checked_call(rust, add)
            require_exact((checked_call(lean, add), actual), (expected, expected), "sparse sum")
            verify_claim(lean, add, claim_path, actual)
        if check_difference:
            expected = merge_wire(left, right, -1)
            actual = checked_call(rust, subtract)
            require_exact((checked_call(lean, subtract), actual), (expected, expected), "sparse difference")
            verify_claim(lean, subtract, claim_path, actual)

    for left, right in cases:
        compare(left, right)
        compare(right, left)
    compare(full, replacement, check_difference=False)
    compare(full, [(phase, -value) for phase, value in replacement], check_sum=False)

    minimum = [(wide, Fraction(-(2**63)))]
    compare(minimum, minimum, check_sum=False)
    compare([(wide, Fraction(-(2**63) + 1))], minimum, check_sum=False)

    refusals = [
        (subtract, [], minimum),
        (subtract, [(wide, Fraction(1))], minimum),
        (subtract, full, [(Fraction(0), Fraction(1))]),
        (add, full, [(Fraction(0), Fraction(1))]),
    ]
    for index, (operation, left, right) in enumerate(refusals):
        left_path.write_bytes(wire(left))
        right_path.write_bytes(wire(right))
        for binary, diagnostic in ((lean, b"QleisliKernel.RInfScalar.Error.capacity"), (rust, b"Capacity")):
            result = invoke(binary, operation)
            if (result.returncode, result.stdout, result.stderr.strip()) != (1, b"", diagnostic):
                raise RuntimeError(f"Unexpected {binary.name} outcome for sparse merge refusal {index}")
    return {"sparse_sums": 2 * len(cases) + 1, "sparse_differences": 2 * len(cases) + 3,
            "typed_merge_refusals": len(refusals)}


class UnsupportedPeerProfile(RuntimeError):
    pass


@dataclass(frozen=True)
class Peer:
    binary: Path
    product: str
    profile: str
    sha256: str

    @classmethod
    def probe(cls, binary):
        checksum = digest(binary)
        probe = invoke(binary, ["wire-profile"])
        fields = re.fullmatch(rb"([0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.-]+)?)\n(word|wide)\n", probe.stdout)
        if probe.returncode != 0 or probe.stderr or fields is None or digest(binary) != checksum:
            raise RuntimeError(f"Invalid or unstable wire-profile reply from {binary.name}")
        return cls(binary, fields[1].decode("ascii"), fields[2].decode("ascii"), checksum)

    def round_trip(self, required, payload, transfer):
        if required == b"wide\n" and self.profile == "word":
            raise UnsupportedPeerProfile(f"{self.product} peer does not support the wide phase profile")
        if required not in (b"word\n", b"wide\n") or digest(self.binary) != self.sha256:
            raise RuntimeError("Invalid wire profile or peer identity changed before dispatch")
        transfer.write_bytes(payload)
        returned = checked_call(self.binary, ["round-trip", str(transfer)])
        if digest(self.binary) != self.sha256:
            raise RuntimeError("Peer identity changed during replay")
        return returned


def compare_peer_profiles(lean, legacy, rust, input_path, fixtures):
    word_peer = Peer.probe(legacy)
    wide_peer = Peer.probe(lean)
    if (word_peer.profile, wide_peer.profile) != ("word", "wide") or word_peer.product != wide_peer.product:
        raise RuntimeError("Expected separate word and wide peers reporting the same product version")

    word_inputs = [fixture.read_bytes() for fixture in fixtures]
    for numerator in (1, 2**64 - 1):
        word_inputs.append(checked_call(rust, ["construct", "66", str(numerator)]))
    transfer = input_path.with_name("profile-transfer.wire")
    for index, source in enumerate(word_inputs):
        required = checked_call(rust, ["wire-profile"], source)
        require_exact(required, b"word\n", f"Rust word classification {index}")
        for peer in (word_peer, wide_peer):
            native = peer.round_trip(required, source, transfer)
            require_exact(native, source, f"{peer.profile} peer word round trip {index}")
            require_exact(checked_call(rust, ["round-trip"], native), source, f"Rust word round trip {index}")

    z = checked_call(rust, ["construct", "66", "1"])
    reflected = checked_call(rust, ["conjugate"], z)
    require_exact(reflected, wire([(Fraction(2**65 - 1, 2**66), Fraction(-1))]), "65-bit reflection")
    wide_inputs = [reflected, checked_call(rust, ["construct", "66", str(2**64 + 1)]),
                   checked_call(rust, ["construct", "133", str(-(2**130 + 1))])]
    transfer.unlink()
    for index, source in enumerate(wide_inputs):
        required = checked_call(rust, ["wire-profile"], source)
        require_exact(required, b"wide\n", f"Rust wide classification {index}")
        try:
            word_peer.round_trip(required, source, transfer)
        except UnsupportedPeerProfile:
            if transfer.exists():
                raise RuntimeError("Unsupported peer was given a transfer file")
        else:
            raise RuntimeError("Word-only peer passed pre-dispatch compatibility")
        encoded = wide_peer.round_trip(required, source, transfer)
        transfer.unlink()
        require_exact(encoded, source, f"Lean wide round trip {index}")
        require_exact(checked_call(rust, ["round-trip"], encoded), source, f"Rust wide round trip {index}")

        input_path.write_bytes(source)
        for binary, args, diagnostic in (
            (lean, ["round-trip", "word", str(input_path)], b"ProfileError.unsupportedWideProfile"),
            (legacy, ["round-trip", str(input_path)], b"RInfScalar.Error.capacity"),
        ):
            result = invoke(binary, args)
            if result.returncode != 1 or result.stdout or not result.stderr.strip().endswith(diagnostic):
                raise RuntimeError(f"Unexpected {binary.name} refusal for wide phase {index}: {result.stderr!r}")

    refusals = [(b"rinfty-sparse-v1\n1\n01 66 1 0\n", b"Error.invalidWire"),
                (b"x" * (256 * 1024 + 1), b"Error.capacity")]
    for peer in ("word", "wide"):
        for source, diagnostic in refusals:
            input_path.write_bytes(source)
            result = invoke(lean, ["round-trip", peer, str(input_path)])
            if (result.returncode != 1 or result.stdout or diagnostic not in result.stderr
                    or b"ProfileError.wire" not in result.stderr):
                raise RuntimeError(f"Unexpected {peer} wire refusal: {result.stderr!r}")
    return {"word_profile_byte_round_trips": len(word_inputs), "wide_profile_byte_round_trips": len(wide_inputs),
            "unsupported_word_profile_refusals": len(wide_inputs), "legacy_reader_wide_refusals": len(wide_inputs),
            "word_peer_pre_dispatch_refusals": len(wide_inputs), "lean_peer_product": word_peer.product,
            "word_peer_sha256": word_peer.sha256, "wide_peer_sha256": wide_peer.sha256}


def compare_checked_dispatch(lean, legacy, rust, work, fixtures):
    peer = Peer.probe(lean)
    checked = ["--checked", str(lean), peer.sha256, peer.product]
    z = [(Fraction(1, 2**66), Fraction(1))]
    wide = [(Fraction(2**64 + 1, 2**66), Fraction(-2))]
    left = work / "checked-left.wire"
    right = work / "checked-right.wire"
    left.write_bytes(wire(z))
    right.write_bytes(wire(wide))
    cases = [
        (["construct", "66", "1"], None, wire(z)),
        (["construct", "133", str(-(2**130 + 1))], None, wire([exact_phase(-(2**130 + 1), 133)])),
        (["conjugate"], wire(z), reflected_wire(z)),
        (["conjugate"], reflected_wire(z), wire(z)),
        (["add", str(left), str(right)], None, merge_wire(z, wide, 1)),
        (["subtract", str(left), str(right)], None, merge_wire(z, wide, -1)),
        (["multiply", str(left), str(right)], None, product_wire(z, wide)),
    ]
    for arguments, payload, expected in cases:
        require_exact(checked_call(rust, [*checked, *arguments], payload), expected,
                      f"Rust checked {arguments[0]}")

    right.write_bytes(wire([]))
    for fixture in fixtures:
        expected = fixture.read_bytes()
        left.write_bytes(expected)
        require_exact(checked_call(rust, [*checked, "add", str(left), str(right)]), expected,
                      f"Rust checked retained wire {fixture.name}")

    def frame(operation, left_bytes, right_bytes, proposed):
        return (struct.pack("<BIII", operation, len(left_bytes), len(right_bytes), len(proposed))
                + left_bytes + right_bytes + proposed)

    original = frame(0, b"1", struct.pack("<I", 66), wire(z))
    valid_reply = checked_call(lean, ["verify-frame", peer.product], original)
    require_exact(valid_reply, original, "verified frame acknowledgement")
    refusals = (
        frame(0, b"3", struct.pack("<I", 66), wire(z)),
        frame(1, wire(z), b"", wire(z)),
        frame(5, b"1", struct.pack("<I", 66), wire(z)),
        original[:-1],
        original + b"\0",
        struct.pack("<BIII", 0, 256 * 1024 + 1, 0, 0),
        b"x" * (3 * 256 * 1024 + 14),
    )
    for payload in refusals:
        reply = invoke(lean, ["verify-frame", peer.product], payload)
        if (reply.returncode, reply.stdout) != (1, b""):
            raise RuntimeError("Native verifier acknowledged an invalid or incorrectly bound frame")
    mismatch = invoke(lean, ["verify-frame", "0.0.0"], original)
    if (mismatch.returncode, mismatch.stdout) != (1, b""):
        raise RuntimeError("Native verifier acknowledged a frame for the wrong product")

    changed_reply = work / "wrong-reply-peer"
    changed_reply.write_text(
        f"#!{sys.executable}\n"
        "import sys\n"
        "if sys.argv[1] == 'wire-profile':\n"
        f"    print({peer.product!r} + '\\nwide')\n"
        "else:\n"
        "    payload = sys.stdin.buffer.read()\n"
        "    sys.stdout.buffer.write(payload[:-1] + bytes([payload[-1] ^ 1]))\n",
        encoding="utf-8",
    )
    changed_reply.chmod(0o700)
    wrong_obligation = work / "wrong-coefficient-obligation"
    wrong_obligation.write_text(
        f"#!{sys.executable}\n"
        "import os, subprocess, sys\n"
        f"checker = {str(lean)!r}\n"
        "if sys.argv[1:] != ['--verify-request']:\n"
        "    os.execv(checker, [checker, *sys.argv[1:]])\n"
        "result = subprocess.run([checker, *sys.argv[1:]], input=sys.stdin.buffer.read(), capture_output=True)\n"
        "sys.stdout.buffer.write(result.stdout.replace(b'\\nmembership\\n', b'\\nR_3-inclusion\\n'))\n"
        "sys.stderr.buffer.write(result.stderr)\n"
        "sys.exit(result.returncode)\n",
        encoding="utf-8",
    )
    wrong_obligation.chmod(0o700)
    rejected_peers = [
        (legacy, digest(legacy), peer.product, b"UnsupportedNativeProfile"),
        (lean, peer.sha256, "0.0.0", b"UnsupportedNativeProfile"),
        (lean, "0" * 64, peer.product, b"NativeCheckerIdentityMismatch"),
        (changed_reply, digest(changed_reply), peer.product, b"NativeVerificationRefused"),
        (wrong_obligation, digest(wrong_obligation), peer.product, b"NativeCoefficientRefused"),
    ]
    for binary, checksum, product, diagnostic in rejected_peers:
        reply = invoke(rust, ["--checked", str(binary), checksum, product, "construct", "66", "1"])
        require_exact((reply.returncode, reply.stdout, reply.stderr.strip()), (1, b"", diagnostic),
                      "Rust checked refusal")
    return {"checked_native_operations": len(cases), "checked_native_retained_wires": len(fixtures),
            "rejected_native_frames": len(refusals) + 1,
            "checked_rust_peer_refusals": len(rejected_peers)}


def compare(lean, legacy, rust, input_path, fixtures):
    claim_path = input_path.with_name("phase-claim.wire")

    def conjugate(lean_source, rust_source):
        input_path.write_bytes(lean_source)
        lean_args = ["conjugate", str(input_path)]
        lean_result = checked_call(lean, lean_args)
        rust_result = checked_call(rust, ["conjugate"], rust_source)
        verify_claim(lean, lean_args, claim_path, rust_result)
        return lean_result, rust_result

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
        verify_claim(lean, args, claim_path, rust_source)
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

    unit_phase = Fraction(1, 2**66)
    exact_claim = wire([(unit_phase, Fraction(1))])
    wrong_sign = wire([(unit_phase, Fraction(-1))])
    input_path.write_bytes(exact_claim)
    rejected_outputs = [
        (["construct", "66", "1"], wrong_sign, b"invalidwire"),
        (["conjugate", str(input_path)], exact_claim, b"invalidwire"),
        (["multiply", str(input_path), str(input_path)], exact_claim, b"invalidwire"),
        (["add", str(input_path), str(input_path)], exact_claim, b"invalidwire"),
        (["subtract", str(input_path), str(input_path)], exact_claim, b"invalidwire"),
        (["construct", "66", "1"], b"not a scalar wire\n", b"invalidwire"),
        (["construct", "1000001", "1"], exact_claim, b"capacity"),
    ]
    for args, claim, kind in rejected_outputs:
        claim_path.write_bytes(claim)
        reply = invoke(lean, ["verify", str(claim_path), *args])
        if reply.returncode != 1 or kind not in reply.stderr.lower() or reply.stdout:
            raise RuntimeError(f"Unexpected output when validating a bad {args[0]} claim")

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

    products = compare_products(lean, rust, input_path.parent)
    merges = compare_merges(lean, rust, input_path.parent)
    profiles = compare_peer_profiles(lean, legacy, rust, input_path, fixtures)
    dispatch = compare_checked_dispatch(lean, legacy, rust, input_path.parent, fixtures)
    return {**products, **merges, **profiles, **dispatch, "signed_constructions": len(cases), "historical_sparse_conjugations": len(fixtures),
            "mixed_sparse_conjugations": 1, "typed_refusals": len(refusals), "cancellation_bits": cancellation_bits,
            "rejected_proposed_results": len(rejected_outputs),
            "elapsed_medians_seconds": measurements, "binaries_sha256": {"lean": digest(lean), "gmp_pilot": digest(rust)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("legacy", type=Path)
    parser.add_argument("gmp_pilot", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)
    fixtures = sorted((Path(__file__).resolve().parents[2] / "tests/fixtures/rinf_scalar").glob("*.wire"))
    if len(fixtures) < 14:
        raise RuntimeError("Missing the historical sparse wire fixtures")
    result = compare(args.lean.resolve(strict=True), args.legacy.resolve(strict=True),
                     args.gmp_pilot.resolve(strict=True), args.work / "cross.wire", fixtures)
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
