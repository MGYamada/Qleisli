#!/usr/bin/env python3
"""Compare the retained zeta8-dyadic-v1 wire through two actual native readers.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import argparse
from copy import deepcopy
from dataclasses import asdict, dataclass, replace
from functools import partial
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from check_qleisli_sources import file_digest
from check_release_ready import require
from native_packet import envelope, parse_reply, verification_projection, verification_request

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = "tests/fixtures/verification_v030/execution-view-binding/contract-walker-vectors.json"
FIXTURE_SHA256 = "dca6869b00afc65194c64931ebc0a3213f1db68d7bc10bec59254a8a4d673b63"
PRODUCTS = ("0.3.1", "0.3.2")
MODES = ("--qirf-contract", "--qirf-contract+R_3")
EDITION = "2026"
WORK = 20_000_000
# In-profile coefficients at the edge of the zeta8-dyadic-v1 envelope. Each must
# reach exact comparison in every reader, so a refactor cannot narrow them
# (#458). The 2^62 entry and the i128 extremes exceed signed 64-bit sparse
# coefficients.
SPARSE_WITNESS = 2 ** 62
I128_MAX = 2 ** 127 - 1
I128_MIN = -(2 ** 127)
MAX_DENOMINATOR_BITS = 126


@dataclass(frozen=True)
class Case:
    name: str
    artifact: bytes
    request: bytes
    payload: tuple[str, ...]
    budget: int = WORK


def encode(value):
    return json.dumps(value, separators=(",", ":")).encode()


def cases(raw):
    require(sha256(raw).hexdigest() == FIXTURE_SHA256, "legacy finite fixture differs from v0.3.1")
    rows = {row["name"]: row for row in json.loads(raw)}
    accepted = []
    for name, exact_work in (("encoded-distinct-input-output-maps", "208"),
                             ("leaf-zero-width-owner-negative-phase", "79"),
                             ("pure-leaf-rectangular-plus-all-rows", "122")):
        row = rows[name]
        accepted.append(Case(name, encode(row["artifact"]), encode(row["request"]), (exact_work, "1")))

    pure = accepted[-1]
    used = int(pure.payload[0])
    yield from accepted
    yield replace(pure, name="exact-work", budget=used)
    yield replace(pure, name="one-less-work", payload=("limit",), budget=used - 1)
    yield replace(pure, name="over-profile-work", payload=("limit",), budget=WORK + 1)

    request = json.loads(pure.request)
    for name, fields, code in (
        ("negative-zero", {"numerator": "-0"}, "invalid_ir"),
        ("unreduced-dyadic", {"numerator": "2", "denominator_bits": 1}, "invalid_ir"),
        ("numerator-outside-i128", {"numerator": str(2 ** 127)}, "invalid_ir"),
        ("denominator-outside-profile", {"denominator_bits": 127}, "invalid_ir"),
        ("different-exact-coefficient", {"numerator": "1", "denominator_bits": 0}, "contract"),
        ("numerator-i128-maximum", {"numerator": str(I128_MAX)}, "contract"),
        ("numerator-i128-minimum", {"numerator": str(I128_MIN)}, "contract"),
        ("denominator-profile-maximum", {"numerator": "1", "denominator_bits": MAX_DENOMINATOR_BITS}, "contract"),
    ):
        changed = deepcopy(request)
        changed["matrix"]["entries"][0][0].update(fields)
        yield replace(pure, name=name, request=encode(changed), payload=(code,))

    witness = deepcopy(request)
    witness["matrix"]["entries"][0] = [
        {"numerator": str(value), "denominator_bits": 0} for value in (0, SPARSE_WITNESS, 0, SPARSE_WITNESS)]
    yield replace(pure, name="sparse-capacity-witness", request=encode(witness), payload=("contract",))

    for name, fields in (("unsupported-matrix-domain", {"domain": "rinfty-sparse-v1"}),
                         ("wrong-entry-count", {"entries": []})):
        changed = deepcopy(request)
        changed["matrix"].update(fields)
        yield replace(pure, name=name, request=encode(changed), payload=("invalid_ir",))

    rows_field = b'"rows":2,'
    require(pure.request.count(rows_field) == 1, "legacy fixture lost its rectangular matrix")
    for name, changed in (("duplicate-rows", pure.request.replace(rows_field, rows_field * 2)),
                          ("escaped-duplicate-rows", pure.request.replace(rows_field, rows_field + br'"r\u006fws":2,')),
                          ("trailing-json", pure.request + b"null")):
        yield replace(pure, name=name, request=changed, payload=("invalid_ir",))


def native_contract(kernel, product, mode, artifact, contract, budget, execute):
    original = (b"QLV1" + struct.pack("<2I", len(artifact), len(contract))
                + artifact + contract)
    request = verification_request(product, mode, envelope(EDITION, original), budget=budget)
    result = execute([kernel, "--verify-request"], input=request)
    reply = parse_reply(verification_projection(result.stdout, request), edition=EDITION,
                        product=product, mode=mode, scope="inspection")
    return result, reply, sha256(request).hexdigest()


def replay(kernel, product, mode, case, execute):
    result, reply, request_sha256 = native_contract(
        kernel, product, mode, case.artifact, case.request, case.budget, execute)
    refusal = len(case.payload) == 1
    require(not result.stderr and result.returncode == int(refusal)
            and reply.claim == ("error" if refusal else "accepted") and reply.payload == case.payload,
            f"{product} {mode} {case.name}: expected {case.payload}, got exit {result.returncode} and {reply}")
    return dict(request_sha256=request_sha256, response=asdict(reply))


def check(reference, candidate, *, runner=subprocess.run):
    readers = {product: (kernel.resolve(strict=True), expected)
               for product, (kernel, expected) in zip(PRODUCTS, (reference, candidate), strict=True)}
    for product, (kernel, expected) in readers.items():
        require(re.fullmatch(r"[0-9a-f]{64}", expected) and kernel.is_file()
                and file_digest(kernel) == expected,
                f"{product} checker differs from the expected bytes")
    observations = {}
    with tempfile.TemporaryDirectory(prefix="qleisli-legacy-r3-") as temporary:
        execute = partial(runner, cwd=temporary,
                          env={"HOME": temporary, "TMPDIR": temporary, "PATH": temporary, "LC_ALL": "C"},
                          capture_output=True, timeout=30)
        for case in cases((ROOT / FIXTURE).read_bytes()):
            observations[case.name] = dict(
                artifact_sha256=sha256(case.artifact).hexdigest(), legacy_request_sha256=sha256(case.request).hexdigest(),
                work_budget=case.budget,
                decisions={mode: {product: replay(kernel, product, mode, case, execute)
                                  for product, (kernel, _) in readers.items()} for mode in MODES})
    for product, (kernel, expected) in readers.items():
        require(file_digest(kernel) == expected, f"{product} checker changed during replay")
    return dict(format="qleisli.legacy-r3-wire-replay", version=1, edition=EDITION,
                wire="zeta8-dyadic-v1", fixture=dict(path=FIXTURE, sha256=FIXTURE_SHA256),
                executables={product: expected for product, (_, expected) in readers.items()}, cases=observations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for reader in ("reference", "candidate"):
        parser.add_argument(f"--{reader}", type=Path, required=True)
        parser.add_argument(f"--{reader}-sha256", required=True)
    args = parser.parse_args()
    try:
        result = check((args.reference, args.reference_sha256), (args.candidate, args.candidate_sha256))
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"legacy R3 wire replay: {error}\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
