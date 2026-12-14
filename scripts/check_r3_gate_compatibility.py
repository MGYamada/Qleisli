#!/usr/bin/env python3
"""Check exact Clifford+T gate contracts on the retained native readers.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from dataclasses import asdict
from functools import partial
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from check_legacy_r3_compatibility import PRODUCTS, ROOT, WORK, encode, native_contract
from check_qleisli_sources import file_digest
from check_release_ready import SHA, require
from check_v031_first_use import PROJECT
from check_v032_wide_package import COEFFICIENT_MODE, membership_request
from native_packet import parse_reply, verification_projection

SOURCE = "tests/fixtures/verification_v030/execution-view-binding/r3-gates.qli"
MODES = ("--qirf-contract", "--qirf-contract+R_3", "--qirf-contract+R_infty")

# An exact entry is (four legacy numerators, common denominator exponent).
ZERO = ((0, 0, 0, 0), 0)
ONE = ((1, 0, 0, 0), 0)
MINUS_ONE = ((-1, 0, 0, 0), 0)
I = ((0, 0, 1, 0), 0)
EIGHTH = ((0, 1, 0, 1), 1)
INVERSE_EIGHTH = ((0, 1, 0, -1), 1)
ROOT_HALF = ((0, 1, 0, 0), 1)
NEGATIVE_ROOT_HALF = ((0, -1, 0, 0), 1)
H = (
    (ROOT_HALF, ROOT_HALF),
    (ROOT_HALF, NEGATIVE_ROOT_HALF),
)


def diagonal(*entries):
    return tuple(tuple(value if row == col else ZERO for col, value in enumerate(entries))
                 for row in range(len(entries)))


def permutation(columns):
    return tuple(tuple(ONE if row == dst else ZERO for dst in columns) for row in range(len(columns)))


def controlled_h(target):
    # Axis zero controls H. The other axis remains an arbitrary reference.
    def entry(row, col):
        if (row & ~target) != (col & ~target):
            return ZERO
        if not col & 1:
            return ONE if row == col else ZERO
        return H[bool(row & target)][bool(col & target)]

    return tuple(tuple(entry(row, col) for col in range(8)) for row in range(8))


def matrices():
    identity = diagonal(ONE, ONE)
    flip = permutation((1, 0))
    return {
        "identity_gate": identity,
        "hadamard_gate": H,
        "s_gate": diagonal(ONE, I),
        "t_gate": diagonal(ONE, EIGHTH),
        "t_dagger_gate": diagonal(ONE, INVERSE_EIGHTH),
        "x_gate": flip,
        "z_gate": diagonal(ONE, MINUS_ONE),
        "cnot_gate": permutation((0, 3, 2, 1)),
        "composed_hzh": flip,
        "t_then_inverse": identity,
        "controlled_scalar": diagonal(ONE, EIGHTH),
        "controlled_h_with_reference": controlled_h(2),
    }


def negate(matrix):
    return tuple(tuple((tuple(-n for n in numbers), exponent) for numbers, exponent in row)
                 for row in matrix)


def leaf_contract(artifact, description):
    proposed = json.loads(artifact)
    interface = proposed["root_interface"]
    require(interface["input"] == interface["output"], "gate must retain its full type")
    program = proposed["programs"][proposed["root"]]
    require(program["declared_effect"] == "unitary", "expected a unitary gate proposal")
    input_, = program["quantum_inputs"]
    output, = program["quantum_outputs"]
    require(description["rows"] == description["cols"] == 2 ** input_["shape"]["bits"],
            "matrix dimensions differ from the gate")
    return encode(dict(format="qleisli.native-contract", version=1, kind="leaf",
                       signature=interface["input"], input=input_, output=input_ | {"token": output},
                       matrix=description))


def contract(artifact, matrix):
    entries = [[dict(numerator=str(number), denominator_bits=exponent if number else 0)
                for number in numbers] for row in matrix for numbers, exponent in row]
    return leaf_contract(artifact, dict(format="qleisli.finite-matrix", version=1, domain="zeta8-dyadic-v1",
                                       rows=len(matrix), cols=len(matrix), entries=entries))


def gate_variants():
    controls = {
        "cnot_gate": ("swapped-control", permutation((0, 1, 3, 2))),
        "controlled_scalar": ("erased-relative-phase", diagonal(ONE, ONE)),
        "controlled_h_with_reference": ("acted-on-reference", controlled_h(4)),
    }
    for name, matrix in matrices().items():
        variants = (("exact", matrix), ("negated-global-phase", negate(matrix)))
        if name in controls:
            variants += (controls[name],)
        yield name, variants


def emit_gate(cli, source, name, execute):
    proposal = source.parent.parent / f"{name}.qirf"
    result = execute([cli, "emit-proposal", f"--entry=main::{name}", f"--module=main={source}",
                      "--ir-profile=raw", "--format=json", f"--output={proposal}"])
    report = json.loads(result.stdout)
    require(result.returncode == 0 and not result.stderr
            and report.get("format") == "qleisli.result" and report.get("version") == 1
            and report.get("command") == "emit-proposal" and report.get("outcome") == "ok",
            f"could not emit the original gate {name}: {report}")
    return proposal.read_bytes()


def compare_gate(readers, name, variant, artifact, required, execute):
    request = contract(artifact, required)
    decisions = {}
    for mode in MODES:
        replies = {}
        for product, kernel in readers.items():
            process, reply, request_hash = native_contract(kernel, product, mode, artifact, request, WORK, execute)
            if variant == "exact":
                valid = (process.returncode == 0 and reply.claim == "accepted"
                         and len(reply.payload) == 2 and reply.payload[0].isdigit()
                         and 0 < int(reply.payload[0]) <= WORK and reply.payload[1] == "1")
            else:
                valid = process.returncode == 1 and reply.claim == "error" and reply.payload == ("contract",)
            require(not process.stderr and valid,
                    f"{name} {variant} {product} {mode}: unexpected native reply {reply}")
            replies[product] = dict(request_sha256=request_hash, response=asdict(reply))
        require(replies[PRODUCTS[0]]["response"]["payload"] == replies[PRODUCTS[1]]["response"]["payload"],
                f"{name} {variant} {mode}: legacy and candidate decisions differ")
        decisions[mode] = replies
    return dict(contract_sha256=sha256(request).hexdigest(), modes=decisions)


def check_outside_r3(readers, execute):
    wire = b"rinfty-sparse-v1\n1\n1 4 1 0\n"
    results = {}
    for tag, domain, status, claim, payload in (
        (0, "R_3", 1, "error", ("coefficient_domain",)),
        (1, "R_infty", 0, "coefficient-checked", ("R_infty", "membership")),
    ):
        replies = {}
        for product, kernel in readers.items():
            packet = membership_request(wire, product, tag=tag)
            process = execute([kernel, "--verify-request"], input=packet)
            result = parse_reply(verification_projection(process.stdout, packet), edition="2026",
                                 product=product, mode=COEFFICIENT_MODE, scope="inspection")
            require(not process.stderr and process.returncode == status
                    and result.claim == claim and result.payload == payload,
                    f"{product} {domain} zeta16: unexpected native reply {result}")
            replies[product] = dict(request_sha256=sha256(packet).hexdigest(), response=asdict(result))
        results[domain] = replies
    return dict(wire_sha256=sha256(wire).hexdigest(), decisions=results)


def check(compiler, reference, candidate, *, runner=subprocess.run):
    inputs = (compiler, reference, candidate)
    cli, old, new = [path.resolve(strict=True) for path, _ in inputs]
    readers = dict(zip(PRODUCTS, (old, new), strict=True))
    expected = {path: digest for path, (_, digest) in zip((cli, old, new), inputs, strict=True)}
    require(len(expected) == 3, "expected distinct compiler and native readers")
    for path, digest in expected.items():
        require(SHA.fullmatch(digest) and file_digest(path) == digest,
                f"gate replay executable differs from the expected bytes: {path}")
    source_bytes = (ROOT / SOURCE).read_bytes()
    observations = {}
    with tempfile.TemporaryDirectory(prefix="qleisli-r3-gates-") as temporary:
        work = Path(temporary).resolve()
        (work / "Qlirgo.toml").write_text(PROJECT, encoding="utf-8")
        source = work / "src/main.qli"
        source.parent.mkdir()
        source.write_bytes(source_bytes)
        env = {"HOME": str(work), "PATH": str(work), "TMPDIR": str(work), "LC_ALL": "C"}
        execute = partial(runner, cwd=work, env=env, capture_output=True, timeout=30)
        for name, variants in gate_variants():
            artifact = emit_gate(cli, source, name, execute)
            decisions = {variant: compare_gate(readers, name, variant, artifact, required, execute)
                         for variant, required in variants}
            observations[name] = dict(artifact_sha256=sha256(artifact).hexdigest(), decisions=decisions)
        domain = check_outside_r3(readers, execute)
        require(source.read_bytes() == source_bytes, "gate source changed during the replay")
    for path, digest in expected.items():
        require(file_digest(path) == digest, f"gate replay executable changed: {path}")
    return dict(format="qleisli.r3-gate-compatibility", version=1,
                source=dict(path=SOURCE, sha256=sha256(source_bytes).hexdigest()),
                compiler_sha256=compiler[1], checkers={PRODUCTS[0]: reference[1], PRODUCTS[1]: candidate[1]},
                cases=observations, outside_r3=domain)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("compiler", "reference", "candidate"):
        parser.add_argument("--" + name, required=True, type=Path)
        parser.add_argument("--" + name + "-sha256", required=True)
    args = parser.parse_args()
    try:
        report = check((args.compiler, args.compiler_sha256), (args.reference, args.reference_sha256),
                       (args.candidate, args.candidate_sha256))
    except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"legacy gate replay: {error}\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
