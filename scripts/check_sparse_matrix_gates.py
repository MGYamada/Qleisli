#!/usr/bin/env python3
"""Compare independently specified exact gates through the sparse matrix wire.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import argparse
from dataclasses import asdict
from fractions import Fraction
from functools import partial
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

from check_legacy_r3_compatibility import PRODUCTS, native_contract
from check_qleisli_sources import file_digest
from check_r3_gate_compatibility import (
    MODES, PROJECT, ROOT, SOURCE, WORK, check_outside_r3, contract, emit_gate, gate_variants, leaf_contract,
)
from check_release_ready import require
from sparse_matrix_fixture import from_finite_coordinates


def sparse_description(matrix):
    coordinates = [tuple(Fraction(num, 2 ** exponent) for num in numerators)
                   for row in matrix for numerators, exponent in row]
    return from_finite_coordinates(len(matrix), len(matrix[0]), coordinates)


def check(cli, kernel, *, reference=None):
    cli, kernel = (path.resolve(strict=True) for path in (cli, kernel))
    inputs = {path: file_digest(path) for path in (cli, kernel)}
    require(len(inputs) == 2, "expected distinct CLI and kernel executables")
    readers = {}
    if reference is not None:
        old, expected = reference
        old = old.resolve(strict=True)
        require(old not in inputs and file_digest(old) == expected, "legacy checker differs from the expected bytes")
        inputs[old] = expected
        readers[PRODUCTS[0]] = old
    product = tomllib.loads((ROOT / "Cargo.toml").read_text())["package"]["version"]
    original = (ROOT / SOURCE).read_bytes()
    results = {}
    with tempfile.TemporaryDirectory(prefix="qleisli-sparse-gates-") as directory:
        work = Path(directory)
        (work / "Qlirgo.toml").write_text(PROJECT, encoding="utf-8")
        source = work / "src/main.qli"
        source.parent.mkdir()
        source.write_bytes(original)
        execute = partial(subprocess.run, cwd=work, capture_output=True, timeout=30,
                          env={"HOME": directory, "PATH": directory, "TMPDIR": directory, "LC_ALL": "C"})
        for name, variants in gate_variants():
            artifact = emit_gate(cli, source, name, execute)
            decisions = {}
            exact_work = set()
            for variant, matrix in variants:
                sparse = leaf_contract(artifact, sparse_description(matrix))
                legacy = contract(artifact, matrix) if reference is not None else None
                modes = {}
                for mode in MODES:
                    result, reply, report_hash = native_contract(kernel, product, mode, artifact, sparse, WORK, execute)
                    if variant == "exact":
                        valid = (result.returncode == 0 and reply.claim == "accepted"
                                 and len(reply.payload) == 2 and reply.payload[0].isdigit()
                                 and 0 < int(reply.payload[0]) <= WORK and reply.payload[1] == "1")
                        if valid:
                            exact_work.add(int(reply.payload[0]))
                    else:
                        valid = result.returncode == 1 and reply.claim == "error" and reply.payload == ("contract",)
                    require(valid and not result.stderr, f"{name} {variant} {mode}: unexpected native reply {reply}")
                    modes[mode] = dict(request_sha256=report_hash, response=asdict(reply))
                    if legacy is not None:
                        old_result, old_reply, old_hash = native_contract(
                            old, PRODUCTS[0], mode, artifact, legacy, WORK, execute)
                        require(not old_result.stderr and old_result.returncode == result.returncode
                                and old_reply.claim == reply.claim and old_reply.payload == reply.payload,
                                f"{name} {variant} {mode}: legacy and sparse gate decisions differ")
                        modes[mode]['reference'] = dict(request_sha256=old_hash, response=asdict(old_reply))
                decisions[variant] = dict(contract_sha256=sha256(sparse).hexdigest(), modes=modes)
            require(len(exact_work) == 1, f"{name}: exact work differs by coefficient selector")
            results[name] = dict(artifact_sha256=sha256(artifact).hexdigest(), decisions=decisions)
        outside = check_outside_r3(readers | {product: kernel}, execute)
        require(source.read_bytes() == original, "gate source changed during the test")
    for path, digest in inputs.items():
        require(file_digest(path) == digest, f"executable changed during the test: {path}")
    return dict(format="qleisli.sparse-matrix-gates", version=1, product=product,
                source=dict(path=SOURCE, sha256=sha256(original).hexdigest()),
                cli_sha256=inputs[cli], kernel_sha256=inputs[kernel],
                cases=results, outside_r3=outside)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--kernel", type=Path, required=True)
    args = parser.parse_args()
    try:
        report = check(args.cli, args.kernel)
    except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"sparse finite matrix gate check: {error}\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
