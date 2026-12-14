#!/usr/bin/env python3
"""Recheck the retired and replacement matrix wires on a rehearsed package pair.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import argparse
from dataclasses import replace
from functools import partial
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

from check_legacy_r3_compatibility import FIXTURE, MODES, PRODUCTS, ROOT, cases, encode, replay
from check_qleisli_sources import file_digest
from check_release_ready import require
from check_sparse_matrix_gates import check as check_gates

SPARSE_FIXTURE = 'tests/fixtures/rinf_scalar/contract-walker-v2-vectors.json'
RECTANGULAR_CASE = 'pure-leaf-rectangular-plus-all-rows'
WORK_CASES = {'exact-work', 'one-less-work', 'over-profile-work'}


def verify_executables(executables):
    for path, expected in executables:
        require(file_digest(path) == expected, f'executable differs from the selected bytes: {path}')


def check(compiler, reference, candidate):
    executables = [(path.resolve(strict=True), expected) for path, expected in (compiler, reference, candidate)]
    cli, old, new = [path for path, _ in executables]
    require(len({cli, old, new}) == 3, 'expected a compiler and two distinct checkers')
    verify_executables(executables)
    product = tomllib.loads((ROOT / 'Cargo.toml').read_text())['package']['version']
    legacy = (ROOT / FIXTURE).read_bytes()
    sparse = (ROOT / SPARSE_FIXTURE).read_bytes()
    replacements = {row['name']: row for row in json.loads(sparse) if 'request' in row}
    observations = {}
    with tempfile.TemporaryDirectory(prefix='qleisli-matrix-cutover-') as directory:
        execute = partial(subprocess.run, cwd=directory, capture_output=True, timeout=30,
                          env={'HOME': directory, 'PATH': directory, 'TMPDIR': directory, 'LC_ALL': 'C'})
        for case in cases(legacy):
            reference_decisions = {mode: replay(old, PRODUCTS[0], mode, case, execute) for mode in MODES}
            row = replacements.get(RECTANGULAR_CASE if case.name in WORK_CASES else case.name)
            candidate_decisions = {}
            retired_refusals = {}
            if row is not None:
                require(encode(row['artifact']) == case.artifact, f'{case.name}: original artifact differs')
                successor = replace(case, request=encode(row['request']))
                candidate_decisions = {mode: replay(new, product, mode, successor, execute) for mode in MODES}
                if len(case.payload) == 2:
                    retired = replace(case, payload=('invalid_ir',))
                    retired_refusals = {mode: replay(new, product, mode, retired, execute) for mode in MODES}
            observations[case.name] = dict(reference=reference_decisions, candidate=candidate_decisions,
                                           candidate_legacy_refusal=retired_refusals, work_budget=case.budget)
    require(sum(bool(case['candidate']) for case in observations.values()) == 6,
            'missing sparse finite matrix or work-boundary observations')
    gates = check_gates(cli, new, reference=(old, reference[1]))
    verify_executables(executables)
    return dict(format='qleisli.matrix-wire-cutover', version=1, product=product,
                executables=dict(compiler=compiler[1], reference=reference[1], candidate=candidate[1]),
                inputs={FIXTURE: sha256(legacy).hexdigest(), SPARSE_FIXTURE: sha256(sparse).hexdigest()},
                finite_matrices=observations, gates=gates)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('compiler', 'reference', 'candidate'):
        parser.add_argument(f'--{name}', type=Path, required=True)
        parser.add_argument(f'--{name}-sha256', required=True)
    args = parser.parse_args()
    try:
        report = check((args.compiler, args.compiler_sha256), (args.reference, args.reference_sha256),
                       (args.candidate, args.candidate_sha256))
    except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f'matrix wire cutover: {error}\n')
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
