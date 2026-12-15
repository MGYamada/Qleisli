#!/usr/bin/env python3
"""Check native and CLI classifications for the historical disagreement corpus.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

from test_native_acceptance_replay import (
    BASELINE_SHA, NATIVE_PROTOCOL, NATIVE_REJECTION_CODES, ROOT, digest,
    historical_pairs, run_decision, write_historical_input,
)

EXPECTATIONS = ROOT / 'tests/fixtures/verification_v031/native-diagnostics/expectations.json'


def disagreement_cases(pairs):
    cases = [(index, row, old) for index, (row, old) in enumerate(pairs)
             if not old['lean']['accepted'] and old['rust']['code'] != old['lean']['code']]
    groups = Counter((old['rust']['code'], old['lean']['code']) for _, _, old in cases)
    if groups != {('format', 'invalid_ir'): 289, ('invalid_ir', 'contract'): 5}:
        raise ValueError('historical diagnostic disagreement groups differ')
    return cases


def read_expectations(path, cases):
    value = json.loads(path.read_bytes())
    if set(value) != {'format', 'version', 'baseline_sha256', 'native_protocol', 'cases'} or (
        value['format'], value['version'], value['baseline_sha256'], value['native_protocol']
    ) != ('qleisli.native-diagnostic-expectations', 1, BASELINE_SHA, NATIVE_PROTOCOL):
        raise ValueError('unexpected diagnostic expectation identity')
    indexed = {}
    for row in value['cases']:
        if set(row) != {'index', 'origin', 'native_code', 'cli_code'} or row['index'] in indexed:
            raise ValueError('invalid or duplicate diagnostic expectation')
        code = row['native_code']
        if row['origin'] == 'native-rejection' and code in NATIVE_REJECTION_CODES:
            public = 'contract' if code in {'clean_workspace', 'dirty_workspace'} else code
        elif row['origin'] == 'proposal-bound' and code is None:
            public = 'limit'
        else:
            raise ValueError('historical diagnostic expectation requires a checked refusal')
        if public != row['cli_code']:
            raise ValueError('unreviewed native-to-CLI diagnostic mapping')
        indexed[row['index']] = row
    if set(indexed) != {index for index, _, _ in cases}:
        raise ValueError('expectations do not cover the exact historical disagreement corpus')
    return indexed


def cli_refusal(cli, kernel, artifact, request):
    command = [cli, 'verify-ir', artifact, '--edition=2026', '--format=json',
               f'--lean-kernel={kernel}']
    if request is not None:
        command.append(f'--against={request}')
    result = subprocess.run(command, capture_output=True, timeout=70, check=False)
    document = json.loads(result.stdout)
    if result.returncode != 1 or result.stderr or (
        document['format'], document['version'], document['command'], document['outcome'],
        document['result'], len(document['diagnostics'])
    ) != ('qleisli.result', 1, 'verify-ir', 'error', None, 1):
        raise ValueError(f'unexpected verify-ir JSON result for {artifact.name}')
    return document['diagnostics'][0]


def observe(case, directory, cli, runner, kernel):
    index, row, original = case
    artifact, request, empty = write_historical_input(directory, index, row, original)
    command = [runner, kernel, artifact]
    if request is not None:
        command.append(request)
    native = run_decision(command, empty)
    cli_diagnostic = cli_refusal(cli, kernel, artifact, request)
    diagnostic = dict(index=index, origin=native['origin'], native_code=native['native_code'],
                      cli_code=cli_diagnostic['code'])
    return dict(name=original['name'], artifact_sha256=original['artifact_sha256'],
                request_sha256=original['request_sha256'], observed=diagnostic,
                admission_diagnostic_code=native['code'], cli_message=cli_diagnostic['message'])


def infrastructure_controls(pairs, directory, cli, runner):
    index = next(i for i, (_, old) in enumerate(pairs) if old['lean']['accepted'])
    row, original = pairs[index]
    case = (index, row, original)
    wrong_identity = directory / 'wrong-request-digest'
    # A reply with a valid shape and status is still a format failure when its
    # request digest differs. Consume stdin before replying to exercise binding.
    wrong_identity.write_text(
        "#!/bin/sh\ncat >/dev/null\n"
        "printf 'qleisli.native-result 4\\n"
        + '0' * 64 + "\\nerror\\ninvalid_ir\\n'\nexit 1\n"
    )
    wrong_identity.chmod(0o700)
    controls = [
        ('unavailable-checker', directory / 'unavailable-checker', 'io', 'project'),
        # The response is unbound. Treat it as a failed exchange, keeping
        # the input-format code reserved for a *bound* native rejection.
        ('wrong-request-digest', wrong_identity, 'io', 'project'),
    ]
    return [(name, observe(case, directory, cli, runner, executable), code, cli_code)
            for name, executable, code, cli_code in controls]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cli', type=Path, default=ROOT / 'target/debug/qleisli')
    parser.add_argument('--runner', type=Path, default=ROOT / 'target/debug/examples/native_acceptance')
    parser.add_argument('--kernel', type=Path, default=ROOT / 'lean-kernel/.lake/build/bin/qleisli-kernel')
    parser.add_argument('--expectations', type=Path, default=EXPECTATIONS)
    parser.add_argument('--record', type=Path, required=True)
    args = parser.parse_args()
    binaries = {name: getattr(args, name).resolve() for name in ('cli', 'runner', 'kernel')}
    identities = {name: digest(path) for name, path in binaries.items()}
    pairs = historical_pairs()
    cases = disagreement_cases(pairs)
    expected = read_expectations(args.expectations, cases)
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    expected_digest = digest(args.expectations)
    with tempfile.TemporaryDirectory(prefix='qleisli-native-diagnostics-') as temporary:
        directory = Path(temporary)
        with ThreadPoolExecutor(max_workers=4) as pool:
            observations = list(pool.map(lambda case: observe(case, directory, **binaries), cases))
        controls = infrastructure_controls(pairs, directory, binaries['cli'], binaries['runner'])
    failures = []
    for row in observations:
        observed = row['observed']
        want = expected[observed['index']]
        if observed != want or row['admission_diagnostic_code'] != want['cli_code']:
            failures.append(dict(name=row['name'], expected=want, actual=row))
    for name, row, code, cli_code in controls:
        observed = row['observed']
        if name == 'wrong-request-digest' and 'request identity differs' not in row['cli_message']:
            failures.append(dict(name=name, expected='request identity mismatch', actual=row))
        if (observed['origin'], observed['native_code'], row['admission_diagnostic_code'],
                observed['cli_code']) != ('infrastructure', None, code, cli_code):
            failures.append(dict(name=name, actual=row))
    if identities != {name: digest(path) for name, path in binaries.items()} or (
        expected_digest != digest(args.expectations)
        or commit != subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    ):
        raise ValueError('diagnostic inputs changed during replay')
    record = dict(format='qleisli.native-diagnostic-replay', version=1,
                  status='failed' if failures else 'passed', source_commit=commit,
                  native_protocol=NATIVE_PROTOCOL, baseline_sha256=BASELINE_SHA,
                  expectations_sha256=expected_digest, binary_sha256=identities,
                  observations=observations,
                  infrastructure_controls={name: row for name, row, _, _ in controls},
                  failures=failures)
    args.record.mkdir(parents=True, exist_ok=False)
    (args.record / 'results.json').write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(dict(cases=len(observations), failures=len(failures))))
    return 1 if failures else 0


if __name__ == '__main__':
    raise SystemExit(main())
