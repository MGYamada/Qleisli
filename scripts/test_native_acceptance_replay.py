#!/usr/bin/env python3
"""Replay the retained 799 original pairs through native AcceptedProgram.

The optional coefficient comparison also checks explicit admission and inclusion. A successful process
must have created the new native handle; crashes/transport failures never count
as semantic rejection. The original files and decisions remain immutable.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'tests/fixtures/verification_v029/equivalence'
BASELINE_SHA = '3b5f3bf8d5d7311114b302bfe78e3eb0ec76ef4700af6b8fe4cf339bf6d1c699'


OUTCOME_HEADER = 'qleisli.native-acceptance-outcome 1'
NATIVE_PROTOCOL = 4
NATIVE_REJECTION_CODES = {
    'format', 'invalid_ir', 'contract', 'limit', 'clean_workspace', 'dirty_workspace',
    'decoded_view', 'coefficient_domain',
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def is_code(code):
    return code.isascii() and code.replace('_', '').isalnum()


def decision(returncode, output, empty_input):
    if not output.endswith('\n') or output.count('\n') != 1:
        raise ValueError('invalid outcome framing')
    header, protocol, *outcome = output[:-1].split('\t')
    if header != OUTCOME_HEADER or protocol != str(NATIVE_PROTOCOL):
        raise ValueError('unknown runner outcome or native protocol')
    match returncode, outcome:
        case 0, ['native-accept'] if not empty_input:
            return True, 'native-accept', None, None
        case 1, ['native-rejection', native_code, code] if not empty_input:
            if native_code in NATIVE_REJECTION_CODES and is_code(code):
                return False, 'native-rejection', native_code, code
        case 1, ['proposal-bound', 'limit'] if empty_input:
            return False, 'proposal-bound', None, 'limit'
        case 2, ['infrastructure', code] if is_code(code):
            return None, 'infrastructure', None, code
    raise ValueError('runner outcome disagrees with the process status or input')


def run_decision(command, empty_input, timeout=70):
    try:
        result = subprocess.run(command, capture_output=True, timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return dict(accepted=None, origin='infrastructure', code='timeout', native_code=None,
                    returncode=None, response='', stderr='')
    except OSError as error:
        return dict(accepted=None, origin='infrastructure', code='io', native_code=None,
                    returncode=None, response='', stderr=str(error))
    output = result.stdout.decode('utf-8', errors='replace')
    stderr = result.stderr.decode('utf-8', errors='replace')
    try:
        accepted, origin, native_code, code = decision(result.returncode, output, empty_input)
    except ValueError:
        accepted, origin, native_code, code = None, 'infrastructure', None, 'runner-protocol'
    return dict(accepted=accepted, origin=origin, code=code, native_code=native_code,
                returncode=result.returncode, response=output[:2048], stderr=stderr[:2048])


def historical_pairs():
    if digest(BASE / 'results.json') != BASELINE_SHA:
        raise ValueError('original decision record changed')
    baseline = json.loads((BASE / 'results.json').read_bytes())
    if digest(BASE / 'inputs.jsonl.gz') != baseline['inputs_sha256']:
        raise ValueError('original input archive changed')
    with gzip.open(BASE / 'inputs.jsonl.gz', 'rt') as source:
        inputs = [json.loads(line) for line in source]
    observations = baseline['observations']
    if len(inputs) != 799 or len(observations) != 799:
        raise ValueError('original 799 pairs required')
    return list(zip(inputs, observations, strict=True))


def write_historical_input(directory, index, row, original):
    if row['name'] != original['name'] or original['rust']['accepted'] != original['lean']['accepted']:
        raise ValueError('unaligned original decisions')
    artifact = base64.b64decode(row['artifact'], validate=True)
    if hashlib.sha256(artifact).hexdigest() != original['artifact_sha256']:
        raise ValueError('artifact identity differs')
    artifact_path = directory / f'{index}.qirf'
    artifact_path.write_bytes(artifact)
    request_path = None
    if row['request'] is not None:
        request = base64.b64decode(row['request'], validate=True)
        if hashlib.sha256(request).hexdigest() != original['request_sha256']:
            raise ValueError('request identity differs')
        request_path = directory / f'{index}.request'
        request_path.write_bytes(request)
    elif original['request_sha256'] is not None:
        raise ValueError('request presence differs')
    return artifact_path, request_path, not artifact or row['request'] == ''


def coefficient_decisions(command, empty_input, expected):
    decisions = {}
    for field, selector in (('R_3', '--paradigm=R_3'), ('R_infty', '--paradigm=R_infty')):
        decisions[field] = run_decision([command[0], selector, *command[1:]], empty_input)
    if expected:
        decisions['R_3-inclusion'] = run_decision([command[0], '--r3-inclusion', *command[1:]], empty_input)
    return dict(decisions=decisions, matched=all(row['accepted'] is expected for row in decisions.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', type=Path, default=ROOT/'lean-kernel/.lake/build/bin/qleisli-kernel')
    parser.add_argument('--runner', type=Path, default=ROOT/'target/debug/examples/native_acceptance')
    parser.add_argument('--record', type=Path, required=True)
    parser.add_argument('--coefficient-paradigms', action='store_true',
                        help='check both explicit domains and include the originally accepted pairs')
    args = parser.parse_args()
    kernel, runner = args.kernel.resolve(), args.runner.resolve()
    pairs = historical_pairs()
    sources = sorted({p for base in ['src', 'lean-kernel'] for p in (ROOT/base).rglob('*')
                      if p.suffix in {'.rs', '.lean'} and '.lake' not in p.parts}
                     | {ROOT/'examples/native_acceptance.rs', Path(__file__).resolve(),
                        ROOT/'lean-kernel/lean-toolchain', ROOT/'Cargo.toml', ROOT/'Cargo.lock'})
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    binding = {str(p.relative_to(ROOT)): digest(p) for p in sources}
    binaries = {'kernel': digest(kernel), 'runner': digest(runner)}
    args.record.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix='qleisli-native-replay-') as directory:
        directory = Path(directory)

        def run(indexed_pair):
            i, (row, old) = indexed_pair
            artifact_path, request_path, empty_input = write_historical_input(directory, i, row, old)
            command = [str(runner), str(kernel), str(artifact_path)]
            if request_path is not None:
                command.append(str(request_path))
            expected = old['lean']['accepted']
            metadata = dict(index=i, name=row['name'], expected=expected,
                            artifact_sha256=old['artifact_sha256'], request_sha256=old['request_sha256'])
            if args.coefficient_paradigms:
                return dict(metadata, **coefficient_decisions(command, empty_input, expected))
            observed = run_decision(command, empty_input)
            return dict(metadata, matched=observed['accepted'] is expected, **observed)

        with ThreadPoolExecutor(max_workers=4) as pool:
            rows = list(pool.map(run, enumerate(pairs)))
    if commit != subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip():
        raise ValueError('checkout changed during replay')
    if binding != {str(p.relative_to(ROOT)): digest(p) for p in sources}:
        raise ValueError('sources changed during replay')
    if binaries != {'kernel': digest(kernel), 'runner': digest(runner)}:
        raise ValueError('binaries changed during replay')
    failures = [row for row in rows if not row['matched']]
    summary = dict(pairs=len(rows), failures=len(failures))
    kind, version = 'qleisli.native-acceptance-replay', 2
    if args.coefficient_paradigms:
        kind, version = 'qleisli.native-coefficient-replay', 1
        for domain in ('R_3', 'R_infty', 'R_3-inclusion'):
            checks = [row['decisions'][domain] for row in rows if domain in row['decisions']]
            summary[domain] = dict(accepted=sum(row['accepted'] is True for row in checks),
                                   rejected=sum(row['accepted'] is False for row in checks),
                                   proposal_bound_rejections=sum(row['origin'] == 'proposal-bound' for row in checks),
                                   infrastructure_failures=sum(row['accepted'] is None for row in checks))
    else:
        summary.update(accepted=sum(row['accepted'] is True for row in rows),
                       rejected=sum(row['accepted'] is False for row in rows),
                       proposal_bound_rejections=sum(row['origin'] == 'proposal-bound' for row in rows))
    report = dict(format=kind, version=version, source_commit=commit, native_protocol=NATIVE_PROTOCOL,
                  status='failed' if failures else 'passed', baseline_sha256=BASELINE_SHA,
                  source_sha256=binding, binary_sha256=binaries, summary=summary, observations=rows)
    (args.record/'results.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report['summary']))
    return 1 if failures else 0


if __name__ == '__main__':
    raise SystemExit(main())
