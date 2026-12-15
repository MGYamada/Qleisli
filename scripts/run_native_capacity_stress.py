#!/usr/bin/env python3
"""Record only explicitly authorized historical #278 cases, one at a time.

The operator must review the bounded controls and obtain permission first.
Run from a clean checkout with a previously built and audited local checker.
A failed historical assertion remains a failure even at a reviewed limit.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from check_native_capacity_dispositions import ISSUE_TESTS, LEDGER, ROOT, SCANNED, check

KERNEL = ROOT / 'lean-kernel/.lake/build/bin/qleisli-kernel'


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def output(*command, cwd=ROOT):
    return subprocess.check_output(command, text=True, cwd=cwd).strip()


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def save(path, record):
    with path.open('x') as stream:
        json.dump(record, stream, indent=2)
        stream.write('\n')


def now():
    return datetime.datetime.now(datetime.UTC).isoformat()


def stable(commit, inputs):
    require(output('git', 'rev-parse', 'HEAD') == commit, 'source commit changed')
    require(not output('git', 'status', '--porcelain'), 'checkout must stay clean')
    for path, expected in inputs.items():
        require(digest(path) == expected, f'changed input: {path}')


def build(rows):
    command = ['cargo', 'test', '--locked', '--offline', '--no-run', '--message-format=json']
    targets = {Path(row['historical'].split('::')[0]).stem for row in rows}
    for target in sorted(targets):
        command.extend(['--test', target])
    records = [json.loads(line) for line in output(*command).splitlines()]
    binaries = [record for record in records if record.get('executable')]
    cli, = [Path(r['executable']) for r in binaries if r['target']['name'] == 'qleisli'
            and not r['profile']['test']]
    tests = {r['target']['name']: Path(r['executable']) for r in binaries if r['profile']['test']}
    require(set(tests) == targets, 'unexpected test targets')
    return cli, tests


def run_case(command, log):
    require(shutil.disk_usage(log.parent).free >= 3 << 30, 'insufficient free space')
    started = time.monotonic()
    with log.open('xb') as stream:
        child = subprocess.Popen(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT,
                                 start_new_session=True)
        try:
            while True:
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    child.returncode = os.waitstatus_to_exitcode(status)
                    break
                require(time.monotonic() - started < 600, 'stress harness deadline')
                require(shutil.disk_usage(log.parent).free >= 3 << 30, 'insufficient free space')
                time.sleep(0.25)
        finally:
            if child.returncode is None:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                child.wait()
    return dict(returncode=child.returncode, seconds=round(time.monotonic() - started, 3),
                cpu_user=usage.ru_utime, cpu_system=usage.ru_stime,
                peak_rss_bytes=usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--authorized-case', type=int, action='append', required=True,
                        choices=range(1, len(ISSUE_TESTS) + 1), help='one approved #278 row, repeatable')
    parser.add_argument('--audited-kernel-sha256', required=True)
    parser.add_argument('--record', type=Path, required=True, help='new directory outside the checkout')
    args = parser.parse_args()
    cases = args.authorized_case
    require(sys.platform in ('darwin', 'linux'), 'requires Darwin or Linux wait4 accounting')
    require(len(set(cases)) == len(cases), 'duplicate case')
    out = args.record.resolve()
    require(not out.is_relative_to(ROOT), 'record outside the checkout')
    commit = output('git', 'rev-parse', 'HEAD')
    inputs = {KERNEL: args.audited_kernel_sha256}
    stable(commit, inputs)
    require(Path(os.environ['QLEISLI_KERNEL']).resolve(strict=True) == KERNEL.resolve(strict=True),
            'select the local audited checker explicitly')
    errors = check()
    require(not errors, errors)
    ledger = json.loads((ROOT / LEDGER).read_text())
    by_name = {row['issue_name']: row for row in ledger['cases']}
    rows = [by_name[ISSUE_TESTS[i - 1]] for i in cases]
    out.mkdir()
    with (out / 'preflight.log').open('xb') as log:
        subprocess.run(['lake', '--no-build', 'build'], cwd=ROOT / 'lean-kernel',
                       stdout=log, stderr=subprocess.STDOUT, check=True)
        subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', 'Audit.lean'],
                       cwd=ROOT / 'lean-kernel', stdout=log, stderr=subprocess.STDOUT, check=True)
    stable(commit, inputs)
    cli, binaries = build(rows)
    sources = [ROOT / name for name in (*SCANNED, LEDGER, 'tests/common/mod.rs')]
    inputs.update({p: digest(p) for p in [*sources, *binaries.values(), cli, out / 'preflight.log']})
    commands = []
    for row in rows:
        path, name = row['historical'].split('::')
        binary = binaries[Path(path).stem]
        select = [str(binary), '--ignored', '--exact', name]
        listing = output(*select, '--list').splitlines()
        require(listing == [name + ': test', '', '1 test, 0 benchmarks'], f'wrong selection: {listing}')
        commands.append([*select, '--nocapture', '--test-threads=1'])
    save(out / 'inputs.json', dict(commit=commit, tree=output('git', 'rev-parse', 'HEAD^{tree}'),
         host=platform.platform(), rust=output('rustc', '-Vv'), cargo=output('cargo', '-V'),
         lean=output('lake', 'env', 'lean', '--version', cwd=ROOT / 'lean-kernel'),
         kernel=str(KERNEL), cli=str(cli), started=now(), cases=cases,
         sha256={str(k): v for k, v in inputs.items()}))
    records = []
    for index, row, command in zip(cases, rows, commands, strict=True):
        stable(commit, inputs)
        log = out / f'{index:02}.log'
        start = now()
        print(start, index, row['historical'], flush=True)
        stats = run_case(command, log)
        stable(commit, inputs)
        lines = log.read_text(errors='replace').splitlines()
        passed = (stats['returncode'] == 0 and lines.count('running 1 test') == 1
                  and f'test {command[3]} ... ok' in lines
                  and any(line.startswith('test result: ok. 1 passed; 0 failed; 0 ignored;')
                          for line in lines))
        record = dict(index=index, case=row['historical'], dimensions=row['dimensions'],
                      command=command, start=start, end=now(), log=log.name, log_sha256=digest(log),
                      passed=passed, **stats)
        save(out / f'{index:02}.json', record)
        records.append(record)
        print(index, 'pass' if passed else 'FAIL', stats, flush=True)
        require(stats['returncode'] in (0, 101), 'unexpected process failure')
    save(out / 'results.json', records)
    return int(not all(record['passed'] for record in records))


if __name__ == '__main__':
    raise SystemExit(main())
