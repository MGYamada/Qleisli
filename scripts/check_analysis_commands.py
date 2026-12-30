#!/usr/bin/env python3
"""Compare standalone QLT, QDB and QCP with the driver on the same native checker.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / 'tests/fixtures/authoring_sessions/analysis-v033'


def fixture_expectations():
    # Historical command strings are data only. The live commands below are fixed.
    history = json.loads((ROOT / 'tests/fixtures/authoring_sessions/analysis-v033/before.json').read_bytes())
    initial = [(entry['args'][0], entry['exit']) for entry in history]
    if initial != [('check', 0), ('test', 2), ('profile', 2)]:
        raise SystemExit(f'Unexpected initial analysis command outcomes: {initial!r}')
    manifests = [
        ROOT / 'tests/fixtures/authoring_sessions/analysis-v033/first-source/Qlirgo.toml',
        ROOT / 'tests/fixtures/authoring_sessions/analysis-v033/simulation/Qlirgo.toml',
    ]
    for manifest in manifests:
        if tomllib.loads(manifest.read_text(encoding='utf-8'))['qrate']['edition'] != '2026':
            raise SystemExit(f'Unexpected analysis fixture edition: {manifest}')
    return {
        'first-source': [
            ROOT / 'tests/fixtures/authoring_sessions/analysis-v033/first-source/tests/echo.qlt',
            ROOT / 'tests/fixtures/authoring_sessions/analysis-v033/first-source/tests/nested/static.qlt',
        ],
        'simulation': [
            ROOT / 'tests/fixtures/authoring_sessions/analysis-v033/simulation/tests/protocols.qlt',
        ],
    }


def main():
    suites = fixture_expectations()
    if not os.environ.get('QLEISLI_KERNEL'):
        raise SystemExit('Select the matching checker with QLEISLI_KERNEL')
    kernel = Path(os.environ['QLEISLI_KERNEL']).resolve(strict=True)
    driver = Path(os.environ.get('QLEISLI_BIN', ROOT / 'target/debug/qleisli')).resolve(strict=True)
    tools = Path(os.environ.get('QLEISLI_ANALYSIS_BIN', ROOT / 'bin')).resolve(strict=True)
    example = CASES.parent / 'analysis-v035/first-source'
    current = CASES.parent / 'analysis-v036/first-source'
    cases = [
        ('qdb', 'debug', current, ['--entry=main::crossed', '--claim=I', '--exact'],
         {'status': 'counterexample', 'assurance': 'exact_comparison'}),
        ('qcp', 'profile', current, ['--entry=main::distant', '--target=clifford-t-line'],
         {'target_t_count': 1, 'controls': 1}),
        ('qlt', 'test', current, [], {'passed': 8}),
        ('qlt', 'test', current, ['--doc'], {'passed': 1}),
        ('qdb', 'debug', example, ['--entry=main::hh', '--claim=I'], {'status': 'inconclusive'}),
        ('qcp', 'profile', example, ['--entry=main::hct', '--target=clifford-t'], {'target_t_count': 1}),
        ('qlt', 'test', 'first-source', [], {'passed': 2}),
        ('qlt', 'test', 'simulation', [], {'passed': 2}),
        ('qcp', 'profile', 'first-source', ['--entry=main::shared'],
         {'primitive_operations': 4, 'stored_primitive_operations': 2}),
        ('qcp', 'profile', 'first-source', ['--entry=main::flip', '--nat=n=0'],
         {'primitive_operations': 0, 'iterations': 0}),
    ]
    with tempfile.TemporaryDirectory() as empty:
        environment = dict(os.environ, PATH=empty, QLEISLI_KERNEL=str(kernel))
        for tool, command, folder, options, expected in cases:
            arguments = [CASES / folder, *options, '--format=json']
            reports = []
            for prefix in ([driver, command], [tools / tool]):
                result = subprocess.run([*prefix, *arguments], cwd=empty, env=environment,
                                        capture_output=True, timeout=60)
                if result.returncode != 0 or result.stderr:
                    raise SystemExit(f'Failed analysis command: {result!r}')
                reports.append(result.stdout)
            if reports[0] != reports[1]:
                raise SystemExit(f'Different standalone and driver reports for {tool} {arguments!r}')
            report = json.loads(reports[0])
            if (report['tool'] != tool or report['outcome'] != 'ok'
                    or any(report['result'][k] != v for k, v in expected.items())):
                raise SystemExit(f'Unexpected {tool} observation: {report!r}')
            if tool == 'qlt':
                files = list(dict.fromkeys(case['file'] for case in report['result']['cases']))
                if folder == current:
                    paths = ['main.qli'] if '--doc' in options else ['tests/cost.qlt']
                else:
                    paths = [p.relative_to(CASES / folder).as_posix() for p in suites[folder]]
                if files != paths:
                    raise SystemExit(f'Unexpected test discovery order: {files!r}')
            print(tool, folder, *options, "matched the driver")


if __name__ == '__main__':
    main()
