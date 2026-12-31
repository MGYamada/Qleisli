"""Execute both native regression harnesses and compare their independent reports.

This is a measured subset of native CI, never a substitute for a required suite.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import math
import re
import os
from pathlib import Path
import subprocess
import sys
import time

import native_driver_bundle as bundle
import native_harness
import shadow_driver_setup
from ci_runtime import execution_environment, run_task
from run_native_ci import MANIFEST, ROOT, RUST_CLIENTS, execute, load_tasks, source_binding, verify_coverage


SIDECARS = {
    'lean-finite': {'native-inputs.json'},
    'lean-raw': {'native-inputs.json'} | {f'source-ir/{i}.qirf.json' for i in range(6)},
    'lean-observation': {'native-inputs.json', 'native-observed.json'} |
                        {f'source-ir/{i}.qirf.json' for i in range(5)},
    'lean-raw-completion': {'completion-inputs.json'},
    'lean-branch-function': {'branch-inputs.json', 'branch-observed.json'},
}
ORACLE_COUNTS = {
    'lean-exact': 'independent_matrix_comparisons', 'lean-finite': 'independent_rational_matrix_checks',
    'lean-raw': 'independent_matrices', 'lean-observation': 'independent_operators',
    'lean-raw-completion': 'independent_matrices', 'lean-branch-function': 'exact_original_operators',
    'lean-interference': 'joint_amplitude_comparisons', 'lean-qft': 'direct_path_comparisons',
    'lean-qft-semantic': 'direct_path_comparisons', 'lean-qft-graph': 'graph_path_comparisons',
    'lean-qpe': 'controlled_path_comparisons',
}


def shadow_tasks(tasks, *, manifest_cases=False):
    names = bundle.task_ids(tasks)
    if set(names) != set(bundle.MODULES) or set(names) != set(ORACLE_COUNTS):
        raise ValueError('incomplete native driver inventory')
    selected = []
    for task in tasks:
        if task['id'] in names:
            command, = task['commands']
            if not manifest_cases and task['id'] in {'lean-qft', 'lean-qft-semantic', 'lean-qft-graph', 'lean-qpe'}:
                command = [*command, '--shadow-small']
            if '{record}' not in command:
                command = [*command, '--record', '{record}']
            selected.append(task | {'commands': [command]})
    return selected


def observation(directory, selector, shared_identity=None):
    report = json.loads((directory / 'record.json').read_bytes())
    if report.get('status', 'passed') != 'passed':
        raise ValueError(f'{selector}: failed oracle report')
    commands = report.pop('commands')
    builds = [row for row in commands if 'driver_source_sha256' in row]
    if len(builds) != 1 or builds[0].get('native_driver') != (selector if shared_identity else None):
        raise ValueError(f'{selector}: missing or different driver selection')
    build = builds[0]
    if shared_identity and (build.get('record_sha256'), build.get('executable_sha256')) != shared_identity:
        raise ValueError(f'{selector}: different prepared executable')
    if not report.get('source_sha256') or not build.get('driver_source_sha256') or not build.get('executable_sha256'):
        raise ValueError(f'{selector}: missing source identity')
    comparisons = report.get(ORACLE_COUNTS[selector])
    if type(comparisons) is not int or comparisons <= 0:
        raise ValueError(f'{selector}: missing independent comparisons')
    # Each arm builds different executables. Retain their identities in the
    # original reports; compare the inputs, outcomes and oracle fields.
    bindings = report.get('native_bindings', {})
    for field in ('lean_binary_sha256', 'native_binary_sha256'):
        if field in bindings and bindings[field] != build['executable_sha256']:
            raise ValueError(f'{selector}: native report names a different executable')
    files = {p.relative_to(directory).as_posix(): p for p in directory.rglob('*.json')
             if p != directory / 'record.json'}
    if set(files) != SIDECARS.get(selector, set()):
        raise ValueError(f'{selector}: missing or unexpected companion reports')
    sidecars = {}
    if selector == 'lean-observation':
        observed = json.loads(files.pop('native-observed.json').read_bytes())
        if (set(observed) != {'bindings', 'lean', 'rust'} or 'lean_binary_sha256' not in bindings
                or observed.pop('bindings') != bindings or not observed['lean'] or not observed['rust']):
            raise ValueError(f'{selector}: inconsistent companion observations or bindings')
        sidecars['native-observed.json'] = observed
    sidecars.update({name: native_harness.digest(path) for name, path in files.items()})
    for field in ('lean_binary_sha256', 'native_binary_sha256', 'rust_binary_sha256'):
        bindings.pop(field, None)
    return dict(source=build['driver_source_sha256'], oracle=report, sidecars=sidecars)


def measured_seconds(row):
    value = row['seconds']
    if type(value) not in (float, int) or not math.isfinite(value) or value < 0:
        raise ValueError('invalid command timing')
    return value


def compilation_times(commands, expected):
    durations = {}
    for compiler, phase in (('lean', 'lean_compile'), ('leanc', 'c_compile_and_link')):
        rows = [r for r in commands if r.get('command', [])[:3] == ['lake', 'env', compiler]
                and '--version' not in r['command']]
        if len(rows) != int(expected) or any(r.get('exit') != 0 for r in rows):
            raise ValueError('missing, failed or unexpected driver compilation')
        durations[phase] = sum(measured_seconds(row) for row in rows)
    return durations


def paired_observation(directory, selector, shared_identity, timings, *, manifest_cases=False):
    """Compare actual inputs and every process outcome, including unreported cases."""
    result = observation(directory, selector, shared_identity)
    commands = json.loads((directory / 'record.json').read_bytes())['commands']
    build, = [row for row in commands if 'driver_source_sha256' in row]
    seconds = timings[selector] = compilation_times(commands, shared_identity is None)
    traces = [row for row in commands if 'trace' in row]
    expected = ['lean', 'rust'] if selector in RUST_CLIENTS else ['lean']
    if [row['trace'] for row in traces] != expected:
        raise ValueError(f'{selector}: missing, extra or out-of-order process trace')
    trace = directory / 'trace'
    actual = {p.name: native_harness.digest(p) for p in trace.iterdir()}
    source = bundle.generate(selector, shadow_small=not manifest_cases).encode()
    if result['source'] != bundle.digest(source) or (trace / 'Main.lean').read_bytes() != source:
        raise ValueError(f'{selector}: original generated source differs')
    files = {'Main.lean': result['source']}
    bindings = json.loads((directory / 'record.json').read_bytes()).get('native_bindings', {})
    for row in traces:
        if type(row['exit']) is not int or row['exit'] != 0:
            raise ValueError(f'{selector}: failed driver or oracle execution')
        recorded = row['files']
        if row['trace'] == 'lean':
            if (set(recorded) != {'stdin', 'stdout', 'stderr'}
                    or row['command'][1:] != ([selector] if shared_identity else [])
                    or Path(row['command'][0]).name != 'native-test'
                    or row['executable_sha256'] != build['executable_sha256']):
                raise ValueError(f'{selector}: wrong Lean process or incomplete I/O')
            for prefix in ('native', 'lean'):
                for stream, key in [('stdin', 'input'), ('stdout', 'stdout'), ('stderr', 'stderr')]:
                    if bindings.get(f'{prefix}_{key}_sha256', recorded[stream]) != recorded[stream]:
                        raise ValueError(f'{selector}: inconsistent native {stream} binding')
            seconds['lean_execution'] = measured_seconds(row)
        else:
            required = {'Cargo.toml', 'Cargo.lock', 'main.rs', 'rust.stdout', 'rust.stderr'}
            originals = [value for key, value in result['sidecars'].items() if key.startswith('source-ir/')]
            included = [value for key, value in recorded.items() if re.fullmatch(r'source-[0-9]+[.]qirf', key)]
            if (row['command'] != ['cargo', 'run', '--offline', '--quiet']
                    or row['binary'] != RUST_CLIENTS[selector] or not required <= recorded.keys()
                    or len(recorded) != len(required) + len(included) or sorted(originals) != sorted(included)
                    or bindings.get('rust_binary_sha256', row['executable_sha256']) != row['executable_sha256']
                    or bindings.get('rust_stdout_sha256', recorded['rust.stdout']) != recorded['rust.stdout']):
                raise ValueError(f'{selector}: inconsistent Rust oracle inputs or outcome')
            seconds['cargo_build_and_run'] = measured_seconds(row)
        files.update(recorded)
    if files != actual:
        raise ValueError(f'{selector}: missing, changed or extra process trace files')
    result['trace'] = files
    return result


def compare(output, first, workers, report, *, overlap=False, manifest_cases=False):
    if (bundle.ENVIRONMENT | {native_harness.BUILD_ENV, native_harness.TRACE_ENV}) & os.environ.keys():
        raise ValueError('the paired runner owns its fresh driver selection')
    environment = execution_environment() | {
        'QLEISLI_KERNEL': str((ROOT / 'lean-kernel/.lake/build/bin/qleisli-kernel').resolve())}
    expected_head = os.environ.get('GITHUB_SHA')
    binding = source_binding(ROOT, expected_head, environment)
    inventory = load_tasks(MANIFEST)
    tasks = shadow_tasks(inventory, manifest_cases=manifest_cases)
    manifest = native_harness.digest(MANIFEST)
    report.update(case_profile='manifest' if manifest_cases else 'small-qubit', binding=binding,
                  manifest_sha256=manifest, expected_ids=[t['id'] for t in tasks])
    if manifest_cases:
        report.update(format='qleisli.native-driver-coverage', version=1, release_authority=False,
                      timing_qualification=False,
                      omitted_ids=[t['id'] for t in inventory if t['id'] not in report['expected_ids']])
    build_path = output / 'native-build.json'
    report['library_commands'] = []
    prepared = time.monotonic()
    native_harness.prepare(build_path, report['library_commands'])
    report['library_seconds'] = time.monotonic() - prepared
    host = dict(id='host-build', commands=[['cargo', 'build', '--locked', '--bin', 'qleisli']])
    report['host_build'] = run_task(host, ROOT, output / 'host-build', 900, environment)
    if report['host_build']['status'] != 'passed':
        raise ValueError('host build failed; see host-build/command.log')
    bound_environment = environment | {native_harness.BUILD_ENV: str(build_path)}
    observations = {}
    for mode in (first, 'standalone' if first == 'shared' else 'shared'):
        directory = output / mode
        directory.mkdir()
        started = time.monotonic()
        arm = report['arms'][mode] = dict(status='running', preparation_seconds=0)
        drivers = None
        shared_identity = None

        def prepare():
            nonlocal shared_identity
            arm['preparation_commands'] = []
            built = bundle.prepare(directory / 'drivers', report['expected_ids'],
                                   arm['preparation_commands'], build_path, shadow_small=not manifest_cases)
            arm['compilation_seconds'] = compilation_times(arm['preparation_commands'], True)
            prepared = json.loads(built[0].read_bytes())
            if set(prepared['drivers']) != set(report['expected_ids']):
                raise ValueError('incomplete prepared bundle')
            shared_identity = (built[1], prepared['binary']['sha256'])
            return built

        def parallel(target):
            return shadow_driver_setup.overlap(ROOT, directory, target, workers,
                                               bound_environment, arm, prepare)

        concurrent = mode == 'shared' and overlap
        if mode == 'shared' and not concurrent:
            drivers = prepare()
            arm['preparation_seconds'] = time.monotonic() - started
        arm['rust_dependency_targets'] = 1 if mode == 'shared' else len(RUST_CLIENTS)
        arm['tasks'] = execute(tasks, ROOT, directory, workers, 900, bound_environment, drivers,
                               trace_drivers=True, prepare_shared=parallel if concurrent else None)
        arm['elapsed_seconds'] = time.monotonic() - started
        verify_coverage(dict(binding=binding, manifest_sha256=manifest, tasks=arm['tasks']),
                        tasks, binding, manifest)
        arm['process_seconds'] = {}
        observations[mode] = {name: paired_observation(directory / name, name, shared_identity,
                                                       arm['process_seconds'], manifest_cases=manifest_cases)
                              for name in report['expected_ids']}
        if concurrent:
            shadow_driver_setup.verify(ROOT, directory, RUST_CLIENTS, arm['dependency_inputs'])
        arm['oracle_comparisons'] = {name: observed['oracle'][ORACLE_COUNTS[name]]
                                     for name, observed in observations[mode].items()}
        arm['observations_sha256'] = {
            name: bundle.digest(json.dumps(observed, sort_keys=True).encode())
            for name, observed in observations[mode].items()}
        arm['status'] = 'executed'
    native_harness.validate(build_path)
    if (source_binding(ROOT, expected_head, environment)
            != binding or native_harness.digest(MANIFEST) != manifest):
        raise ValueError('comparison source, tools or task manifest changed')
    report['mismatches'] = [name for name in report['expected_ids']
                            if observations['standalone'][name] != observations['shared'][name]]
    if report['mismatches']:
        raise ValueError('unequal driver inputs or oracle reports: ' + ', '.join(report['mismatches']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--first', choices=('standalone', 'shared'), default='standalone')
    parser.add_argument('--workers', type=int, choices=(1, 2, 4), default=1,
                        help='identical worker count for both arms of the comparison')
    variant = parser.add_mutually_exclusive_group()
    variant.add_argument('--overlap', action='store_true',
                         help='build fresh Rust dependencies alongside the shared Lean driver')
    variant.add_argument('--manifest-cases', action='store_true',
                         help='check the original eleven driver suites for coverage only, outside timing comparisons')
    args = parser.parse_args()
    if args.overlap and args.workers == 1:
        parser.error('--overlap requires at least two workers')
    output = args.output.resolve()
    if output.is_relative_to(ROOT) or output.exists():
        parser.error('select a fresh output directory outside the checkout')
    output.mkdir(parents=True)
    report = dict(format='qleisli.native-driver-shadow', version=2, status='failed',
                  first=args.first, workers=args.workers, arms={},
                  run_id=os.environ.get('GITHUB_RUN_ID'), attempt=os.environ.get('GITHUB_RUN_ATTEMPT'))
    try:
        if args.overlap:
            report['format'] = 'qleisli.native-driver-overlap'
            report['version'] = 1
        compare(output, args.first, args.workers, report, overlap=args.overlap, manifest_cases=args.manifest_cases)
        report['status'] = 'matched'
    except (KeyError, OSError, ValueError, TypeError, RuntimeError, subprocess.SubprocessError) as exc:
        report['error'] = str(exc)
        print(exc, file=sys.stderr)
    (output / 'comparison.json').write_text(json.dumps(report, indent=2) + '\n')
    return int(report['status'] != 'matched')


if __name__ == '__main__':
    sys.exit(main())
