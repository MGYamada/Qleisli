"""Scheduling must retain the pre-#206 commands and fail closed."""

import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch
import run_native_ci
import shadow_native_drivers as shadow
import shadow_driver_setup as setup

sys.dont_write_bytecode = True
from run_native_ci import MANIFEST, ROOT, execute, execution_environment, launch_command, load_tasks, select_tasks, source_binding, verify_coverage


class NativeCI(unittest.TestCase):
    def test_shadow_uses_the_full_inventory_and_limits_only_the_four_affected_commands(self):
        tasks = load_tasks(MANIFEST)
        selected = shadow.shadow_tasks(tasks)
        self.assertEqual({t['id'] for t in selected}, set(shadow.bundle.MODULES))
        for task in selected:
            original = next(t['commands'][0] for t in tasks if t['id'] == task['id'])
            expected = list(original)
            if task['id'] in {'lean-qft', 'lean-qft-semantic', 'lean-qft-graph', 'lean-qpe'}:
                expected.append('--shadow-small')
            if '{record}' not in original:
                expected.extend(['--record', '{record}'])
            self.assertEqual(task['commands'][0], expected)
            self.assertNotIn('--shadow-small', original)
        with self.assertRaisesRegex(ValueError, 'incomplete'):
            shadow.shadow_tasks([t for t in tasks if t['id'] != 'lean-qft-semantic'])

    def test_manifest_coverage_uses_original_arguments_without_shortening(self):
        inventory = load_tasks(MANIFEST)
        original = {t['id']: t['commands'][0] for t in inventory}
        selected = shadow.shadow_tasks(inventory, manifest_cases=True)
        self.assertEqual(len(selected), 11)
        self.assertEqual({t['id'] for t in selected}, set(shadow.bundle.MODULES))
        for task in selected:
            command = original[task['id']]
            self.assertEqual(task['commands'], [command if '{record}' in command else
                                                 [*command, '--record', '{record}']])
            self.assertNotIn('--shadow-small', task['commands'][0])
        narrowed = copy.deepcopy(inventory)
        next(t for t in narrowed if t['id'] == 'lean-qft')['commands'][0].append('--shadow-small')
        with self.assertRaisesRegex(ValueError, 'manifest command changed'):
            shadow.shadow_tasks(narrowed, manifest_cases=True)

    def test_shadow_generates_only_small_circuits_and_binds_the_same_source(self):
        import test_lean_qft as qft
        import test_lean_qft_graph as graph
        import test_lean_qpe as qpe

        def bounded(function, *limits):
            def build(*sizes, **options):
                for size, limit in zip(sizes, limits):
                    self.assertGreater(size, 0)
                    self.assertLessEqual(size, limit)
                return function(*sizes, **options)
            return build

        with patch.object(qft, 'template', bounded(qft.template, 3)):
            for semantic in (False, True):
                name = 'lean-qft-semantic' if semantic else 'lean-qft'
                cases = qft.driver_cases(semantic, semantic, shadow_small=True)[0]
                self.assertEqual({width for width, _, _ in cases}, {0, 1, 2, 3})
                self.assertEqual(shadow.bundle.generate(name, shadow_small=True),
                                 qft.driver_source(cases, semantic))
        with patch.object(graph, 'case', bounded(graph.case, 3)):
            cases = graph.suite(shadow_small=True)
            self.assertEqual({item['width'] for _, item, _, _ in cases}, {1, 2, 3})
            self.assertEqual(shadow.bundle.generate('lean-qft-graph', shadow_small=True),
                             graph.driver_source(cases))
        with patch.object(qpe, 'base', bounded(qpe.base, 2, 3)):
            cases = qpe.suite(shadow_small=True)
            self.assertEqual({(item['n'], item['m']) for _, item, accepted in cases if accepted},
                             {(n, m) for n in (1, 2) for m in (1, 2, 3)})
            self.assertEqual(shadow.bundle.generate('lean-qpe', shadow_small=True),
                             qpe.driver_source(cases))
        self.assertEqual(qpe.quantum_checks(shadow_small=True)['largest_oracle_vector'], 32)

    def test_shadow_compares_observations_and_refuses_unexecuted_or_wrong_driver(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            driver = dict(driver_source_sha256='src', executable_sha256='exe')
            report = dict(commands=[driver], source_sha256={'file': 'sha'}, independent_matrix_comparisons=2)
            def observe(identity=None):
                (directory / 'record.json').write_text(json.dumps(report))
                return shadow.observation(directory, 'lean-exact', identity)
            baseline = observe()
            with self.assertRaisesRegex(ValueError, 'selection'):
                observe(('bundle', 'shared'))
            driver.update(native_driver='lean-exact', record_sha256='bundle', executable_sha256='shared')
            self.assertEqual(observe(('bundle', 'shared')), baseline)
            with self.assertRaisesRegex(ValueError, 'executable'):
                observe(('stale', 'shared'))
            report['independent_matrix_comparisons'] = 3
            self.assertNotEqual(observe(('bundle', 'shared')), baseline)
            report['independent_matrix_comparisons'] = 0
            with self.assertRaisesRegex(ValueError, 'independent'):
                observe(('bundle', 'shared'))

    def test_shadow_observation_verifies_each_binary_and_compares_actual_outcomes(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            selector = 'lean-observation'
            for name in shadow.SIDECARS[selector]:
                path = root / name
                path.parent.mkdir(exist_ok=True)
                path.write_text('[]')
            driver = dict(driver_source_sha256='source', executable_sha256='standalone')
            bindings = dict(lean_binary_sha256='standalone', lean_stdout_sha256='stdout')
            observed = dict(bindings=bindings, lean=[1], rust={'case': True})
            def read(identity=None):
                (root / 'record.json').write_text(json.dumps(dict(commands=[driver],
                    source_sha256={'input': 'hash'}, independent_operators=1, native_bindings=bindings)))
                (root / 'native-observed.json').write_text(json.dumps(observed))
                return shadow.observation(root, selector, identity)
            standalone = read()
            driver.update(native_driver=selector, record_sha256='record', executable_sha256='shared')
            bindings['lean_binary_sha256'] = 'shared'
            shared = ('record', 'shared')
            self.assertEqual(standalone, read(shared))
            observed['lean'] = [2]
            self.assertNotEqual(standalone, read(shared))
            observed['bindings'] = bindings | {'lean_stdout_sha256': 'other'}
            with self.assertRaisesRegex(ValueError, 'inconsistent'):
                read(shared)
            bindings['lean_binary_sha256'] = 'other-executable'
            with self.assertRaisesRegex(ValueError, 'different executable'):
                read(shared)

    def test_paired_trace_binds_actual_input_stdout_stderr_and_execution(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            trace = root / 'trace'
            trace.mkdir()
            source = b'example generated driver'
            (trace / 'Main.lean').write_bytes(source)
            binary = root / 'native-test'
            binary.write_text('#!/bin/sh\ncat\nprintf diagnostic >&2\n')
            binary.chmod(0o755)
            driver = dict(driver_source_sha256=shadow.bundle.digest(source),
                          executable_sha256=shadow.native_harness.digest(binary),
                          native_driver='lean-interference', record_sha256='bundle')
            selected = shadow.native_harness.Driver(binary, driver['native_driver'])
            commands = [driver]
            with patch.dict(os.environ, {shadow.native_harness.TRACE_ENV: str(trace)}):
                result = shadow.native_harness.run_driver(selected, commands, payload='whole packet', timeout=5)
            self.assertEqual(result.stdout, 'whole packet')
            self.assertEqual(result.stderr, 'diagnostic')
            report = dict(commands=commands, source_sha256={'file': 'sha'}, joint_amplitude_comparisons=2)
            def observe(manifest_cases=False):
                (root / 'record.json').write_text(json.dumps(report))
                with patch.object(shadow.bundle, 'generate', return_value=source.decode()) as generate:
                    observed = shadow.paired_observation(root, 'lean-interference',
                        ('bundle', driver['executable_sha256']), {}, manifest_cases=manifest_cases)
                    generate.assert_called_once_with('lean-interference', shadow_small=not manifest_cases)
                    return observed
            self.assertEqual(set(observe()['trace']), {'stdin', 'stdout', 'stderr', 'Main.lean'})
            self.assertEqual(observe(True), observe())
            for path in trace.iterdir():
                original = path.read_bytes()
                path.write_bytes(original + b'altered')
                with self.subTest(path.name), self.assertRaises(ValueError):
                    observe()
                path.write_bytes(original)
            for key, mutation in {'exit': False, 'seconds': -1, 'executable_sha256': 'stale',
                                  'command': [str(binary), 'other']}.items():
                original = commands[1][key]
                commands[1][key] = mutation
                with self.subTest(key), self.assertRaises(ValueError):
                    observe()
                commands[1][key] = original
            commands.pop()
            with self.assertRaisesRegex(ValueError, 'trace'):
                observe()

    def test_parallel_preparation_never_falls_back_or_changes_the_normal_runner(self):
        tasks = shadow.shadow_tasks(load_tasks(MANIFEST))
        seen = []

        def prepare(target):
            self.assertEqual(list(target.iterdir()), [])
            seen.append(target)
            return Path('/driver'), 'sha'

        def run(task, root, directory, timeout, environment):
            self.assertEqual(len(seen), 1)
            if task['id'] in setup.PACKAGES:
                self.assertEqual(environment['CARGO_TARGET_DIR'], str(seen[0]))
            else:
                self.assertNotIn('CARGO_TARGET_DIR', environment)
            return dict(id=task['id'], status='passed', seconds=0, log=str(directory / 'command.log'))

        with tempfile.TemporaryDirectory() as temp, patch.object(run_native_ci, 'run_task', side_effect=run) as job:
            directory = Path(temp)
            for selected, count, trace, drivers in ((tasks[:-1], 2, True, None), (tasks, 1, True, None),
                                                     (tasks, 2, False, None), (tasks, 4, True, ('x', 'y'))):
                with self.assertRaisesRegex(ValueError, 'entire traced'):
                    execute(selected, ROOT, directory, count, 900, {}, drivers, trace_drivers=trace,
                            prepare_shared=prepare)
            with self.assertRaisesRegex(ValueError, 'missing shadow'):
                execute(tasks, ROOT, directory, 2, 900, {}, trace_drivers=True, prepare_shared=lambda _: None)
            job.assert_not_called()
            result = execute(tasks, ROOT, directory, 4, 900, {}, trace_drivers=True, prepare_shared=prepare)
            self.assertEqual(len(result), 11)
            self.assertFalse(seen[0].exists())

    def test_setup_and_every_fresh_client_need_the_same_full_dependency_graph(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            project = directory / 'dependency'
            project.mkdir()
            for key, contents in setup.inputs(ROOT).items():
                (project / key).write_bytes(contents)
            version = setup.tomllib.loads((ROOT / 'Cargo.toml').read_text())['package']['version']
            def lock(name):
                return (f'version=4\n[[package]]\nname="{name}"\nversion="0.0.0"\ndependencies=["qleisli"]\n'
                        f'[[package]]\nname="qleisli"\nversion="{version}"\ndependencies=["dep"]\n'
                        '[[package]]\nname="dep"\nversion="1.2.3"\n')
            (project / 'Cargo.lock').write_text(lock(setup.SETUP))
            observed = setup.receipt(ROOT, project)
            clients = run_native_ci.RUST_CLIENTS
            for selector, binary in clients.items():
                trace = directory / selector / 'trace'
                trace.mkdir(parents=True)
                name = setup.PACKAGES[selector]
                manifest = (f'[package]\nname="{name}"\nversion="0.0.0"\nedition="2024"\n'
                            f'[dependencies]\nqleisli={{path={json.dumps(str(ROOT))}}}\n'
                            f'[[bin]]\nname="{binary}"\npath="main.rs"\n')
                (trace / 'Cargo.toml').write_text(manifest)
                (trace / 'Cargo.lock').write_text(lock(name))
            setup.verify(ROOT, directory, clients, observed)
            with self.assertRaisesRegex(ValueError, 'inventory'):
                setup.verify(ROOT, directory, {}, observed)
            for filename, old, new in (('Cargo.lock', '1.2.3', '1.2.4'),
                                       ('Cargo.lock', '["qleisli"]', '["qleisli", "dep"]'),
                                       ('Cargo.toml', 'main.rs', 'other.rs'),
                                       ('Cargo.toml', str(ROOT), '/different')):
                path = trace / filename
                original = path.read_text()
                path.write_text(original.replace(old, new))
                with self.subTest(old=old), self.assertRaises(ValueError):
                    setup.verify(ROOT, directory, clients, observed)
                path.write_text(original)
            (project / 'lib.rs').write_text('changed')
            with self.assertRaisesRegex(ValueError, 'setup input'):
                setup.verify(ROOT, directory, clients, observed)

    def test_concurrent_build_failure_retains_diagnostic_and_never_runs_clients(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            target = root / 'target'
            target.mkdir()
            barrier = threading.Barrier(2, timeout=5)
            def fail(task, project, directory, timeout, env):
                self.assertEqual(env['CARGO_TARGET_DIR'], str(target))
                self.assertEqual(task['commands'], [['cargo', 'build', '--offline', '--lib', '--jobs', '3']])
                barrier.wait()
                return dict(status='failed', error='cargo failed')
            arm = {}
            with patch.object(setup, 'run_task', side_effect=fail), self.assertRaisesRegex(ValueError, 'build failed'):
                setup.overlap(ROOT, root, target, 4, {}, arm, barrier.wait)
            self.assertEqual(arm['dependency_build']['error'], 'cargo failed')
            self.assertGreaterEqual(arm['preparation_seconds'], 0)
            (target / 'old').touch()
            with self.assertRaisesRegex(ValueError, 'fresh parallel'):
                setup.overlap(ROOT, root, target, 4, {}, arm, self.fail)

    def test_shared_arm_builds_six_rust_clients_in_a_new_private_target_per_execution(self):
        tasks = shadow.shadow_tasks(load_tasks(MANIFEST))
        self.assertEqual(len(run_native_ci.RUST_CLIENTS), 6)
        self.assertEqual(len(set(run_native_ci.RUST_CLIENTS.values())), 6)
        observed = {}
        def run(task, root, directory, timeout, environment):
            observed[task['id']] = environment
            if 'CARGO_TARGET_DIR' in environment:
                self.assertTrue(Path(environment['CARGO_TARGET_DIR']).is_dir())
            return dict(id=task['id'], status='passed', seconds=0, log=str(directory / 'command.log'))

        with tempfile.TemporaryDirectory() as directory, patch.object(run_native_ci, 'run_task', side_effect=run):
            targets = set()
            for _ in range(2):
                execute(tasks, ROOT, Path(directory), 1, 900, {}, (Path('/driver'), 'sha'), trace_drivers=True)
                clients = {k: v['CARGO_TARGET_DIR'] for k, v in observed.items() if 'CARGO_TARGET_DIR' in v}
                self.assertEqual(clients.keys(), run_native_ci.RUST_CLIENTS.keys())
                target, = set(clients.values())
                self.assertFalse(Path(target).exists())
                self.assertNotIn(target, targets)
                targets.add(target)
            execute(tasks, ROOT, Path(directory), 1, 900, {})
            self.assertTrue(all(value == {} for value in observed.values()))
            for key in ['CARGO_TARGET_DIR', shadow.native_harness.TRACE_ENV, *shadow.bundle.ENVIRONMENT]:
                with self.subTest(key), self.assertRaisesRegex(ValueError, 'owns'):
                    execute(tasks, ROOT, Path(directory), 1, 900, {key: 'prior invocation'})

    def test_compilation_timing_requires_both_actual_compiler_commands(self):
        commands = [dict(command=['lake', 'env', compiler, '-c'], exit=0, seconds=i)
                    for i, compiler in enumerate(['lean', 'leanc'], 1)]
        self.assertEqual(shadow.compilation_times(commands, True),
                         {'lean_compile': 1, 'c_compile_and_link': 2})
        for rows in [commands[:1], commands * 2, [commands[0], commands[1] | {'exit': 1}]]:
            with self.assertRaises(ValueError):
                shadow.compilation_times(rows, True)

    def test_host_prebuild_and_workers_share_the_bound_native_selection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'run'
            binding = {'head': 'a' * 40}
            with (patch.object(sys, 'argv', ['run_native_ci.py', '--output', str(output)]),
                  patch.object(run_native_ci, 'source_binding', return_value=binding) as source,
                  patch.object(run_native_ci.native_harness, 'prepare'),
                  patch.object(run_native_ci.native_harness, 'validate'),
                  patch.object(run_native_ci, 'run_task', return_value={'status': 'passed'}) as build,
                  patch.object(run_native_ci, 'execute', return_value=[]) as execute_groups,
                  patch.object(run_native_ci, 'verify_coverage')):
                self.assertEqual(run_native_ci.main(), 0)
            selected = str((ROOT / 'lean-kernel/.lake/build/bin/qleisli-kernel').resolve())
            build_task, build_root, _, build_timeout, build_env = build.call_args.args
            self.assertEqual(build_task['commands'], [['cargo', 'build', '--locked', '--all-targets']])
            self.assertEqual(build_root, ROOT)
            self.assertEqual(build_timeout, 900)
            self.assertEqual(build_env['QLEISLI_KERNEL'], selected)
            tasks, _, _, _, timeout, worker_env, _ = execute_groups.call_args.args
            self.assertEqual(timeout, 900)
            self.assertEqual(worker_env['QLEISLI_KERNEL'], selected)
            for call in source.call_args_list:
                self.assertEqual(call.args[2]['QLEISLI_KERNEL'], selected)
            # Every explicit current-manifest selection names this same checker.
            for task in tasks:
                resolved = run_native_ci.canonical_task_environment(task, ROOT)
                self.assertTrue(all(value == selected for value in resolved.get('env', {}).values()))

    def test_checker_paths_are_canonical_in_real_children_without_changing_selection(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            kernel = root / 'checker'
            script = "import json,os; print(json.dumps({key:os.environ.get(key) for key in ['QLEISLI_KERNEL','QLEISLI_HIERARCHY_KERNEL']}))"
            tasks = [dict(id=name, commands=[[sys.executable, '-c', script]], env=env)
                     for name, env in [
                         ('native-paths', {'QLEISLI_KERNEL': 'checker'}),
                         ('absolute', {'QLEISLI_KERNEL': str(kernel), 'QLEISLI_HIERARCHY_KERNEL': './checker'}),
                         ('different', {'QLEISLI_KERNEL': 'another-checker'}),
                         ('empty', {'QLEISLI_KERNEL': ''}),
                         ('inherited', {})]]
            original = copy.deepcopy(tasks)
            results = execute(tasks, root, root, 2, 5, execution_environment() | {'QLEISLI_KERNEL': str(kernel)})
            self.assertEqual(tasks, original)
            for result in results:
                self.assertEqual(result['status'], 'passed')
                observed = json.loads(Path(result['log']).read_text().splitlines()[-1])
                expected = str(root / 'another-checker') if result['id'] == 'different' else (
                    '' if result['id'] == 'empty' else str(kernel))
                self.assertEqual(observed['QLEISLI_KERNEL'], expected)
                self.assertEqual(observed['QLEISLI_HIERARCHY_KERNEL'], str(kernel) if result['id'] == 'absolute' else None)

    def test_shared_driver_selection_is_confined_to_its_original_manifest_task(self):
        observed = {}
        tasks = [dict(id='lean-finite', commands=[['original-driver']]),
                 dict(id='other-comparison', commands=[['original-other']])]

        def run(task, root, directory, timeout, environment):
            observed[task['id']] = environment
            return dict(id=task['id'], status='passed', seconds=0, log=str(directory / 'command.log'))

        with tempfile.TemporaryDirectory() as directory, patch.object(run_native_ci, 'run_task', side_effect=run):
            execute(tasks, ROOT, Path(directory), 1, 900, {'original': 'environment'},
                    (Path('/current/drivers.json'), 'a' * 64))
        self.assertEqual(observed['other-comparison'], {'original': 'environment'})
        self.assertEqual(observed['lean-finite']['original'], 'environment')
        self.assertEqual(observed['lean-finite'][run_native_ci.native_driver_bundle.SELECTOR_ENV], 'lean-finite')
        self.assertEqual(observed['lean-finite'][run_native_ci.native_driver_bundle.BUNDLE_ENV], '/current/drivers.json')

    def test_preflight_failure_records_failure_without_building_or_overwriting(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'run'
            with (patch.object(sys, 'argv', ['run_native_ci.py', '--output', str(output)]),
                  patch.object(run_native_ci, 'source_binding', side_effect=ValueError('dirty source')),
                  patch.object(run_native_ci.native_harness, 'prepare') as build):
                self.assertEqual(run_native_ci.main(), 1)
                build.assert_not_called()
                report = (output / 'results.json').read_bytes()
                self.assertEqual(json.loads(report)['status'], 'failed')
                self.assertIn('dirty source', json.loads(report)['error'])
                self.assertTrue(all(row['status'] == 'not-run' for row in json.loads(report)['tasks']))
                self.assertEqual(run_native_ci.main(), 1)
                self.assertEqual((output / 'results.json').read_bytes(), report)

    def test_local_reproduction_uses_the_hosted_manifest_without_relaxing_hosted_coverage(self):
        tasks = load_tasks(MANIFEST)
        ids = ["lean-observation", "lean-streamed-instrument", "verification-baseline", "native-acceptance"]
        self.assertEqual({task['id'] for task in select_tasks(tasks, ids)}, set(ids))
        self.assertEqual(select_tasks(tasks, [], True), tasks)
        for requested, hosted in [(["missing"], False), ([ids[0], ids[0]], False), (ids, True)]:
            with self.assertRaises(ValueError):
                select_tasks(tasks, requested, hosted)

    def test_native_cargo_uses_only_the_already_checked_toolchain_pin(self):
        self.assertEqual(launch_command(["cargo", "+1.99.1", "test"]), ["cargo", "test"])
        for version in ["+1.85.0", "+stable", "+nightly"]:
            with self.assertRaises(ValueError):
                launch_command(["cargo", version, "test"])
        self.assertEqual(launch_command(["echo", "+1.99.1"]), ["echo", "+1.99.1"])

    def test_retains_every_pre_206_command_and_environment(self):
        tasks = load_tasks(MANIFEST)
        self.assertEqual(len(tasks), 72)
        self.assertEqual(sum(len(task["commands"]) for task in tasks), 122)
        canonical_fourier = next(task for task in tasks if task['id'] == 'canonical-source-fourier')
        self.assertEqual(canonical_fourier['commands'], [
            ['cargo', 'test', '--test', 'qft_hierarchy', 'stdlib_fourier_matches_the_original_complete_operator_in_both_domains'],
            ['cargo', 'test', '--test', 'derived_gate_source', 'bundled_fixed_fourier_keeps_positive_exact_coefficients_after_gate_migration'],
            ['cargo', 'test', '--lib', 'native_named_qpe_uses_the_canonical_fourier_at_the_retained_widths'],
        ])
        carrier = next(task for task in tasks if task['id'] == 'finite-carrier-pure')
        self.assertEqual(carrier['commands'], [
            ['cargo', '+1.99.1', 'test', '--lib', 'native::carrier', '--', '--include-ignored'],
            ['cargo', '+1.99.1', 'test', '--lib', 'native::qmatch', '--', '--include-ignored'],
            ['python3', 'scripts/run_native_lean_test.py', 'tests/ordinary_inputs.lean'],
            ['python3', 'scripts/run_native_lean_test.py', 'tests/qmatch_transport.lean',
             'tests/fixtures/qmatch_v030/transport-cases.json',
             'tests/fixtures/qmatch_v030/execution-cases.json'],
            ['python3', 'scripts/run_native_lean_test.py', 'tests/runtime_static.lean'],
            ['cargo', '+1.99.1', 'test', '--test', 'static_semantics', 'qmatch_qrom', '--', '--include-ignored'],
        ])
        self.assertEqual(carrier['env'], {'QLEISLI_KERNEL': 'lean-kernel/.lake/build/bin/qleisli-kernel'})
        paths = next(task for task in tasks if task['id'] == 'native-paths')
        self.assertEqual(paths['commands'], [
            ['cargo', '+1.99.1', 'build', '--locked', '--offline', '--bin', 'qleisli'],
            ['python3', 'scripts/test_native_verification.py', '--record', '{record}', '--workers', '2'],
            ['cargo', '+1.99.1', 'test', '--test', 'native_paths', '--', '--include-ignored'],
            ['python3', 'scripts/test_source_kernel.py'],
            ['python3', 'scripts/test_interop_native.py', '--record', '{record}/interop-native.json'],
        ])
        added = next(task for task in tasks if task['id'] == 'execution-view-encoding')
        self.assertEqual(added['commands'], [[
            'python3', 'scripts/run_native_lean_test.py',
            'tests/execution_view_vectors.lean',
            'tests/fixtures/verification_v030/execution-view-binding/canonical-vectors.json',
            'tests/fixtures/verification_v030/execution-view-binding/finite-walker-vectors.json',
            'tests/fixtures/verification_v030/execution-view-binding/function-cache-vectors.json',
            'tests/fixtures/verification_v030/execution-view-binding/finite-graph-vectors.json',
            'tests/fixtures/rinf_scalar/contract-walker-v2-vectors.json',
            'tests/fixtures/rinf_scalar/first-contract-walker-v2-refusal.json',
            'tests/fixtures/rinf_scalar/second-contract-walker-v2-refusal.json',
            'tests/fixtures/verification_v030/execution-view-binding/complete-contract-vectors.json',
            'tests/fixtures/verification_v030/execution-view-binding/caller-alias-recipes.json',
            'tests/fixtures/verification_v030/execution-view-binding/first-caller-branch-refusal.json',
        ], [
            'python3', 'scripts/run_native_lean_test.py',
            'tests/hierarchy_execution_view.lean',
            'tests/fixtures/rinf_scalar/hierarchy-plan-v2-vectors.json',
        ], ['python3', 'scripts/test_hierarchy_mode_views.py'],
            ['python3', 'scripts/test_native_execution_protocol.py']])
        # #367 makes these formerly unconditional native ignores conditional.
        # include-ignored preserves their execution and includes normal tests;
        # normalize only these exact reviewed commands for the historical hash.
        migrated = [
            ["cargo", "+1.99.1", "test", "--test", target, "--", "--include-ignored"]
            for target in ("sized_source", "sized_cli", "native_paths")
        ] + [
            ["cargo", "+1.99.1", "test", "--test", "sized_review_dialects", "native", "--", "--include-ignored"],
            ["cargo", "+1.99.1", "test", "--lib", "native_named_qpe", "--", "--include-ignored"],
        ]
        actual = [c for task in tasks if task['id'] not in {'engineering-pure', 'engineering-instrument', 'engineering-pure-tensor', 'engineering-openqasm', 'finite-carrier-pure'}
                  for c in task["commands"] if "--include-ignored" in c]
        # native-acceptance already used include-ignored before this migration.
        actual = [c for c in actual if "native_acceptance" not in c]
        self.assertEqual(sorted(actual), sorted(migrated))
        # #353 replaces the recursive body and producer-only checks with tests
        # of the actual ordinary route. Recover only those two historical rows
        # in their original positions for the retained workflow fingerprint.
        retired_before = {
            'hierarchical-wiring': 'scripts/test_hierarchical_fourier_body.py',
            'sized-qpe': 'scripts/test_rust_fourier_factoring.py',
        }
        historical_tasks = []
        for task in tasks:
            if task['id'] in retired_before:
                historical_tasks.append({'id': 'retired', 'commands': [['python3', retired_before[task['id']]]]})
            if task['id'] != 'canonical-source-fourier':
                historical_tasks.append(task)
        inventory = [{key: value for key, value in task.items() if key in ("commands", "env")} for task in historical_tasks if task["id"] not in {"native-paths", "native-acceptance", "execution-view-encoding", "engineering-pure", "engineering-instrument", "engineering-pure-tensor", "engineering-openqasm", "finite-carrier-pure"}]
        inventory = copy.deepcopy(inventory)
        for task in inventory:
            task["commands"] = [command for command in task["commands"]
                                if command not in (["python3", "scripts/test_hierarchical_finite_binding.py"],
                                    ["python3", "scripts/test_verification_decoders.py", "--record", "{record}"],
                                    ["python3", "scripts/test_qpe_instrument_host.py", "--record", "{record}"],
                                    ["python3", "scripts/test_instrument_transport.py", "--record", "{record}"],
                                    ["python3", "scripts/test_sized_local_resolution.py"])]
            for command in task["commands"]:
                if command in migrated:
                    command[command.index("--include-ignored")] = "--ignored"
                if command[:2] == ["cargo", "+1.99.1"]:
                    command[1] = "+1.98.1"
        digest = hashlib.sha256(json.dumps(inventory, sort_keys=True).encode()).hexdigest()
        # The v0.2.6 fingerprint keeps its original Rust pin.
        self.assertEqual(digest, "33f46d04c2071b73d673c1c509866d57b547b63fbf468a894e0b809a213f424e")
        for task in tasks:
            for command in task["commands"]:
                if command[0] == "python3":
                    self.assertTrue((ROOT / command[1]).is_file())

    def test_invalid_manifest_coverage_is_rejected(self):
        original = json.loads(MANIFEST.read_text())
        mutations = [dict(format=2, tasks=original["tasks"]), dict(format=1, tasks=[])]
        for mutate in (lambda m: m["tasks"].append(m["tasks"][0]),
                       lambda m: m["tasks"][0].update(id="../escape"),
                       lambda m: m["tasks"][0].update(commands=[]),
                       lambda m: m["tasks"][0].update(commands=["shell command"]),
                       lambda m: m["tasks"][0].update(env={"BAD KEY": "value"}),
                       lambda m: m["tasks"][0].update(env={"RUSTUP_TOOLCHAIN": "1.85.0"}),
                       lambda m: m["tasks"][0].update(commands=[["cargo", "+1.85.0", "test"]])):
            mutated = copy.deepcopy(original)
            mutate(mutated)
            mutations.append(mutated)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "manifest.json"
            for manifest in mutations:
                path.write_text(json.dumps(manifest))
                with self.assertRaises(ValueError):
                    load_tasks(path)

    def test_named_qpe_host_faults_have_a_required_ci_command(self):
        task = next(t for t in load_tasks(MANIFEST) if t['id'] == 'hierarchical-qpe-instrument')
        self.assertIn(['python3', 'scripts/test_qpe_instrument_host.py', '--record', '{record}'], task['commands'])

    def test_engineering_checks_and_no_promotion_doctests_have_required_native_commands(self):
        task = next(t for t in load_tasks(MANIFEST) if t['id'] == 'engineering-pure')
        self.assertEqual(task['commands'], [
            ['cargo', '+1.99.1', 'test', '--lib', 'engineering_pure', '--', '--include-ignored'],
            ['cargo', '+1.99.1', 'test', '--test', 'engineering_pure_cli', '--', '--include-ignored'],
            ['cargo', '+1.99.1', 'test', '--doc', 'engineering_pure'],
        ])
        self.assertEqual(task['env'], {
            'QLEISLI_KERNEL': 'lean-kernel/.lake/build/bin/qleisli-kernel',
        })

    def test_instrument_engineering_and_no_promotion_doctests_have_required_native_commands(self):
        task = next(t for t in load_tasks(MANIFEST) if t['id'] == 'engineering-instrument')
        self.assertEqual(task['commands'], [
            ['cargo', '+1.99.1', 'test', '--lib', 'engineering_instrument', '--', '--include-ignored'],
            ['cargo', '+1.99.1', 'test', '--test', 'engineering_instrument_cli', '--', '--include-ignored'],
            ['cargo', '+1.99.1', 'test', '--doc', 'engineering_instrument'],
        ])
        self.assertEqual(task['env'], {
            'QLEISLI_KERNEL': 'lean-kernel/.lake/build/bin/qleisli-kernel',
        })

    def test_tensor_engineering_originals_addition_and_no_promotion_have_required_commands(self):
        task = next(t for t in load_tasks(MANIFEST) if t['id'] == 'engineering-pure-tensor')
        self.assertEqual(task['commands'], [
            ['cargo', '+1.99.1', 'test', '--lib', 'engineering_pure_tensor', '--', '--include-ignored'],
            ['cargo', '+1.99.1', 'test', '--test', 'engineering_pure_tensor_cli', '--', '--include-ignored'],
            ['cargo', '+1.99.1', 'test', '--doc', 'engineering_pure_tensor'],
            ['python3', 'scripts/test_engineering_pure_tensor_native.py', '--record', '{record}'],
        ])
        self.assertEqual(task['env'], {
            'QLEISLI_KERNEL': 'lean-kernel/.lake/build/bin/qleisli-kernel',
        })

    def test_target_engineering_requires_actual_bytes_reference_scope_and_no_promotion_commands(self):
        task = next(t for t in load_tasks(MANIFEST) if t['id'] == 'engineering-openqasm')
        self.assertEqual(task['commands'], [
            ['cargo', '+1.99.1', 'test', '--lib', 'engineering_openqasm', '--', '--include-ignored'],
            ['cargo', '+1.99.1', 'test', '--test', 'engineering_openqasm_cli', '--', '--include-ignored'],
            ['cargo', '+1.99.1', 'test', '--doc', 'engineering_openqasm'],
            ['python3', 'scripts/test_engineering_openqasm_native.py', '--record', '{record}'],
            ['python3', 'scripts/test_engineering_openqasm_cli.py', '--cli', 'target/debug/qleisli',
             '--kernel', 'lean-kernel/.lake/build/bin/qleisli-kernel'],
        ])
        self.assertEqual(task['env'], {
            'QLEISLI_KERNEL': 'lean-kernel/.lake/build/bin/qleisli-kernel',
        })

    def test_sized_local_resolution_has_a_required_ci_command(self):
        task = next(t for t in load_tasks(MANIFEST) if t['id'] == 'sized-corpus')
        self.assertEqual(task['commands'][0], ['python3', 'scripts/test_sized_local_resolution.py'])

    def test_dynamic_component_version_checks_are_required(self):
        task = next(t for t in load_tasks(MANIFEST) if t['id'] == 'hierarchical-preparation')
        self.assertIn(['python3', 'scripts/test_instrument_transport.py', '--record', '{record}'], task['commands'])

    def test_native_handles_and_original_input_replay_are_required(self):
        task = next(t for t in load_tasks(MANIFEST) if t['id'] == 'native-acceptance')
        self.assertEqual(task['commands'], [
            ['python3', 'scripts/test_native_request_stream.py'],
            ['cargo', '+1.99.1', 'test', '--test', 'native_acceptance', '--', '--include-ignored'],
            ['cargo', '+1.99.1', 'test', '--test', 'native_roundtrip', '--', '--nocapture'],
            ['cargo', '+1.99.1', 'test', '--test', 'predicate_domain'],
            ['cargo', '+1.99.1', 'test', '--test', 'ordinary_types'],
            ['cargo', '+1.99.1', 'test', '--test', 'unit_patterns'],
            ['cargo', '+1.99.1', 'test', '--test', 'quantum_unit_source'],
            ['cargo', '+1.99.1', 'test', '--test', 'quantum_unit_maps'],
            ['cargo', '+1.99.1', 'test', '--test', 'quantum_tuple_unitors'],
            ['cargo', '+1.99.1', 'test', '--test', 'runtime_parameter_patterns'],
            ['cargo', '+1.99.1', 'test', '--test', 'ordinary_booleans'],
            ['cargo', '+1.99.1', 'test', '--test', 'mixed_booleans'],
            ['cargo', '+1.99.1', 'test', '--test', 'selected_source_cli'],
            ['cargo', '+1.99.1', 'test', '--lib', 'raw_source_replay'],
            ['cargo', '+1.99.1', 'build', '--locked', '--offline', '--bin', 'qleisli',
             '--example', 'native_acceptance'],
            ['python3', 'scripts/test_native_acceptance_replay.py', '--record', '{record}'],
            ['python3', 'scripts/test_native_acceptance_replay.py', '--coefficient-paradigms',
             '--record', '{record}/coefficients'],
            ['python3', 'scripts/test_native_diagnostic_replay.py', '--record', '{record}/diagnostics'],
            ['python3', 'scripts/test_json_prescan.py', '--record', '{record}/json-prescan'],
            ['python3', 'scripts/test_test_json_prescan.py'],
        ])
        self.assertEqual(task['env']['QLEISLI_KERNEL'], 'lean-kernel/.lake/build/bin/qleisli-kernel')

    def test_full_replay_and_comparisons_are_local(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        self.assertIn("python3 scripts/check_lean_kernel.py", workflow)
        self.assertIn("python3 scripts/ci_lean_build.py library", workflow)
        from ci_lean_build import LIBRARY
        self.assertEqual(LIBRARY, ("QleisliKernel", "+Main"))
        self.assertNotIn("run_native_ci.py", workflow)
        local = (ROOT / "scripts/validate_local.sh").read_text()
        for command in ("check_schema_registry.py --report", "Tests.lean", "hierarchical_prepared_v030/Current.lean",
                        "leanchecker --fresh Main", "test_check_lean_kernel.py --compiled",
                        "check_constitution.py --verify-lean", "run_native_ci.py --workers"):
            self.assertIn(command, local)
        self.assertIn("    proofs\n    rust\n"
                      "    bash experimental/family-induction/run.sh target/debug/qleisli\n"
                      "    native", local)

    def test_native_paths_finishes_before_pool_and_failure_does_not_skip_remainder(self):
        tasks = [dict(id=identifier, name=identifier, commands=[["echo", identifier, "{record}"]],
                      env={"QLEISLI_KERNEL": "bound-kernel"})
                 for identifier in ["z-last", "native-paths", "a-first"]]
        original = copy.deepcopy(tasks)
        for native_status in ["passed", "failed", "timed-out"]:
            with self.subTest(native_status=native_status), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                environment = {"QLEISLI_KERNEL": "root-kernel"}
                finished = threading.Event()
                pooled = threading.Barrier(2, timeout=5)
                seen = []
                lock = threading.Lock()

                def fake(task, observed_root, directory, timeout, observed_environment):
                    original_task = next(row for row in tasks if row['id'] == task['id'])
                    self.assertEqual(task, original_task | {'env': {'QLEISLI_KERNEL': str((root / 'bound-kernel').resolve())}})
                    self.assertEqual(observed_root, root)
                    self.assertEqual(directory, root / task['id'])
                    self.assertEqual(timeout, 900)
                    self.assertIs(observed_environment, environment)
                    with lock:
                        seen.append(task['id'])
                    if task['id'] == 'native-paths':
                        self.assertEqual(seen, ['native-paths'])
                        self.assertIs(threading.current_thread(), threading.main_thread())
                        status = native_status
                        finished.set()
                    else:
                        self.assertTrue(finished.is_set())
                        pooled.wait()  # The remaining groups still overlap.
                        status = 'passed'
                    directory.mkdir()
                    log = directory / 'command.log'
                    log.write_text(status)
                    command = run_native_ci.record_command(task['commands'][0], directory)
                    return dict(id=task['id'], status=status, seconds=0, log=str(log), commands=[dict(
                        command=command, executed_command=launch_command(command),
                        status=status, exit_code=0 if status == 'passed' else -9)])

                with patch.object(run_native_ci, 'run_task', side_effect=fake) as run:
                    results = execute(tasks, root, root, 2, 900, environment)
                self.assertEqual(run.call_count, len(tasks))
                self.assertEqual(sorted(seen), ['a-first', 'native-paths', 'z-last'])
                self.assertEqual([row['id'] for row in results], sorted(seen))
                self.assertEqual(tasks, original)
                self.assertEqual([row['status'] for row in results], ['passed', native_status, 'passed'])
                report = dict(binding={'head': 'bound'}, manifest_sha256='manifest', tasks=results)
                if native_status == 'passed':
                    verify_coverage(report, tasks, {'head': 'bound'}, 'manifest')
                else:
                    with self.assertRaisesRegex(ValueError, 'failed or incomplete comparison: native-paths'):
                        verify_coverage(report, tasks, {'head': 'bound'}, 'manifest')

    def test_local_selection_does_not_add_or_duplicate_the_exclusive_group(self):
        tasks = load_tasks(MANIFEST)
        for requested in [['native-paths'], ['lean-observation'], ['lean-observation', 'native-paths']]:
            with self.subTest(requested=requested), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                selected = select_tasks(tasks, requested)
                seen = []

                def fake(task, observed_root, directory, timeout, environment):
                    seen.append(task['id'])
                    original = next(row for row in selected if row['id'] == task['id'])
                    self.assertEqual(task, run_native_ci.canonical_task_environment(original, root))
                    self.assertEqual(directory, root / task['id'])
                    self.assertEqual(timeout, 900)
                    return dict(id=task['id'], status='passed', seconds=0)

                with patch.object(run_native_ci, 'run_task', side_effect=fake):
                    results = execute(selected, root, root, 4, 900, {})
                self.assertEqual(sorted(seen), sorted(requested))
                self.assertEqual([row['id'] for row in results], sorted(requested))
                if 'native-paths' in requested:
                    self.assertEqual(seen[0], 'native-paths')

    def test_workers_really_overlap(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            script = ("import pathlib,sys,time; p=pathlib.Path(sys.argv[1]); p.touch(); "
                      "other=pathlib.Path(sys.argv[2]); deadline=time.monotonic()+3\n"
                      "while not other.exists() and time.monotonic()<deadline: time.sleep(0.01)\n"
                      "assert other.exists(), 'workers did not overlap'\n")
            tasks = [dict(id=f"task-{i}", name="overlap", commands=[[sys.executable, "-c", script,
                     str(root / f"started-{i}"), str(root / f"started-{1-i}")]]) for i in range(2)]
            results = execute(tasks, root, root, 2, 5)
            self.assertTrue(all(row["status"] == "passed" for row in results))

    def run_tasks(self, commands, workers=2, timeout=5):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            tasks = [dict(id=f"task-{i}", name=f"task {i}", commands=group) for i, group in enumerate(commands)]
            results = execute(tasks, path, path, workers, timeout)
            report = dict(binding={"head": "a"}, manifest_sha256="hash", tasks=results)
            return tasks, report

    def test_each_cargo_selection_needs_its_own_positive_count(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            cargo = root / "cargo"
            cargo.write_text(
                '#!/bin/sh\n'
                'case "$*" in *no_match*) n=0 ;; *) n=1 ;; esac\n'
                'echo "test result: ok. $n passed; 0 failed; 0 ignored; 0 measured; 2 filtered out;"\n'
            )
            cargo.chmod(0o755)
            prefix = [str(cargo), "+1.99.1", "test", "--doc"]
            task = dict(id="filtered", name="filtered", commands=[prefix + ["good"], prefix + ["no_match"]])
            result = run_native_ci.run_task(task, root, root / "empty", 5, execution_environment())
            self.assertEqual(result["status"], "failed")
            self.assertIn("no Rust tests passed", result["error"])
            self.assertEqual(result["commands"][0]["tests_passed"], 1)
            self.assertEqual(result["commands"][1]["exit_code"], 0)
            self.assertEqual(result["commands"][1]["status"], "failed")

            task["commands"].pop()
            result = run_native_ci.run_task(task, root, root / "positive", 5, execution_environment())
            report = dict(binding={}, manifest_sha256="hash", tasks=[result])
            verify_coverage(report, [task], {}, "hash")
            command = result["commands"][0]
            for count in (0, -1, True, "1", None):
                command["tests_passed"] = count
                with self.assertRaisesRegex(ValueError, "missing positive test count"):
                    verify_coverage(report, [task], {}, "hash")
            del command["tests_passed"]
            with self.assertRaisesRegex(ValueError, "missing positive test count"):
                verify_coverage(report, [task], {}, "hash")

    def test_parallel_tasks_have_isolated_records_and_complete_coverage(self):
        command = [sys.executable, "-c", "import pathlib,sys; pathlib.Path(sys.argv[1]).write_text('independent')", "{record}"]
        tasks, report = self.run_tasks([[command], [command, command]])
        verify_coverage(report, tasks, {"head": "a"}, "hash")
        self.assertNotEqual(report["tasks"][0]["commands"][0]["command"][-1], report["tasks"][1]["commands"][0]["command"][-1])

        mutations = []
        for mutate in (lambda r: r["tasks"].pop(),
                       lambda r: r["tasks"].append(r["tasks"][0]),
                       lambda r: r["tasks"][1].update(id=r["tasks"][0]["id"]),
                       lambda r: r["tasks"][0].update(status="failed"),
                       lambda r: r["tasks"][0].update(commands=[]),
                       lambda r: r["tasks"][0]["commands"][0].update(exit_code=1),
                       lambda r: r["tasks"][0]["commands"][0].update(command=["different"]),
                       lambda r: r["tasks"][0]["commands"][0].update(executed_command=["different"]),
                       lambda r: r.update(binding={"head": "stale"}),
                       lambda r: r.update(manifest_sha256="corrupt")):
            mutated = copy.deepcopy(report)
            mutate(mutated)
            mutations.append(mutated)
        for mutated in mutations:
            with self.assertRaises(ValueError):
                verify_coverage(mutated, tasks, {"head": "a"}, "hash")

    def test_nested_record_paths_stay_inside_each_task_output(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            output = root / "outputs"
            output.mkdir()
            script = ("import pathlib,sys; p=pathlib.Path(sys.argv[1]); "
                      "p.parent.mkdir(parents=True); p.write_text('nested')")
            tasks = [dict(id="nested", name="nested record", commands=[
                [sys.executable, "-c", script, "{record}/interop-native.json"]])]
            results = execute(tasks, root, output, 1, 5)
            self.assertEqual(results[0]["status"], "passed")
            self.assertEqual((output / "nested/record.json/interop-native.json").read_text(), "nested")
            self.assertFalse((root / "{record}").exists())
            report = dict(binding={"head": "a"}, manifest_sha256="hash", tasks=results)
            verify_coverage(report, tasks, {"head": "a"}, "hash")
            results[0]["commands"][0]["command"][-1] = "{record}/interop-native.json"
            with self.assertRaises(ValueError):
                verify_coverage(report, tasks, {"head": "a"}, "hash")

    def test_failure_and_timeout_do_not_skip_other_groups_or_pass(self):
        fail = [sys.executable, "-c", "raise SystemExit(2)"]
        timeout = [sys.executable, "-c", "import time; time.sleep(10)"]
        passed = [sys.executable, "-c", "print('still checked')"]
        tasks, report = self.run_tasks([[fail, passed], [timeout], [passed]], timeout=0.2)
        self.assertEqual([row["status"] for row in report["tasks"]], ["failed", "failed", "passed"])
        self.assertEqual([row['status'] for row in report['tasks'][0]['commands']], ['failed', 'not-run'])
        self.assertEqual(report['tasks'][1]['commands'][0]['status'], 'timed-out')
        self.assertLess(report['tasks'][1]['commands'][0]['exit_code'], 0)
        with self.assertRaises(ValueError):
            verify_coverage(report, tasks, {"head": "a"}, "hash")

    def test_runner_reclaims_child_scratch_after_success_failure_and_timeout(self):
        for ending, expected in [("pass", "passed"), ("raise SystemExit(2)", "failed"),
                                 ("time.sleep(30)", "timed-out")]:
            with self.subTest(ending=ending), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                marker = root / "created-path"
                script = ("import pathlib,tempfile,time,sys; "
                          "p=pathlib.Path(tempfile.mkdtemp(prefix='child-')); "
                          "(p/'generated').write_text('bounded regression'); "
                          "pathlib.Path(sys.argv[1]).write_text(str(p)); " + ending)
                result = run_native_ci.run_task(dict(id='scratch', commands=[
                    [sys.executable, '-c', script, str(marker)]]), root, root / 'report',
                    2, execution_environment())
                self.assertEqual(result['commands'][0]['status'], expected)
                self.assertFalse(Path(marker.read_text()).exists())
                self.assertEqual(list((root / 'report').iterdir()), [root / 'report/command.log'])

    def test_invalid_worker_count_and_existing_task_directory_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            task = dict(id="task", name="task", commands=[[sys.executable, "-c", "pass"]])
            with self.assertRaises(ValueError):
                execute([task], path, path, 0, 1)
            (path / "task").mkdir()
            with self.assertRaises(FileExistsError):
                execute([task], path, path, 1, 1)

    def test_source_and_actual_toolchain_binding(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lean-kernel").mkdir()
            (root / "lean-kernel/lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
            good = ["a" * 40, "", "Lean (version 4.35.0, test)", "rustc 1.99.1 (test)", "cargo 1.99.1 (test)"]
            with patch("run_native_ci.subprocess.check_output", side_effect=good):
                binding = source_binding(root, "a" * 40)
                self.assertEqual(binding["head"], "a" * 40)
                self.assertEqual(binding["environment"]["RUSTUP_TOOLCHAIN"], "1.99.1")
            for outputs in (["b" * 40], [good[0], "?? lean-kernel/extra.lean"],
                            good[:2] + ["Lean (version 4.30.0, test)"] + good[3:],
                            good[:3] + ["rustc 1.85.0 (test)", good[4]],
                            good[:4] + ["cargo 1.85.0 (test)"]):
                with patch("run_native_ci.subprocess.check_output", side_effect=outputs):
                    with self.assertRaises(ValueError):
                        source_binding(root, "a" * 40)

    def test_untracked_input_is_rejected_in_a_real_checkout(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for command in (["git", "init", "-q"], ["git", "-c", "user.name=test", "-c", "user.email=test@example.invalid",
                            "commit", "-q", "--allow-empty", "-m", "fixture"]):
                subprocess.run(command, cwd=root, check=True, capture_output=True)
            (root / "untracked.py").write_text("raise RuntimeError('unbound input')")
            with self.assertRaisesRegex(ValueError, "untracked changes"):
                source_binding(root, None)

    def test_nested_processes_receive_only_bound_environment(self):
        poison = {name: "injected" for name in ("PYTHONPATH", "PYTHONHOME", "RUSTFLAGS", "RUSTC_WRAPPER",
                  "CARGO_ENCODED_RUSTFLAGS", "LEAN_PATH", "QLEISLI_BIN")}
        poison["RUSTUP_TOOLCHAIN"] = "1.85.0"
        with patch.dict(os.environ, poison):
            env = execution_environment()
            self.assertEqual(env["RUSTUP_TOOLCHAIN"], "1.99.1")
            self.assertEqual(env["CARGO_PROFILE_DEV_DEBUG"], "0")
            self.assertEqual(env["CARGO_PROFILE_TEST_DEBUG"], "0")
            self.assertEqual(env["CARGO_INCREMENTAL"], "0")
            for name in poison.keys() - {"RUSTUP_TOOLCHAIN"}:
                self.assertNotIn(name, env)
            code = ("import os,subprocess,sys; "
                    "assert os.environ['RUSTUP_TOOLCHAIN']=='1.99.1'; "
                    "assert 'RUSTFLAGS' not in os.environ and 'PYTHONPATH' not in os.environ; "
                    "subprocess.run([sys.executable,'-c',\"import os; assert os.environ['RUSTUP_TOOLCHAIN']=='1.99.1'\"],check=True)")
            tasks, report = self.run_tasks([[[sys.executable, "-c", code]]])
            verify_coverage(report, tasks, {"head": "a"}, "hash")


if __name__ == "__main__":
    unittest.main()
