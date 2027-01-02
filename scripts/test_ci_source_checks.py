#!/usr/bin/env python3
"""Check source-runner failures, input binding and shared command coverage.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import contextlib
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import textwrap
import unittest
from unittest.mock import patch

import ci_source_checks as checks
from check_lean_kernel import METADATA


class SourceChecksTests(unittest.TestCase):
    def test_rust_producer_first_sources_remain_inert_and_exact(self):
        stored = (checks.ROOT / 'tests/fixtures/authoring_sessions/ci-rust-parallel-v030/producer-first.json.gz').read_bytes()
        self.assertEqual(hashlib.sha256(stored).hexdigest(),
                         '21f0923fb5085bc4b2f078b4e854ab078568d475bbb1fd72d313caa88e5308f0')
        with gzip.GzipFile(fileobj=io.BytesIO(stored)) as archive:
            raw = archive.read(176612)
        self.assertEqual(len(raw), 176611)
        self.assertEqual(hashlib.sha256(raw).hexdigest(),
                         '88ac50deea06e1ea1fd278dac3ff202c4b57adcac4aa16de985ec5d8ecd517cc')
        first = json.loads(raw)
        self.assertEqual((first['format'], first['version'], first['head']),
                         ('qleisli.inert-rust-producer-first', 1,
                          '11745e6884cc0775f47cfceb6bcfd2a8cdb4f9a3'))
        self.assertEqual(len(first['records']), 9)
        self.assertEqual({row['path'] for row in first['records']}, {
            '.github/workflows/ci.yml', '.github/actions/rust-suite/action.yml',
            '.github/actions/source-check/action.yml', '.github/actions/release-receipt/action.yml',
            '.github/ci/source-checks.json', 'scripts/check_rust_test_partition.py',
            'scripts/ci_source_checks.py', 'scripts/ci_profiles.py', 'scripts/check_release_ready.py'})
        for row in first['records']:
            data = base64.b64decode(row['base64'], validate=True)
            self.assertEqual((len(data), hashlib.sha256(data).hexdigest()), (row['bytes'], row['sha256']))
            self.assertIn(row['mode'], (0o644, 0o755))

    def test_partitioned_plans_keep_fresh_preparation_and_explicit_omissions(self):
        for group in ('rust-latest', 'rust-msrv'):
            full = checks.describe(group)
            selected = []
            for part in ('differential', 'remaining'):
                spec = checks.describe(group, partition=part)
                self.assertEqual(spec['preparation_commands'], 3)
                self.assertEqual(spec['commands'][:3], checks.plan('native-runtime'))
                self.assertEqual(spec['tools'], full['tools'])
                self.assertEqual(spec['environment'], full['environment'])
                self.assertEqual(spec['timeout_seconds'], 3600)
                info = spec['partition']
                self.assertEqual(info['name'], part)
                self.assertEqual(info['full_commands'], checks.definition(group)['commands'])
                self.assertEqual(sorted(info['selected_indices'] + info['omitted_indices']),
                                 list(range(len(info['full_commands']))))
                self.assertEqual(spec['commands'][3:],
                                 [info['full_commands'][i] for i in info['selected_indices']])
                selected.extend(info['selected_indices'])
            self.assertEqual(sorted(selected), list(range(len(full['commands']) - 3)))
        for group in ('source-integrity', 'source-contracts', 'native-runtime'):
            with self.assertRaisesRegex(ValueError, 'producer partition'):
                checks.plan(group, partition='remaining')

    def test_ci_preflight_keeps_hosted_checks_and_precedes_heavy_builds(self):
        commands = checks.plan('ci-preflight')
        expected = [['python3', 'scripts/' + name + '.py'] for name in (
            'check_whitespace', 'test_check_whitespace', 'test_check_pr_size',
            'test_source_edit_contract',
            'test_check_fixture_budget', 'test_check_fixture_references',
            'test_ci_profiles', 'test_ci_source_checks', 'test_check_qleisli_sources',
            'test_stage_stdlib_api', 'test_assemble_release_site', 'test_v032_pages_replay',
            'test_ci_rust_producers', 'test_ci_rust_artifacts', 'test_rust_test_partition',
            'test_run_rust_tests', 'test_native_verification_scheduler', 'test_ci_actions',
            'test_v034_transfer', 'test_v034_native', 'test_v035_hosts', 'test_v035_transfer',
            'test_v035_candidate', 'test_v035_public', 'test_v035_pair', 'test_v036_candidate',
            'test_v036_public', 'test_v036_pair', 'test_v036_review', 'test_check_release_tag',
            'test_build_pinned_gmp', 'test_build_paired_native', 'test_gmp_relink',
            'test_rehearse_source_companion',
            'test_check_gmp_boundary', 'check_gmp_boundary', 'test_check_rinf_limits', 'check_rinf_limits',
            'test_check_rinf_ledger', 'check_rinf_ledger',
            'test_check_wide_phase_cross', 'test_measure_wide_limits', 'test_check_wide_dependencies',
            'test_check_wide_differential',
            'test_legacy_kernel',
            'test_refresh_current_proof_records', 'test_check_release_ready',
            'test_measure_ci', 'test_run_native_ci', 'test_native_driver_bundle', 'test_package_lean_kernel',
            'test_archive_lean_kernel', 'test_run_kernel_tests', 'test_qdb_experiment',
            'test_check_installed_qdb')]
        expected.append(['python3', '-I', '-S', 'qdb/test_worker.py'])
        expected[expected.index(['python3', 'scripts/test_check_release_ready.py'])].extend((
            'SyntheticRelease.test_smoke_workflow_cannot_issue_release_receipts',
            'SyntheticRelease.test_v032_approval_binds_the_exact_candidate_and_review',
            'SyntheticRelease.test_v033_approval_binds_the_candidate_tree_and_all_companion_locks',
            'SyntheticRelease.test_v034_approval_binds_the_candidate_tree_and_all_companion_locks',
            'SyntheticRelease.test_v035_approval_binds_the_candidate_tree_and_all_companion_locks',
            'SyntheticRelease.test_v036_approval_binds_the_candidate_tree_and_all_companion_locks',
        ))
        self.assertEqual(commands, expected)
        workflow = (checks.ROOT / '.github/workflows/ci.yml').read_text()
        changes = workflow.split('  changes:\n')[1].split('  check-rust:\n')[0]
        self.assertIn('--checks ci-preflight --output', changes)
        self.assertIn('${{ runner.temp }}/ci-preflight/', changes)
        self.assertLess(changes.index('--checks ci-preflight'), changes.index('id: select'))
        # The complete-tree check is part of local plans, not a late inline job.
        self.assertNotIn('git diff --check', workflow)

    def test_partitioned_execution_reports_only_its_selected_commands(self):
        for part in ('differential', 'remaining'):
            with self.subTest(part=part), tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / 'out'
                log = Path(directory) / 'command.log'; log.write_text('synthetic command result')
                def result(task, *_args):
                    return dict(status='passed', log=str(log), commands=[])
                with (patch.object(checks, 'snapshot', return_value=dict(head='bound-source')),
                      patch.dict(checks.os.environ, {'GITHUB_SHA': 'bound-source'}),
                      patch.object(checks, 'digest', return_value='bound-bytes'),
                      patch.object(checks, 'toolchain', return_value={}),
                      patch.object(checks.ci_runtime, 'run_task', side_effect=result) as run,
                      contextlib.redirect_stdout(io.StringIO())):
                    self.assertEqual(checks.execute('rust-latest', None, output, partition=part), 0)
                report = json.loads((output / 'results.json').read_text())
                expected = checks.plan('rust-latest', partition=part)
                self.assertEqual([row['argv'] for row in report['commands']], expected)
                self.assertEqual(run.call_count, len(expected))
                info = report['plan']['partition']
                self.assertEqual(info['name'], part)
                self.assertTrue(info['omitted_indices'])
                self.assertFalse(set(info['selected_indices']) & set(info['omitted_indices']))

    def test_linked_inventory_identities_precede_heavy_lane_scheduling(self):
        commands = checks.plan('source-integrity')
        self.assertEqual(commands[:4], [
            ['python3', 'scripts/check_schema_registry.py', '--source-only'],
            ['python3', 'scripts/check_initial_guarantees.py'],
            ['python3', 'scripts/check_verification_inventory.py'],
            ['python3', 'scripts/check_production_coverage.py'],
        ])
        self.assertEqual(commands[4:], [
            ['python3', 'scripts/check_input_corpus.py'],
            ['python3', 'scripts/test_current_source_fixtures.py'],
            ['python3', 'scripts/test_observation_sources.py'],
            ['python3', 'scripts/test_execution_view_encoding.py'],
            ['python3', 'scripts/test_engineering_pure_tensor_native.py', '--baseline-only'],
            ['python3', 'scripts/test_engineering_openqasm_native.py', '--baseline-only'],
            ['python3', 'scripts/test_public_effects_first.py'],
            ['python3', 'scripts/test_stdlib_boundary_first.py'],
            ['python3', 'scripts/test_empty_basis_first.py'],
            ['python3', 'scripts/test_generic_dormant_first.py'],
            ['python3', 'scripts/test_native_edition_first.py'],
            ['python3', 'scripts/test_prelude_first.py'],
            ['python3', 'scripts/test_history_index.py'],
            ['python3', 'scripts/test_finite_adts_first.py'],
            ['python3', 'scripts/test_qmatch_source_coupling_history.py'],
            ['python3', 'scripts/test_clean_marginal_first.py'],
            ['python3', 'scripts/test_uncompute_boundary_first.py'],
            ['python3', 'scripts/test_signal_relations_first.py'],
        ])
        later = checks.plan('repository-integrity')
        self.assertIn(['python3', 'scripts/test_check_production_coverage.py'], later)
        self.assertIn(['python3', 'scripts/check_production_coverage.py'], later)

    def test_preparation_precedes_consumers_and_binds_toolchains(self):
        for group in ('rust-latest', 'rust-msrv'):
            spec = checks.describe(group)
            commands = checks.plan(group)
            self.assertEqual(commands[:3], checks.plan('native-runtime'))
            self.assertEqual(spec['preparation_commands'], 3)
            self.assertIn('lean', spec['tools'])
            self.assertIn('QLEISLI_KERNEL', spec['environment'])
            start = spec['preparation_commands'] + (group == 'rust-latest')
            self.assertEqual(commands[start],
                             ['python3', 'scripts/check_rust_test_partition.py', '--group', group])
            import check_rust_test_partition as partition
            heavy, rest = partition.selection(group, checks.definition(group)['commands'])
            self.assertEqual(heavy, ['frontend_ownership_differential', 'input_corpus', 'source_ir_correspondence'])
            self.assertEqual(len(rest), 135)
            self.assertIn('catalogue_source', rest)
            self.assertIn('interop_source', rest)
            self.assertIn('qraii', rest)
            self.assertIn('access_algorithms', rest)
            self.assertIn('analysis_cli', rest)
            self.assertIn('analysis_prototypes', rest)
            self.assertIn('local_qrates', rest)
            self.assertIn('logical_register_width', rest)
            self.assertIn('shor21', rest)
            self.assertIn('ordinary_nominal_execution', rest)
            self.assertIn('rinf_scalar', rest)
            self.assertIn('selected_ordinary_execution', rest)
            self.assertIn('selected_runtime_execution', rest)
            self.assertIn('source_evidence_diagnostics', rest)
            self.assertTrue(all(argv[:3] == ['python3', 'scripts/run_kernel_tests.py', '--']
                                for argv in (commands[start + 1], commands[start + 3])))
        with patch.object(checks, 'definition', return_value={'prepare': ['loop']}):
            with self.assertRaisesRegex(ValueError, 'cyclic'):
                checks.describe('loop')

    def test_tool_mismatch_refuses_commands_and_retains_unexecuted_plan(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'out'
            with (patch.object(checks, 'snapshot', return_value=dict(head='a')),
                  patch.dict(checks.os.environ, {'GITHUB_SHA': 'a'}),
                  patch.object(checks, 'toolchain', side_effect=ValueError('toolchain mismatch')),
                  patch.object(checks.ci_runtime, 'run_task') as run):
                self.assertEqual(checks.execute('source-integrity', None, output), 1)
                run.assert_not_called()
            report = json.loads((output / 'results.json').read_text())
            self.assertEqual(report['status'], 'failed')
            self.assertEqual(report['error'], 'toolchain mismatch')
            self.assertTrue(all(row['status'] == 'not-run' for row in report['commands']))

    def test_event_commit_mismatch_refuses_tool_probes_and_commands(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'out'
            with (patch.object(checks, 'snapshot', return_value=dict(head='a')),
                  patch.dict(checks.os.environ, {'GITHUB_SHA': 'b'}),
                  patch.object(checks, 'toolchain') as probe,
                  patch.object(checks.ci_runtime, 'run_task') as run):
                self.assertEqual(checks.execute('source-integrity', None, output), 1)
                probe.assert_not_called()
                run.assert_not_called()
            report = json.loads((output / 'results.json').read_text())
            self.assertEqual(report['error'], 'source checks differ from the exact event commit')
            self.assertTrue(all(row['status'] == 'not-run' for row in report['commands']))

    def test_tool_versions_are_checked_without_installing(self):
        spec = dict(tools={'python': dict(command=['python3', '--version'], pattern=r'Python 3\.11\.[0-9]+')})
        for version, code, accepted in [('Python 3.11.15', 0, True), ('Python 3.10.2', 0, False), ('Python 3.11.15', 1, False)]:
            with patch.object(checks.subprocess, 'run', return_value=subprocess.CompletedProcess([], code, version, '')):
                if accepted:
                    self.assertEqual(checks.toolchain(spec, {})['python']['version'], version)
                else:
                    with self.assertRaisesRegex(ValueError, 'toolchain mismatch'):
                        checks.toolchain(spec, {})

    def test_native_version_probe_requires_reviewed_package_metadata(self):
        spec = checks.describe("native-runtime")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            package = root / "lean-kernel"
            package.mkdir()
            for name in METADATA:
                (package / name).write_bytes((checks.ROOT / "lean-kernel" / name).read_bytes())
            (package / "lakefile.lean").write_text("-- alternate configuration\n")
            with patch.object(checks, "ROOT", root), patch.object(checks.subprocess, "run") as run:
                with self.assertRaisesRegex(ValueError, "only lakefile.toml"):
                    checks.toolchain(spec, {})
                run.assert_not_called()

    def test_native_source_checks_require_the_approved_lean_build(self):
        spec = checks.describe("native-runtime")
        self.assertEqual(spec["environment"]["ELAN_TOOLCHAIN"], "leanprover/lean4:v4.35.0")
        probe = spec["tools"]["lean"]
        approved = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
        for target in ("x86_64-unknown-linux-gnu", "arm64-apple-darwin24.6.0"):
            current = f"Lean (version 4.35.0, {target}, commit {approved}, Release)"
            for version in (current, current.replace("4.35.0", "4.30.0"),
                            current.replace(approved, "a" * 40)):
                with self.subTest(version=version), patch.object(
                        checks.subprocess, "run",
                        return_value=subprocess.CompletedProcess([], 0, version, "")):
                    if version == current:
                        self.assertEqual(checks.toolchain({"tools": {"lean": probe}}, {})["lean"]["version"],
                                         current)
                    else:
                        with self.assertRaisesRegex(ValueError, "toolchain mismatch"):
                            checks.toolchain({"tools": {"lean": probe}}, {})

    def test_repository_checks_keep_prior_coverage_and_separate_continuity(self):
        commands = checks.plan('repository-integrity')
        self.assertEqual(checks.definition('repository-integrity')['lanes'], ['local-full', 'local-release'])
        self.assertIn(['python3', 'scripts/check_fixture_archives.py', '--git-baseline'], commands)
        codec = ['python3', 'scripts/test_current_metadata.py']
        self.assertEqual(commands.count(codec), 1)
        successor = ['python3', 'scripts/test_check_successor_continuity.py']
        self.assertEqual(commands.count(successor), 1)
        self.assertEqual(commands[commands.index(successor) - 1],
                         ['python3', 'scripts/test_check_initial_guarantees.py'])
        product_archive = ['python3', 'scripts/test_check_macos_product_archive.py']
        self.assertEqual(commands.count(product_archive), 1)
        signing = ['python3', 'scripts/test_macos_signing_notarization.py']
        self.assertEqual(commands.count(signing), 1)
        # The #278 capacity ledger follows the inventory freeze; its own tests run first.
        ledger = [['python3', 'scripts/test_check_native_capacity_dispositions.py'],
                  ['python3', 'scripts/check_native_capacity_dispositions.py']]
        start = commands.index(ledger[0])
        self.assertEqual(commands[start - 1:start + 2],
                         [['python3', 'scripts/check_verification_inventory.py'], *ledger])
        self.assertEqual([commands.count(command) for command in ledger], [1, 1])
        commands = [command for command in commands
                    if command not in (codec, successor, product_archive, signing, *ledger)]
        # Keep the full release-policy suite local and one negative smoke test hosted.
        release = ['python3', 'scripts/test_check_release_ready.py']
        self.assertNotIn(release, commands)
        self.assertNotIn(release, checks.plan('ci-preflight'))
        self.assertIn('    python3 scripts/test_check_release_ready.py\n',
                      (checks.ROOT / 'scripts/validate_local.sh').read_text())
        prior = commands[:8] + [release] + commands[8:]
        # Bind the exact prior coverage and order, independent of the manifest.
        import hashlib
        self.assertEqual(len(commands), 33)
        self.assertEqual(hashlib.sha256(json.dumps(prior).encode()).hexdigest(),
                         'ad1d29d1bdf9374234a3357e304041b4aaeae64a08a9138b326103079768e254')
        workflow = (checks.ROOT / '.github/workflows/ci.yml').read_text()
        self.assertIn('group repository-integrity', (checks.ROOT / 'scripts/validate_local.sh').read_text())
        self.assertIn('uses: ./.github/actions/source-check', workflow)
        self.assertIn('scripts/check_constitution.py "${base_args[@]}"', workflow)

    def test_family_proofs_and_native_checks_run_together(self):
        workflow = (checks.ROOT / '.github/workflows/ci.yml').read_text()
        command = 'bash experimental/family-induction/run.sh'
        body = workflow.split('\n  check-qleisli:\n', 1)[1].split('\n\n  ', 1)[0]
        call = f'        run: {command} --cli target/debug/qleisli\n'
        self.assertEqual(body.count(call), 1)
        self.assertLess(body.index('build --locked --bin qleisli'), body.index(call))
        local = (checks.ROOT / 'scripts/validate_local.sh').read_text()
        self.assertIn(f'    proofs\n    rust\n    {command} target/debug/qleisli\n', local)

    def test_parallel_family_replay_is_isolated_and_joins_both_results(self):
        # Run the hosted controller and the real harness with inert build commands.
        from ci_lean_build import BOOTSTRAP, LIBRARY, proof_build
        workflow = (checks.ROOT / '.github/workflows/ci.yml').read_text()
        job = workflow.split('\n  check-lean-kernel:\n', 1)[1].split('\n\n  ', 1)[0]
        step = job.split('alongside the family proofs\n', 1)[1].split('\n      - ', 1)[0]
        self.assertIn('python3 scripts/ci_lean_build.py library "$RUNNER_TEMP/library-audit.json"', step)
        tools = """#!/usr/bin/env bash
set -eu
live=.lake/build/lib/lean
case "$0 $*" in
  *'/lake build +QleisliKernel.Interference +Protocol.Qirf')
    echo imports >> events
    if [[ $fail == imports ]]; then exit 41; fi
    if [[ $fail == copy ]]; then exit 0; fi
    mkdir -p "$live"
    echo original > "$live/input.olean" ;;
  *'/lake build QleisliKernel +Main')
    echo build >> events
    echo changed > "$live/input.olean"
    if [[ $fail == build ]]; then exit 42; fi ;;
  *'/lake env lean -DwarningAsError=true Audit.lean')
    echo audit >> events
    if [[ $fail == audit ]]; then exit 43; fi ;;
  *'/leanchecker --fresh FamilyReplay')
    echo replay >> events
    snapshot=${LEAN_PATH#*:}
    [[ $LEAN_NUM_THREADS == 1 && $snapshot != *:* ]]
    [[ ! "$snapshot/input.olean" -ef "$live/input.olean" ]]
    [[ $(cat "$snapshot/input.olean") == original ]]
    if [[ $fail == replay ]]; then exit 44; fi ;;
  *'/lean '*|*'/leanchecker CheckProposals') ;;
  *) exit 45 ;;
esac
"""
        for fail, status in [('none', 0), ('imports', 41), ('copy', 1),
                             ('build', 42), ('audit', 43), ('replay', 44)]:
            with self.subTest(fail=fail), tempfile.TemporaryDirectory(prefix='family checks ') as tmp:
                root = Path(tmp)
                kernel = root / 'lean-kernel'
                kernel.mkdir()
                harness = Path('experimental/family-induction/run.sh')
                (root / harness).parent.mkdir(parents=True)
                (root / harness).write_bytes((checks.ROOT / harness).read_bytes())
                for name in ('lake', 'lean', 'leanchecker'):
                    (root / name).write_text(tools)
                    (root / name).chmod(0o755)
                env = dict(os.environ, PATH=f'{root}:{os.environ["PATH"]}', TMPDIR=tmp, fail=fail)
                def phase(targets):
                    subprocess.run(['lake', 'build', *targets], cwd=kernel, env=env, check=True)

                report = {}
                try:
                    proof_build(kernel, root, env, lambda: phase(['+' + n for n in BOOTSTRAP]),
                                lambda: phase(LIBRARY), report)
                    actual = 0
                except subprocess.CalledProcessError as error:
                    actual = error.returncode
                except FileNotFoundError:
                    actual = 1
                except ValueError:
                    actual = report['family_status']
                self.assertEqual(actual, status)
                expected = ['imports']
                if fail not in ('imports', 'copy'):
                    expected.extend(['build', 'replay'])
                    if fail != 'build':
                        expected.append('audit')
                self.assertCountEqual((kernel / 'events').read_text().splitlines(), expected)

    def test_smoke_checker_and_frontend_report_are_bound_before_further_commands(self):
        for case in ('success', 'local', 'missing', 'failed', 'tamper', 'rebuild', 'omitted'):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                output = root / 'evidence'
                audit = output / 'lean-source-audit.json'
                calls = []

                def execute(task, cwd, step, timeout, env):
                    calls.append(task['commands'][0])
                    kernel = Path(env['QLEISLI_KERNEL'])
                    key = 'QLEISLI_CI_AUDIT_REPORT'
                    if len(calls) == 1:
                        kernel.parent.mkdir(parents=True)
                        kernel.write_bytes(b'checker')
                        if case == 'local':
                            self.assertNotIn(key, env)
                        else:
                            self.assertEqual(env[key], str(audit.resolve()))
                            if case != 'missing':
                                audit.write_text(json.dumps(dict(
                                    status='failed' if case == 'failed' else 'passed',
                                    native=dict(executable=checks.digest(kernel)))))
                    else:
                        self.assertNotIn(key, env)
                        if case == 'tamper':
                            audit.write_bytes(b'changed')
                        elif case == 'rebuild':
                            kernel.write_bytes(b'changed')
                    return dict(status='passed', commands=[])

                commands = checks.plan('native-runtime')
                self.assertEqual(commands[0], ['python3', 'scripts/ci_lean_build.py', 'native'])
                self.assertEqual(commands[-1][-2:], ['-DwarningAsError=true', 'lean-kernel/Audit.lean'])
                if case == 'omitted':
                    commands.pop(0)
                github = {} if case == 'local' else dict(GITHUB_JOB='check-qleisli')
                with (patch.object(checks, 'ROOT', root / 'checkout'),
                      patch.object(checks, 'snapshot', return_value=dict(head='a')),
                      patch.dict(checks.os.environ, github, clear=True),
                      patch.object(checks, 'plan', return_value=commands),
                      patch.object(checks, 'toolchain', return_value={}),
                      patch.object(checks.ci_runtime, 'run_task', side_effect=execute),
                      contextlib.redirect_stderr(io.StringIO())):
                    result = checks.execute('native-runtime', None, output)
                self.assertEqual(result, 0 if case in ('success', 'local') else 1)
                if case in ('missing', 'failed', 'omitted'):
                    self.assertEqual(len(calls), int(case != 'omitted'))
                if case == 'success':
                    report = json.loads((output / 'results.json').read_bytes())
                    self.assertEqual(report['lean_frontend']['sha256'], checks.digest(audit))
                    self.assertEqual(report['lean_frontend']['kernel'], report['kernel']['sha256'])

    def test_local_source_compiler_matches_nested_cargo_profile(self):
        # VM22 runs an integration test that can replace target/debug/qleisli.
        # Exercise the shell build invocation with conflicting ambient values.
        source = (checks.ROOT / 'scripts/validate_local.sh').read_text()
        body = source.split('rust() {', 1)[1].split('\n}', 1)[0]
        script = """
set -e
prepare_compiler_gmp() { return 0; }
group() { return 0; }
python3() { return 0; }
cargo() {
    echo "$*"
    echo "$CARGO_PROFILE_DEV_DEBUG $CARGO_PROFILE_TEST_DEBUG $CARGO_INCREMENTAL"
}
rust() {
""" + body + "\n}\nrust\n"
        names = ('CARGO_PROFILE_DEV_DEBUG', 'CARGO_PROFILE_TEST_DEBUG', 'CARGO_INCREMENTAL')
        env = dict(os.environ, **dict.fromkeys(names, '1'))
        lines = subprocess.check_output(['bash', '-c', script], text=True, env=env).splitlines()
        expected = checks.ci_runtime.execution_environment()
        self.assertEqual(lines, ['+1.99.1 build --locked --bin qleisli',
                                 ' '.join(expected[key] for key in names)])

    def test_source_semantics_rejects_replaced_compiler_after_successful_command(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            compiler, output = root / 'qleisli', root / 'out'
            compiler.write_bytes(b'original')

            def rebuild(*args):
                compiler.write_bytes(b'rebuilt')
                return dict(status='passed', commands=[])

            with (patch.object(checks, 'snapshot', return_value=dict(head='a')),
                  patch.dict(checks.os.environ, {'GITHUB_SHA': 'a'}, clear=True),
                  patch.object(checks, 'plan', return_value=[['cargo', 'test']]),
                  patch.object(checks, 'toolchain', return_value={}),
                  patch.object(checks.ci_runtime, 'run_task', side_effect=rebuild),
                  contextlib.redirect_stderr(io.StringIO())):
                self.assertEqual(checks.execute('source-semantics', compiler, output), 1)
            report = json.loads((output / 'results.json').read_text())
            self.assertEqual(report['status'], 'failed')
            self.assertEqual(report['error'], 'compiler changed during checks')

    def test_local_validation_rejects_a_changed_checkout_even_without_errexit(self):
        # Run the actual final case arm and success message without the expensive
        # build steps. Bash 3.2 can ignore errexit for a failed [[ ... ]].
        source = (checks.ROOT / "scripts/validate_local.sh").read_text()
        tail = source.split("if [[ $mode == release ]]; then site; else group book; fi", 1)[1]
        script = """
set +e
mode=$1
head=original
out=fixture
git() {
  case $1 in
    rev-parse) echo "$observed" ;;
    status) echo "$changes"; return "$exit_code" ;;
  esac
}
observed=$2
changes=$3
exit_code=$4
case "$mode" in
  full|release)
""" + tail
        for mode in ("full", "release"):
            for head, changes, code, ok in (("original", "", "0", True), ("changed", "", "0", False),
                                            ("original", "?? untracked", "0", False), ("original", "", "1", False)):
                with self.subTest(mode=mode, head=head, changes=changes, code=code):
                    result = subprocess.run(["/bin/bash", "-c", script, "validate", mode, head, changes, code],
                                            text=True, capture_output=True, check=False)
                    self.assertEqual(result.returncode == 0, ok, result.stderr)
                    self.assertEqual("checks passed" in result.stdout, ok)

    def test_kernel_job_uses_only_the_matching_source_diagnostic_inputs(self):
        workflow = (checks.ROOT / ".github/workflows/ci.yml").read_text()
        step = workflow.split("Exercise exact scalar arithmetic and source diagnostics\n", 1)[1]
        shell = textwrap.dedent(step.split("run: |\n", 1)[1].split("\n        shell:", 1)[0])
        # Execute the hosted selector and its final cmp. The kernel job itself
        # runs the Lean producer, while this routing test checks the exact files.
        probe = r"""
set -euo pipefail
lake() {
  [[ $5 == ../tests/fixtures/source_evidence_v031/Diagnostic.lean ]] || return 0
  for name in Qlirgo.toml main.qli bridge.qli leaf.qli main.qirf; do
    cmp "$6/$name" "../tests/fixtures/source_evidence_v031/$name"
  done
  cmp "$6/main.qlr" "$EXPECTED/main.qlr"
  cat "$EXPECTED/refusal.txt"
}
"""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lean-kernel").mkdir()
            (root / "tests").symlink_to(checks.ROOT / "tests", target_is_directory=True)
            for version in ("0.3.1", "0.3.2", "0.3.3", "0.3.4", "0.3.5", "0.3.6", "0.3.7"):
                (root / "Cargo.toml").write_text(f'[package]\nversion = "{version}"\n')
                expected = checks.ROOT / "tests/fixtures" / ("source_evidence_v" + version.replace(".", ""))
                result = subprocess.run(["bash", "-c", probe + shell], cwd=root / "lean-kernel",
                                        env=os.environ | {"EXPECTED": str(expected)}, capture_output=True, text=True)
                with self.subTest(version=version):
                    if version == "0.3.7":
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn("Missing source-evidence diagnostic fixture", result.stderr)
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)

    def test_v032_local_modes_select_the_support_route_and_authenticate_before_builds(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            candidate = root / "candidate"
            scripts = candidate / "scripts"
            scripts.mkdir(parents=True)
            validate = scripts / "validate_local.sh"
            validate.write_bytes((checks.ROOT / "scripts/validate_local.sh").read_bytes())

            def git(*args):
                return subprocess.check_output(
                    ["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                     "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *args],
                    cwd=candidate, text=True, stderr=subprocess.PIPE,
                ).strip()

            git("init", "--quiet")
            manifest = candidate / "Cargo.toml"
            manifest.write_text('[package]\nversion = "0.3.1"\n', encoding="utf-8")
            git("add", ".")
            git("commit", "--quiet", "-m", "baseline fixture")
            base = git("rev-parse", "HEAD")
            manifest.write_text('[package]\nversion = "0.3.2"\n', encoding="utf-8")
            git("commit", "--quiet", "-am", "candidate fixture")
            head = git("rev-parse", "HEAD")

            verifier = root / "reviewer checkout"
            (verifier / "scripts").mkdir(parents=True)
            trace = root / "trace.jsonl"
            dispatcher = root / "dispatcher.py"
            dispatcher.write_text(r"""
import json
import os
import sys
from pathlib import Path

with Path(os.environ["QLEISLI_ROUTE_TEST_TRACE"]).open("a", encoding="utf-8") as stream:
    stream.write(json.dumps(sys.argv[1:]) + "\n")
script = Path(sys.argv[1]).name
if script in {"check_v032_requirements.py", "check_v033_requirements.py", "check_v034_requirements.py",
              "check_v035_requirements.py", "check_v036_requirements.py"}:
    if os.environ.get("QLEISLI_ROUTE_TEST_APPROVAL_FAILURE") == "1":
        raise SystemExit(82)
    print(json.dumps({"status": "fixture approval"}))
elif script == "check_pr_size.py":
    raise SystemExit(81)
elif script not in {"ci_profiles.py", "check_maintained_support.py"}:
    raise SystemExit(f"unexpected validation command {sys.argv[1]}")
""", encoding="utf-8")
            bash_env = root / "environment.sh"
            bash_env.write_text("""
python3() {
  if [[ "$1" == -c ]]; then
    command python3 "$@"
  else
    command python3 "$QLEISLI_ROUTE_TEST_DISPATCHER" "$@"
  fi
}
""", encoding="utf-8")
            env = {key: value for key, value in os.environ.items()
                   if key not in {"RELEASE_VERIFIER_ROOT", "RELEASE_REQUIREMENTS_BASE", "RELEASE_APPROVAL_COMMIT"}}
            env.update(GITHUB_ACTIONS="false", BASH_ENV=str(bash_env), TMPDIR=str(root),
                       QLEISLI_ROUTE_TEST_TRACE=str(trace), QLEISLI_ROUTE_TEST_DISPATCHER=str(dispatcher),
                       PYTHONPATH=str(checks.ROOT / "scripts"))

            def run(mode, updates=None):
                trace.unlink(missing_ok=True)
                completed = subprocess.run(
                    ["bash", str(validate), mode, base], cwd=candidate, text=True, capture_output=True,
                    env=env | (updates or {}), timeout=30,
                )
                calls = [json.loads(line) for line in trace.read_text().splitlines()] if trace.exists() else []
                return completed, calls

            missing, calls = run("release")
            self.assertNotEqual(missing.returncode, 0)
            self.assertIn("trusted verifier checkout", missing.stderr)
            self.assertFalse(calls)

            requirements, approval = "a" * 40, "b" * 40
            variables = dict(RELEASE_VERIFIER_ROOT=str(verifier), RELEASE_REQUIREMENTS_BASE=requirements,
                             RELEASE_APPROVAL_COMMIT=approval)
            same_checkout, calls = run("release", variables | {"RELEASE_VERIFIER_ROOT": str(candidate)})
            self.assertEqual(same_checkout.returncode, 2)
            self.assertIn("outside the candidate", same_checkout.stderr)
            self.assertFalse(calls)
            refused, calls = run("release", variables | {"QLEISLI_ROUTE_TEST_APPROVAL_FAILURE": "1"})
            self.assertEqual(refused.returncode, 82, refused.stderr)
            self.assertEqual(len(calls), 1)
            self.assertFalse(list(root.glob("qleisli-validation.*/v032-requirements-approval.json")))
            release, calls = run("release", variables)
            self.assertEqual(release.returncode, 81, release.stderr)
            self.assertEqual(calls, [[str(verifier / "scripts/check_v032_requirements.py"),
                                      "--root", str(candidate), "--base-ref", requirements,
                                      "--approval-commit", approval],
                                     ["scripts/check_pr_size.py", "--base", base, "--head", head]])
            receipts = list(root.glob("qleisli-validation.*/v032-requirements-approval.json"))
            self.assertEqual(len(receipts), 1)
            self.assertEqual(json.loads(receipts[0].read_text()), {"status": "fixture approval"})

            distribution, calls = run("distribution")
            self.assertEqual(distribution.returncode, 0, distribution.stderr)
            self.assertEqual(calls[0][:4], ["scripts/ci_profiles.py", "--checks", "native-runtime", "--output"])
            output = Path(calls[0][4]).parent
            self.assertEqual(calls[1:], [
                ["scripts/check_maintained_support.py", "--commit", head, "--kernel",
                 str(candidate / "lean-kernel/.lake/build/bin/qleisli-kernel"), "--kernel-report",
                 str(output / "native-runtime/results.json"), "--work", str(output / "maintained-support")],
            ])

            for version, profile in (("0.3.3", "v033"), ("0.3.4", "v034"), ("0.3.5", "v035"),
                                     ("0.3.6", "v036")):
                manifest.write_text(f'[package]\nversion = "{version}"\n', encoding="utf-8")
                git("commit", "--quiet", "-am", "aligned candidate fixture")
                head = git("rev-parse", "HEAD")
                distribution, calls = run("distribution")
                self.assertEqual(distribution.returncode, 0, distribution.stderr)
                self.assertEqual([entry[0] for entry in calls],
                                 ["scripts/ci_profiles.py", "scripts/check_maintained_support.py"])
                self.assertEqual(calls[1][1:3], ["--commit", head])
                self.assertIn("--kernel-report", calls[1])
                refused, calls = run("release", variables | {"QLEISLI_ROUTE_TEST_APPROVAL_FAILURE": "1"})
                self.assertEqual(refused.returncode, 82)
                self.assertEqual(calls, [[str(verifier / f"scripts/check_{profile}_requirements.py"),
                                          "--root", str(candidate), "--base-ref", requirements,
                                          "--approval-commit", approval]])
                release, calls = run("release", variables)
                self.assertEqual(release.returncode, 81)
                self.assertEqual(len(list(root.glob(f"qleisli-validation.*/{profile}-requirements-approval.json"))), 1)

            manifest.write_text('[package]\nversion = "0.3.7"\n', encoding="utf-8")
            git("commit", "--quiet", "-am", "future release fixture")
            unknown, calls = run("release")
            self.assertEqual(unknown.returncode, 2)
            self.assertIn("No reviewed local release lane", unknown.stderr)
            self.assertFalse(calls)

    def test_shared_contract_commands_preserve_both_existing_consumers(self):
        commands = checks.plan('source-contracts', Path('/selected/qleisli'))
        self.assertEqual(sum(argv[0] == '/selected/qleisli' for argv in commands), 2)
        self.assertEqual(commands[2], ['python3', 'scripts/current_source_fixtures.py',
                                      '--check', '/selected/qleisli',
                                      'tests/fixtures/lean_phase_layout/first_source'])
        self.assertEqual({argv[1] for argv in commands if argv[0] == 'python3'}, {
            'scripts/current_source_fixtures.py',
            'scripts/test_lean_phase_layout.py', 'scripts/test_lean_interference.py',
            'scripts/test_lean_qft.py', 'scripts/test_lean_qpe.py',
            'scripts/test_lean_controlled_power.py', 'scripts/test_cli_json.py',
            'scripts/test_public_effects.py'})
        workflow = (checks.ROOT / '.github/workflows/ci.yml').read_text()
        local = (checks.ROOT / 'scripts/validate_local.sh').read_text()
        self.assertNotIn('uses: ./.github/actions/rust-producer', workflow)
        self.assertIn('group source-contracts --compiler target/debug/qleisli', local)
        for group, compiler in [('absent', None), ('source-contracts', None)]:
            with self.assertRaises(ValueError): checks.plan(group, compiler)

    def test_input_binding_detects_unstaged_untracked_and_deleted_files(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            def git(*args):
                subprocess.run(['git', '-c', 'user.name=Test', '-c', 'user.email=test@example.invalid',
                                '-c', 'commit.gpgsign=false', *args], cwd=root, check=True,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            git('init'); (root / 'source').write_text('original'); git('add', 'source'); git('commit', '-m', 'baseline')
            initial = checks.snapshot(root)
            (root / 'source').write_text('changed')
            self.assertNotEqual(initial, checks.snapshot(root))
            (root / 'source').write_text('original')
            self.assertEqual(initial, checks.snapshot(root))
            (root / 'new').write_text('first source')
            added = checks.snapshot(root)
            self.assertNotEqual(initial, added)
            (root / 'new').write_text('modified first source')
            self.assertNotEqual(added, checks.snapshot(root))
            (root / 'source').unlink()
            self.assertNotEqual(initial, checks.snapshot(root))

    def test_failure_preserves_unexecuted_commands_and_never_overwrites_results(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); output = root / 'out'
            commands = [['python3', 'first.py'], ['python3', 'second.py']]
            log = root / 'failed.log'; log.write_text('actual failure')
            failed = dict(status='timed-out', log=str(log), error='command exceeded 3600 seconds', commands=[])
            stderr = io.StringIO()
            with (patch.object(checks, 'snapshot', return_value=dict(head='a')),
                    patch.dict(checks.os.environ, {'GITHUB_SHA': 'a'}),
                    patch.object(checks, 'plan', return_value=commands),
                    patch.object(checks, 'toolchain', return_value={}),
                    patch.object(checks.ci_runtime, 'run_task', return_value=failed),
                    contextlib.redirect_stderr(stderr)):
                self.assertEqual(checks.execute('source-integrity', None, output), 1)
            self.assertIn('command exceeded 3600 seconds', stderr.getvalue())
            self.assertIn('actual failure', stderr.getvalue())
            report = json.loads((output / 'results.json').read_text())
            self.assertEqual([row['status'] for row in report['commands']], ['timed-out', 'not-run'])
            before = (output / 'results.json').read_bytes()
            with self.assertRaises(FileExistsError): checks.execute('source-integrity', None, output)
            self.assertEqual((output / 'results.json').read_bytes(), before)

    def test_preflight_failure_still_has_a_failed_report(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'out'
            self.assertEqual(checks.execute('missing', None, output), 1)
            report = json.loads((output / 'results.json').read_text())
            self.assertEqual(report['status'], 'failed')
            self.assertIn('unknown source-check group', report['error'])

    def test_failed_partition_or_guard_cannot_credit_later_rust_checks(self):
        commands = checks.plan('rust-latest')
        guard = ['python3', 'scripts/check_rust_test_partition.py', '--group', 'rust-latest']
        guard_indices = [index for index, command in enumerate(commands) if command == guard]
        self.assertEqual(len(guard_indices), 2)
        for failure_at in [*guard_indices, *(index + 1 for index in guard_indices)]:
            with self.subTest(failure_at=failure_at), tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / 'out'
                log = Path(directory) / 'command.log'; log.write_text('actual retained failure')
                def result(task, *_args):
                    return dict(status='failed' if int(task['id']) == failure_at else 'passed',
                                error='partition or inventory failed' if int(task['id']) == failure_at else None,
                                log=str(log), commands=[])
                with (patch.object(checks, 'snapshot', return_value=dict(head='bound-source')),
                      patch.dict(checks.os.environ, {'GITHUB_SHA': 'bound-source'}),
                      patch.object(checks, 'digest', return_value='bound-bytes'),
                      patch.object(checks, 'toolchain', return_value={}),
                      patch.object(checks.ci_runtime, 'run_task', side_effect=result) as run,
                      contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO())):
                    self.assertEqual(checks.execute('rust-latest', None, output), 1)
                self.assertEqual(run.call_count, failure_at + 1)
                report = json.loads((output / 'results.json').read_text())
                self.assertEqual([row['argv'] for row in report['commands']], commands)
                self.assertEqual(report['status'], 'failed')
                self.assertTrue(all(row['status'] == 'not-run' for row in report['commands'][failure_at + 1:]))


if __name__ == '__main__':
    unittest.main()
