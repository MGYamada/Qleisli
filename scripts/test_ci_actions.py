#!/usr/bin/env python3
"""Check shared workflow wiring and execute its actual shell adapters locally.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import textwrap
import unittest

from ci_source_checks import describe

ROOT = Path(__file__).resolve().parents[1]


def action(name):
    return (ROOT / '.github/actions' / name / 'action.yml').read_text()


def job(name):
    workflow = (ROOT / '.github/workflows/ci.yml').read_text()
    return re.split(r'(?m)^  [a-z][a-z-]*:\n', workflow.split(f'  {name}:\n')[1])[0]


def action_step(block, name):
    steps = [step for step in re.split(r'(?m)^      - ', block)
             if f'uses: ./.github/actions/{name}\n' in step]
    if len(steps) != 1:
        raise AssertionError(f'expected one {name} caller, found {len(steps)}')
    return steps[0]


class CIActions(unittest.TestCase):
    def test_rust_lint_failure_precedes_native_preparation_and_complete_suite(self):
        producer = action('rust-producer')
        name = 'Reject Rust lint failures before native preparation and tests'
        self.assertLess(producer.index('Install the pinned Rust tools'), producer.index(name))
        self.assertLess(producer.index(name), producer.index('Run the complete assigned Rust commands'))
        block = producer.split('    - name: ' + name + '\n')[1].split('    - name: ')[0]
        script = textwrap.dedent(block.split('      run: |\n')[1])
        for profile, command in [
            ('latest', 'cargo +1.99.1 clippy --locked --all-targets -- -D warnings'),
            ('msrv', 'python3 scripts/run_msrv.py clippy --locked --all-targets -- -D warnings'),
        ]:
            with self.subTest(profile=profile), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                recorded = directory / 'arguments'
                for binary in ('cargo', 'python3'):
                    executable = directory / binary
                    executable.write_text('#!/bin/sh\nprintf "%s\\n" "$*" > "$CI_LINT_ARGUMENTS"\nexit 23\n')
                    executable.chmod(0o755)
                result = subprocess.run(
                    ['bash', '-e', '-c', script], cwd=ROOT,
                    env=os.environ | dict(PATH=str(directory) + os.pathsep + os.environ['PATH'],
                                          RUST_PROFILE=profile, CI_LINT_ARGUMENTS=str(recorded)),
                    capture_output=True, text=True,
                )
                self.assertEqual(result.returncode, 23, result.stderr)
                self.assertEqual(recorded.read_text().strip(), command.split(' ', 1)[1])

    def test_hosted_validation_covers_push_pr_completion_and_release(self):
        workflow = (ROOT / '.github/workflows/ci.yml').read_text()
        trigger = workflow.split('on:\n')[1].split('\nconcurrency:')[0]
        self.assertIn("  push:\n    branches: ['**']\n    tags: ['v*']\n", trigger)
        # Default PR events include opened, synchronize and reopened.
        self.assertIn('\n  pull_request:\n  workflow_dispatch:\n', trigger)
        self.assertIn('completion_issues:', trigger)
        self.assertIn('completion_pr:', trigger)
        self.assertIn('base: ${{ steps.select.outputs.base }}', job('changes'))
        self.assertIn('CONSTITUTION_BASE: ${{ needs.changes.outputs.base || inputs.release_base ||', job('check-docs'))
        self.assertIn('if: always()', job('required'))
        for name in ('check-rust', 'check-rust-msrv', 'check-distribution'):
            with self.subTest(aggregate=name):
                self.assertIn(
                    "if: always() && needs.changes.result == 'success' && "
                    "needs.changes.outputs.profile == 'full'",
                    job(name),
                )
        self.assertIn('group: ${{ github.workflow }}-${{ github.run_id }}', workflow)
        self.assertIn('cancel-in-progress: false', workflow)
        self.assertIn('--report "$RUNNER_TEMP/pr-size.json"', job('changes'))
        self.assertIn('--hosted --report "$RUNNER_TEMP/fixture-budget.json"', job('changes'))

    def test_pages_permissions_and_artifact_are_limited_to_protected_main(self):
        workflow = (ROOT / '.github/workflows/ci.yml').read_text()
        build, deploy = job('check-docs'), job('deploy-pages')
        trusted = ("github.ref == 'refs/heads/main' && github.repository == 'MGYamada/Qleisli' &&")
        site = job('check-versioned-site')
        self.assertIn('name: qleisli-book-${{ github.sha }}-${{ github.run_attempt }}', build)
        self.assertIn('include-hidden-files: true', build)
        self.assertIn(trusted, deploy)
        self.assertIn("(github.event_name == 'push' ||", deploy)
        self.assertIn("github.event_name == 'workflow_dispatch' && inputs.pages_release != '' "
                      "&& !inputs.release_readiness", deploy)
        self.assertIn('needs: check-docs', deploy)
        self.assertIn('name: github-pages\n', deploy)
        for permission in ('pages: write', 'id-token: write', 'contents: write'):
            self.assertIn(permission, deploy)
            self.assertNotIn(permission, workflow.replace(deploy, ''))
        self.assertIn('name: ${{ needs.check-docs.outputs.book_artifact }}', deploy)
        self.assertIn('name: ${{ steps.release.outputs.site_name }}', deploy)
        self.assertIn('name: ${{ steps.release.outputs.readiness_name }}', deploy)
        self.assertEqual(deploy.count('run-id: ${{ steps.release.outputs.run_id }}'), 2)
        compose = deploy.split('    - name: Compose the main Book with retained release sites', 1)[1]
        self.assertLess(compose.index('scripts/pages_release_input.py'),
                        compose.index('scripts/assemble_release_site.py compose'))
        self.assertIn('--retained "$mirror" --output "$RUNNER_TEMP/site" "${release_args[@]}"', compose)
        self.assertIn('artifact_name: github-pages-${{ github.run_attempt }}', deploy)
        self.assertIn('needs: [changes, check-docs, check-stdlib-api]', site)
        self.assertIn('STDLIB_REFERENCE_SHA256: ${{ needs.check-stdlib-api.outputs.reference_sha256 }}', site)
        prepare = site.split('- name: Prepare the QPTL and doc-gen4 build products', 1)[1]
        build, render = prepare.split('- name: Generate QPTL API HTML at the candidate commit', 1)
        self.assertIn("run: lake build QPTL '@doc-gen4/doc-gen4'", build)
        self.assertIn("LEAN_NUM_THREADS: '2'", build)
        self.assertIn("DOCGEN_SRC: github", render)
        self.assertIn("LEAN_NUM_THREADS: '2'", render)
        self.assertIn('Path("../lake-manifest.json")', render)
        self.assertIn('f"@{name}:srcUri.github"', render)
        self.assertIn('lake build "${source_targets[@]}" QPTL:docs', render)
        self.assertIn('assemble_release_site.py rehearse', site)
        self.assertIn('Mathlib/Algebra/Algebra/Defs.html', site)
        self.assertNotIn('deploy-pages@', site)
        self.assertEqual(workflow.count('uses: actions/deploy-pages@'), 1)

    def test_v031_readiness_receives_the_exact_site_and_audit_attempt(self):
        readiness = job('release-readiness')
        needs = re.search(r'(?m)^    needs: \[([^\]]+)\]$', readiness)
        self.assertIsNotNone(needs)
        self.assertTrue({'check-stable-companion', 'check-versioned-site', 'check-qleisli'}.issubset(
            item.strip() for item in needs[1].split(',')))
        for label, artifact in (
            ('versioned site and its API receipts', 'versioned-site'),
            ('maintained source audit', 'maintained-qleisli'),
        ):
            with self.subTest(artifact=artifact):
                step = readiness.split(f'Download the same-run {label}\n', 1)[1]
                step = step.split('      - name:', 1)[0]
                name = artifact + '-${{ github.sha }}-${{ github.run_attempt }}'
                self.assertIn("if: needs.changes.outputs.product == '0.3.1'", step)
                self.assertIn(f'name: {name}', step)
                self.assertIn('path: ${{ runner.temp }}/release-evidence/' + name, step)
        self.assertIn('audit_sha256: ${{ steps.maintained-audit.outputs.audit_sha256 }}', job('check-qleisli'))
        retained = readiness.split('Retain the successful v0.3.1 tag readiness for Pages promotion\n', 1)[1]
        retained = retained.split('      - name:', 1)[0]
        self.assertIn("github.ref == 'refs/tags/v0.3.1' && steps.readiness.outcome == 'success'", retained)
        self.assertIn('name: v0.3.1-release-readiness-${{ github.sha }}-${{ github.run_attempt }}', retained)

    def test_v031_host_matrix_uses_approved_routes_and_same_run_inputs(self):
        selection = job('v031-companion-routes')
        for expected in ("needs.changes.outputs.product == '0.3.1'", "github.ref == 'refs/tags/v0.3.1'",
                         "github.ref == 'refs/heads/main' && inputs.release_readiness",
                         "scripts/qualify_v031_host.py --matrix"):
            self.assertIn(expected, selection)
        producer = job('v031-companion-host')
        self.assertIn("matrix: ${{ fromJSON(needs.v031-companion-routes.outputs.matrix) }}", producer)
        self.assertIn("distribution-package-${{ github.sha }}-${{ github.run_attempt }}", producer)
        self.assertIn("release-receipt-check-lean-kernel-${{ github.sha }}-${{ github.run_attempt }}", producer)
        self.assertIn("name: v031-companion-host-${{ matrix.route }}-${{ github.sha }}-${{ github.run_attempt }}", producer)
        readiness = job('release-readiness')
        self.assertIn("pattern: v031-companion-host-*-${{ github.sha }}-${{ github.run_attempt }}", readiness)
        self.assertIn("check-qleisli, v031-companion-host]", readiness)

    def test_v031_release_producers_select_only_the_reviewed_pair(self):
        for name, script in (('check-qleisli', 'check_qleisli_sources.py'),
                             ('check-stdlib-api', 'stage_stdlib_api.py')):
            with self.subTest(job=name):
                producer = job(name)
                selector = producer.split('QLEISLI_APPROVED_PAIR:', 1)[1].split('    outputs:', 1)[0]
                if name == 'check-qleisli':
                    self.assertIn("github.event_name == 'push' && github.ref == 'refs/tags/v0.3.1'", selector)
                    self.assertIn("github.event_name == 'workflow_dispatch' && inputs.release_readiness", selector)
                    self.assertNotIn("github.event_name == 'pull_request'", selector)
                    routine = producer.split('    if: >-\n', 1)[1].split('    runs-on:', 1)[0]
                    self.assertIn("(github.event_name == 'pull_request' ||\n"
                                  "      (github.event_name == 'push' && github.ref == 'refs/heads/main') ||\n"
                                  "      (needs.changes.outputs.product == '0.3.1'", routine)
                else:
                    self.assertIn("needs.changes.outputs.product != '0.3.1'", producer)
                self.assertIn("github.ref == 'refs/tags/v0.3.1'", producer)
                self.assertIn("needs.check-lean-kernel.result == 'success'", producer)
                self.assertIn("name: release-receipt-check-lean-kernel-${{ github.sha }}-${{ github.run_attempt }}", producer)
                self.assertIn("RELEASE_KERNEL_RECEIPT_SHA256: ${{ needs.check-lean-kernel.outputs.release_receipt_sha256 }}", producer)
                self.assertIn("scripts/check_release_ready.py --select-release-linux-checker", producer)
                self.assertIn('RELEASE_APPROVAL_COMMIT: ${{ vars.QLEISLI_RELEASE_APPROVAL_COMMIT }}', producer)
                self.assertIn('pair_args=(--approved-release-pair)', producer)
                self.assertIn('scripts/check_qleisli_sources.py --pin "${pair_args[@]}"', producer)
                self.assertIn(f'scripts/{script} --companion "$companion" "${{pair_args[@]}}"', producer)

    def test_v031_pre_tag_pair_is_retained_only_after_pair_validation(self):
        readiness = job('release-readiness')
        self.assertIn('id: readiness', readiness)
        self.assertIn('export RELEASE_V031_PAIR_OUTPUT="$RUNNER_TEMP/v0.3.1-pre-tag-pair.json"', readiness)
        retain = readiness.split('Retain the checked v0.3.1 pre-tag pair\n', 1)[1]
        self.assertIn("if: always() && steps.readiness.outputs.v031_pair_record == 'true'", retain)
        self.assertIn('name: v0.3.1-pre-tag-pair-${{ github.sha }}-${{ github.run_attempt }}', retain)
        self.assertIn('path: ${{ runner.temp }}/v0.3.1-pre-tag-pair.json', retain)

    def shell(self, name, environment, code=0, step=None):
        # Execute the literal run block; GitHub inputs reach it only as env data.
        source = action(name)
        if step is not None:
            source = source.split('    - name: ' + step + '\n')[1]
        block = source.split('      run: |\n')[1].split('    - name:')[0]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fake = root / 'python3'
            fake.write_text(f'#!{sys.executable}\n' +
                            'import json,os,sys\n' +
                            'from pathlib import Path\n' +
                            "Path(os.environ['ARGV_RECORD']).write_text(json.dumps(sys.argv[1:]))\n" +
                            f'raise SystemExit({code})\n')
            fake.chmod(0o755)
            env = os.environ | dict(PATH=str(root) + os.pathsep + os.environ['PATH'],
                                   RUNNER_TEMP=str(root / 'temp with spaces'),
                                   ARGV_RECORD=str(root / 'argv')) | environment
            result = subprocess.run(['bash', '--noprofile', '--norc', '-eo', 'pipefail',
                                     '-c', textwrap.dedent(block)], cwd=root, env=env,
                                    capture_output=True, text=True)
            record = root / 'argv'
            self.assertFalse((root / 'injected').exists())
            return result, json.loads(record.read_text()) if record.exists() else None, env

    def traced_shell(self, name, tool, environment, fail_at=0, code=23):
        # Trace actual adapter calls, including per-child environment and the
        # shell's environment after success. A failed call must stop the block.
        block = action(name).split('      run: |\n')[1].split('    - name:')[0]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fake = root / tool
            fake.write_text(f'#!{sys.executable}\n' +
                            'import json,os,sys\n' +
                            'from pathlib import Path\n' +
                            "path=Path(os.environ['ARGV_RECORD'])\n" +
                            "rows=path.read_text().splitlines() if path.exists() else []\n" +
                            "row=dict(argv=sys.argv[1:],kernel=os.environ.get('QLEISLI_KERNEL'))\n" +
                            "with path.open('a') as stream: stream.write(json.dumps(row)+'\\n')\n" +
                            f'raise SystemExit({code} if len(rows)+1 == {fail_at} else 0)\n')
            fake.chmod(0o755)
            env = os.environ | dict(PATH=str(root) + os.pathsep + os.environ['PATH'],
                                   RUNNER_TEMP=str(root / 'temp with spaces'),
                                   ARGV_RECORD=str(root / 'argv'),
                                   PARENT_ENV_RECORD=str(root / 'parent-env')) | environment
            trailer = '\nprintf "%s" "${QLEISLI_KERNEL-}" > "$PARENT_ENV_RECORD"\n'
            result = subprocess.run(['bash', '--noprofile', '--norc', '-eo', 'pipefail',
                                     '-c', textwrap.dedent(block) + trailer], cwd=root, env=env,
                                    capture_output=True, text=True)
            record, parent = root / 'argv', root / 'parent-env'
            rows = [json.loads(line) for line in record.read_text().splitlines()] if record.exists() else []
            self.assertFalse((root / 'injected').exists(), 'input executed as shell code')
            return result, rows, parent.read_text() if parent.exists() else None

    def test_rust_toolchain_adapter_preserves_arguments_and_default_scope(self):
        cases = [
            ('1.99.1', 'rustfmt clippy', '', 'false'),
            ('1.85.0', 'clippy', '', 'false'),
            ('1.85.0', '', 'x86_64-apple-darwin', 'false'),
            ('1.99.1', '', '', 'false'),
            ('1.99.1', '', '', 'true'),
            ("compiler path/$(touch injected); 'quoted'", 'rustfmt clippy',
             "target path/$(touch injected); 'quoted'", 'true'),
        ]
        for version, components, target, default in cases:
            with self.subTest(version=version, components=components, target=target, default=default):
                result, rows, _ = self.traced_shell('rust-toolchain', 'rustup', dict(
                    TOOLCHAIN=version, COMPONENTS=components, TARGET=target, SET_DEFAULT=default))
                self.assertEqual(result.returncode, 0, result.stderr)
                command = ['toolchain', 'install', version, '--profile', 'minimal']
                for component in components.split():
                    command += ['--component', component]
                if target:
                    command += ['--target', target]
                expected = [command]
                if default == 'true':
                    expected.append(['default', version])
                self.assertEqual([row['argv'] for row in rows], expected)
        shared = action('rust-toolchain')
        for variable, key in [('TOOLCHAIN', 'toolchain'), ('COMPONENTS', 'components'),
                              ('TARGET', 'target'), ('SET_DEFAULT', 'set-default')]:
            self.assertIn(f'{variable}: ${{{{ inputs.{key} }}}}', shared)
        inputs = shared.split('inputs:\n')[1].split('runs:\n')[0]
        for key, declaration in [('toolchain', 'required: true'), ('components', "default: ''"),
                                 ('target', "default: ''"), ('set-default', "default: 'false'")]:
            declared = re.split(r'(?m)^  [a-z][a-z-]*:\n', inputs.split(f'  {key}:\n')[1])[0]
            self.assertIn(declaration, declared)
        self.assertNotIn('      if:', shared)
        self.assertNotIn('continue-on-error', shared)

    def test_rust_toolchain_adapter_rejects_bad_inputs_and_propagates_each_failure(self):
        valid = dict(TOOLCHAIN='1.99.1', COMPONENTS='', TARGET='', SET_DEFAULT='true')
        for change in (dict(TOOLCHAIN=''), dict(SET_DEFAULT=''), dict(SET_DEFAULT='unknown')):
            with self.subTest(change=change):
                result, rows, _ = self.traced_shell('rust-toolchain', 'rustup', valid | change)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(rows, [])
        for failed_call in (1, 2):
            with self.subTest(failed_call=failed_call):
                result, rows, _ = self.traced_shell('rust-toolchain', 'rustup', valid,
                                                     fail_at=failed_call, code=31)
                self.assertEqual(result.returncode, 31, result.stderr)
                self.assertEqual(len(rows), failed_call)
                self.assertEqual(rows[0]['argv'], ['toolchain', 'install', '1.99.1', '--profile', 'minimal'])
                if failed_call == 2:
                    self.assertEqual(rows[1]['argv'], ['default', '1.99.1'])

    def test_rust_toolchain_callers_preserve_configuration_and_preparation_order(self):
        expected = {
            'check-macos-source': ('1.85.0', '', 'x86_64-apple-darwin', 'false'),
            'check-interop': ('1.99.1', '', '', 'false'),
            'check-lean-kernel': ('1.99.1', '', '', 'false'),
            'check-distribution-package': ('1.99.1', '', '', 'true'),
            'check-qleisli': ('1.99.1', '', '', 'true'),
            'check-stdlib-api': ('1.99.1', '', '', 'true'),
            'stable-companion-host': ('1.85.0', '', '', 'true'),
            'v031-companion-host': ('1.99.1', '', '', 'true'),
        }
        workflow = (ROOT / '.github/workflows/ci.yml').read_text()
        self.assertEqual(workflow.count('uses: ./.github/actions/rust-toolchain'), len(expected))
        for name, configuration in expected.items():
            with self.subTest(job=name):
                block = job(name)
                step = action_step(block, 'rust-toolchain')
                values = dict(re.findall(r'(?m)^          ([\w-]+): (.*?)\s*$', step))
                actual = tuple(values.get(key, default).strip("'\"") for key, default in (
                    ('toolchain', ''), ('components', ''), ('target', ''), ('set-default', 'false')))
                self.assertEqual(actual, configuration)
                self.assertNotIn('        if:', step)
                if name == 'stable-companion-host':
                    self.assertIn("needs.changes.outputs.product == '0.3.0'", block)
                    self.assertLess(block.index('uses: ./.github/actions/rust-toolchain'),
                                    block.index('rustup target add --toolchain 1.85.0'))
                    self.assertLess(block.index('rustup target add --toolchain 1.85.0'),
                                    block.index('scripts/qualify_stable_companion.py'))
                    continue
                if name == 'v031-companion-host':
                    self.assertLess(block.index('uses: ./.github/actions/rust-toolchain'),
                                    block.index('rustup target add --toolchain 1.99.1'))
                    self.assertLess(block.index('rustup target add --toolchain 1.99.1'),
                                    block.index('scripts/qualify_v031_host.py'))
                    continue
                if name in ('check-qleisli', 'check-stdlib-api'):
                    driver = 'check_qleisli_sources' if name == 'check-qleisli' else 'stage_stdlib_api'
                    self.assertLess(block.index('uses: ./.github/actions/rust-toolchain'),
                                    block.index('uses: ./.github/actions/native-runtime'))
                    self.assertLess(block.index('uses: ./.github/actions/native-runtime'),
                                    block.index(f'scripts/{driver}.py'))
                    continue
                self.assertIn("if: needs.changes.outputs.profile == 'full'", block)
                self.assertLess(block.index('uses: ./.github/actions/cargo-archives'),
                                block.index('uses: ./.github/actions/rust-toolchain'))
                self.assertNotIn('        if:', action_step(block, 'native-runtime'))
                self.assertNotIn('rustup toolchain install', block)
                self.assertNotIn('rustup default', block)
                if name == 'check-lean-kernel':
                    self.assertLess(block.index('uses: ./.github/actions/rust-toolchain'),
                                    block.index('cargo +1.99.1 fetch'))
                    self.assertLess(block.index('cargo +1.99.1 fetch'),
                                    block.index('uses: ./.github/actions/native-runtime'))
                else:
                    self.assertLess(block.index('uses: ./.github/actions/native-runtime'),
                                    block.index('uses: ./.github/actions/cargo-archives'))
                if name == 'check-distribution-package':
                    self.assertLess(block.index('uses: ./.github/actions/rust-toolchain'),
                                    block.index('cargo +1.99.1 fetch'))
                    self.assertLess(block.index('cargo +1.99.1 fetch'),
                                    block.index('scripts/check_distribution.py'))
                if name in ('check-lean-kernel', 'check-distribution-package'):
                    fetch = [step for step in re.split(r'(?m)^      - ', block)
                             if 'cargo +1.99.1 fetch' in step]
                    self.assertEqual(len(fetch), 1)
                    self.assertNotIn('        if:', fetch[0])

    def test_maintained_qleisli_audit_uses_the_same_run_package(self):
        block = job('check-qleisli')
        self.assertIn('needs: [changes, check-distribution-package, check-lean-kernel]', block)
        self.assertIn("needs.changes.outputs.profile == 'full'", block)
        self.assertIn("github.event_name == 'pull_request'", block)
        self.assertIn("github.event_name == 'push' && github.ref == 'refs/heads/main'", block)
        self.assertIn('distribution-package-${{ github.sha }}-${{ github.run_attempt }}', block)
        self.assertIn("needs['check-distribution-package'].outputs.package_sha256", block)
        self.assertIn('--package-report "$RUNNER_TEMP/maintained-package/qleisli-distribution.json"', block)
        self.assertIn('--kernel "$QLEISLI_KERNEL"', block)

    def test_stdlib_api_does_not_depend_on_lint_and_retains_the_bound_artifact(self):
        block = job('check-stdlib-api')
        self.assertIn('needs: [changes, check-distribution-package, check-lean-kernel]', block)
        self.assertIn("needs['check-distribution-package'].outputs.package_sha256", block)
        self.assertIn('distribution-package-${{ github.sha }}-${{ github.run_attempt }}', block)
        self.assertIn('scripts/check_qleisli_sources.py --pin', block)
        self.assertIn('--package-report "$RUNNER_TEMP/stdlib-package/qleisli-distribution.json"', block)
        self.assertIn('stdlib-api-${{ github.sha }}-${{ github.run_attempt }}', block)
        self.assertIn('if-no-files-found: error', block)
        self.assertNotIn('continue-on-error', block)
        self.assertIn("github.event_name == 'workflow_dispatch' && inputs.release_readiness", block)

    def test_distribution_joins_current_run_and_keeps_package_checks_parallel(self):
        package = job('check-distribution-package')
        self.assertIn('    needs: changes', package)
        self.assertIn('--package-only', package)
        stable = job('check-distribution')
        self.assertIn('needs: [changes, check-distribution-package, check-rust]', stable)
        self.assertIn('test "$PACKAGE_RESULT" = success && test "$RUST_RESULT" = success', stable)
        self.assertIn("needs['check-distribution-package'].outputs.package_sha256", stable)
        self.assertIn("needs['check-rust'].outputs.rust_aggregate_sha256", stable)
        self.assertEqual(stable.count('github.run_attempt'), 3)
        self.assertNotIn('run-id:', stable)
        self.assertNotIn('uses: ./.github/actions/native-runtime', stable)

    def test_native_bundle_adapter_binds_both_consumers_and_only_the_child_kernel(self):
        kernel = "/bundle path/$(touch injected); 'quoted'/qleisli-kernel"
        record = "/record path/$(touch injected); 'quoted'"
        environment = dict(BUNDLE_KERNEL=kernel, RECORD_PATH=record, QLEISLI_KERNEL='outer checker')
        result, rows, parent = self.traced_shell('native-bundle-smoke', 'python3', environment)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(rows, [
            dict(argv=['scripts/test_native_verification.py', '--kernel', kernel, '--record', record, '--workers', '2'],
                 kernel='outer checker'),
            dict(argv=['scripts/test_source_kernel.py'], kernel=kernel),
        ])
        self.assertEqual(parent, 'outer checker')
        shared = action('native-bundle-smoke')
        self.assertIn('BUNDLE_KERNEL: ${{ runner.temp }}/qleisli-native-bundle/bin/qleisli-kernel', shared)
        self.assertIn('RECORD_PATH: ${{ inputs.record }}', shared)
        self.assertIn('required: true', shared.split('  record:\n')[1].split('runs:\n')[0])
        self.assertNotIn('      if:', shared)
        self.assertNotIn('continue-on-error', shared)

    def test_native_bundle_adapter_refuses_missing_records_and_stops_after_either_failure(self):
        environment = dict(BUNDLE_KERNEL='/bundle/checker', RECORD_PATH='/records',
                           QLEISLI_KERNEL='outer checker')
        result, rows, _ = self.traced_shell('native-bundle-smoke', 'python3',
                                             environment | dict(RECORD_PATH=''))
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(rows, [])
        for failed_call in (1, 2):
            with self.subTest(failed_call=failed_call):
                result, rows, parent = self.traced_shell('native-bundle-smoke', 'python3',
                                                         environment, fail_at=failed_call, code=37)
                self.assertEqual(result.returncode, 37, result.stderr)
                self.assertEqual(len(rows), failed_call)
                self.assertIsNone(parent)
                self.assertEqual(rows[0]['argv'], ['scripts/test_native_verification.py',
                    '--kernel', '/bundle/checker', '--record', '/records', '--workers', '2'])
                if failed_call == 2:
                    self.assertEqual(rows[1], dict(argv=['scripts/test_source_kernel.py'],
                                                  kernel='/bundle/checker'))

    def test_source_adapter_preserves_literal_arguments_and_failures(self):
        compiler = "compiler path/$(touch injected); 'quoted'"
        for path, code in [('', 0), (compiler, 0), (compiler, 23)]:
            with self.subTest(compiler=path, exit_code=code):
                result, args, env = self.shell('source-check', dict(
                    CHECK_GROUP='source-contracts', CHECK_COMPILER=path), code)
                self.assertEqual(result.returncode, code, result.stderr)
                expected = ['scripts/ci_profiles.py', '--checks', 'source-contracts']
                if path:
                    expected += ['--compiler', path]
                self.assertEqual(args, expected + ['--output', env['RUNNER_TEMP'] + '/source-contracts'])
        shared = action('source-check')
        self.assertIn("if: always() && (steps.check.outcome == 'success' || steps.check.outcome == 'failure')", shared)
        self.assertIn('if-no-files-found: error', shared)
        self.assertNotIn('continue-on-error', shared)

    def test_receipt_adapter_keeps_job_identity_and_optional_evidence(self):
        for code in (0, 31):
            result, args, env = self.shell('release-receipt', dict(
                GITHUB_JOB='check-lean', NATIVE_EVIDENCE='native path',
                DISTRIBUTION_EVIDENCE='', CONSTITUTION_EVIDENCE="$(echo not executed)'path"), code)
            self.assertEqual(result.returncode, code, result.stderr)
            self.assertEqual(args, ['scripts/check_release_ready.py', '--record-job', 'check-lean',
                                   '--output', env['RUNNER_TEMP'] + '/release-receipt',
                                   '--native', 'native path', '--constitution', "$(echo not executed)'path"])
        text = action('release-receipt')
        self.assertIn('value: ${{ steps.record.outputs.release_receipt_sha256 }}', text)
        self.assertIn('release-receipt-${{ github.job }}-${{ github.sha }}-${{ github.run_attempt }}', text)
        self.assertNotIn('always()', text)  # Failed producers cannot publish success receipts.
        self.assertNotIn('continue-on-error', text)

    def test_source_group_inventory_and_preparation_ownership(self):
        shared = action('rust-suite')
        producer = action('rust-producer')
        self.assertEqual(producer.count('uses: ./.github/actions/rust-suite'), 1)
        self.assertIn("prepare: 'false'", action_step(producer.replace('    - ', '      - '), 'native-runtime'))
        for profile, base in [('latest', 'check-rust'), ('msrv', 'check-rust-msrv')]:
            for part in ('differential', 'remaining'):
                name = base + '-' + part; block = job(name)
                self.assertIn('profile: ' + profile, action_step(block, 'rust-producer'))
                self.assertIn('partition: ' + part, action_step(block, 'rust-producer'))
                self.assertIn('    needs: changes', block)
                expected = ['rust-' + profile]
                if part == 'remaining':
                    expected += ['source-contracts'] + (['source-semantics'] if profile == 'latest' else [])
                    expected += ['rust-' + profile + '-lint-research']
                for group in expected: self.assertIn(name, describe(group)['lanes'])
                self.assertEqual(describe('rust-' + profile)['prepare'], ['native-runtime'])
            parent = job(base)
            self.assertIn('needs: [changes, ' + base + '-differential, ' + base + '-remaining]', parent)
            self.assertIn('if: always()', parent)
            self.assertIn('--aggregate --profile ' + profile, parent)
            self.assertNotIn('uses: ./.github/actions/rust-suite', parent)
        self.assertIn("partition: ${{ inputs.partition != 'all' && inputs.partition || '' }}", shared)
        self.assertIn("if: inputs.partition != 'differential'", shared)
        self.assertIn("if: inputs.profile == 'latest' && inputs.partition != 'differential'", shared)
        self.assertEqual(re.findall(r'          group: ([\w-]+)', job('check-docs')), ['book', 'repository-integrity'])
        for name in ('check-macos-source', 'check-interop', 'check-lean-kernel', 'check-distribution-package'):
            block = job(name)
            self.assertEqual(block.count('uses: ./.github/actions/native-runtime'), 1)
            self.assertNotIn('prepare:', block)
        native = action('native-runtime')
        self.assertIn("default: 'true'", native)
        self.assertIn('group: native-runtime', native)
        self.assertIn("build: 'false'", native)
        self.assertIn('native-runtime-${{ github.job }}-${{ github.sha }}-${{ github.run_attempt }}', native)

    def test_native_toolchain_installation_retries_once_and_requires_success(self):
        initial, retry, build, _ = re.split(r'(?m)^    - name: ', action('native-runtime'))[1:]
        self.assertIn('id: install-lean', initial)
        self.assertIn('continue-on-error: true', initial)
        self.assertIn("if: steps.install-lean.outcome == 'failure'", retry)
        self.assertNotIn('continue-on-error', retry)
        self.assertEqual(initial.split('      uses: ')[1], retry.split('      uses: ')[1])
        self.assertIn('uses: ./.github/actions/source-check', build)
        self.assertNotIn('always()', build)

    def test_shared_rust_suite_keeps_optional_coverage_artifacts_and_refusal(self):
        shared = action('rust-suite')
        self.assertIn("if: inputs.profile == 'latest'", shared)
        self.assertIn('--quick --report "$RUNNER_TEMP/corpus.json"', shared)
        self.assertIn("steps.corpus.outcome == 'failure'", shared)
        self.assertIn('source-contracts-${{ github.job }}-${{ github.sha }}-${{ github.run_attempt }}', shared)
        self.assertNotIn('continue-on-error', shared)
        for profile in ('latest', 'msrv', 'unknown', 'latest; touch injected'):
            result, _, _ = self.shell('rust-suite', dict(RUST_SUITE_PROFILE=profile, RUST_SUITE_PARTITION='all'))
            self.assertEqual(result.returncode == 0, profile in ('latest', 'msrv'))
        for partition in ('all', 'differential', 'remaining', '', 'unknown', 'remaining; touch injected'):
            result, _, _ = self.shell('rust-suite', dict(RUST_SUITE_PROFILE='latest', RUST_SUITE_PARTITION=partition))
            self.assertEqual(result.returncode == 0, partition in ('all', 'differential', 'remaining'))

    def test_shared_producer_keeps_pins_preparation_cache_and_complete_marker_arguments(self):
        producer = action('rust-producer')
        self.assertLess(producer.index('uses: ./.github/actions/native-runtime'), producer.index('uses: ./.github/actions/cargo-archives'))
        self.assertLess(producer.index('uses: ./.github/actions/cargo-archives'), producer.index('uses: ./.github/actions/rust-toolchain'))
        self.assertLess(producer.index('uses: ./.github/actions/rust-toolchain'), producer.index('uses: ./.github/actions/rust-suite'))
        self.assertIn('components: ${{ steps.profile.outputs.components }}', producer)
        self.assertIn('enabled: ${{ inputs.cache }}', producer)
        self.assertIn('value: ${{ steps.cargo-cache.outputs.status }}', producer)
        for profile, version, components in [('latest', '1.99.1', 'rustfmt clippy'), ('msrv', '1.85.0', 'clippy')]:
            for partition in ('differential', 'remaining'):
                with tempfile.TemporaryDirectory() as directory:
                    output = Path(directory) / 'outputs'
                    result, _, _ = self.shell('rust-producer', dict(RUST_PROFILE=profile, RUST_PARTITION=partition,
                                                                   GITHUB_OUTPUT=str(output)))
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(output.read_text().splitlines(), ['toolchain=' + version, 'components=' + components])
                block = job(('check-rust' if profile == 'latest' else 'check-rust-msrv') + '-' + partition)
                self.assertIn("cache: ${{ github.event_name != 'workflow_dispatch' || inputs.cache != 'disabled' }}", block)
                self.assertIn('dependency-cache: ${{ steps.validate.outputs.dependency-cache }}', block)
        for code in (0, 29):
            profile = "profile $(touch injected) 'literal'"
            result, args, env = self.shell('rust-producer', dict(RUST_PROFILE=profile, RUST_PARTITION='remaining'), code,
                                          step='Bind the actual source, commands and binary identities')
            self.assertEqual(result.returncode, code, result.stderr)
            self.assertEqual(args, ['scripts/ci_rust_artifacts.py', '--profile', profile, '--partition', 'remaining',
                                    '--results', env['RUNNER_TEMP'], '--output', env['RUNNER_TEMP'] + '/rust-validation'])

    def test_partition_adapter_preserves_arguments_and_failure_without_shell_evaluation(self):
        for partition in ('differential', 'remaining', "remaining $(touch injected) 'literal'"):
            for code in (0, 23):
                result, args, env = self.shell('source-check', dict(CHECK_GROUP='rust-latest', CHECK_COMPILER='',
                                                                   CHECK_PARTITION=partition), code)
                self.assertEqual(result.returncode, code)
                self.assertEqual(args, ['scripts/ci_profiles.py', '--checks', 'rust-latest', '--partition', partition,
                                       '--archive-tests', '--output', env['RUNNER_TEMP'] + '/rust-latest-' + partition])

    def test_invalid_native_preparation_cannot_silently_skip_build(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'env'
            result, _, _ = self.shell('native-runtime', dict(
                PREPARE_NATIVE='unknown', GITHUB_ENV=str(output), GITHUB_WORKSPACE='/checkout'))
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(output.exists())

    def test_cache_keys_and_status_preserve_all_six_callers(self):
        versions = {'check-macos-source': '1.85.0', 'check-interop': '1.99.1',
                    'check-lean-kernel': '1.99.1', 'check-distribution-package': '1.99.1'}
        for name, version in versions.items():
            block = job(name)
            self.assertEqual(block.count('uses: ./.github/actions/cargo-archives'), 1)
            self.assertIn(f"toolchain: '{version}'", block)
            self.assertIn("enabled: ${{ github.event_name != 'workflow_dispatch' || inputs.cache != 'disabled' }}", block)
            self.assertIn('dependency-cache: ${{ steps.cargo-cache.outputs.status }}', block)
        text = action('cargo-archives')
        paths = text.split('        path: |\n')[1].split('        key:')[0].split()
        self.assertEqual(paths, ['~/.cargo/registry/index', '~/.cargo/registry/cache'])
        self.assertIn("if: inputs.enabled == 'true'", text)
        self.assertIn("steps.restore.outputs.cache-hit == 'true' && 'hit'", text)
        self.assertIn("steps.restore.outcome == 'success' && 'miss'", text)
        self.assertIn("steps.restore.outcome == 'skipped' && 'disabled' || 'unavailable'", text)
        self.assertIn("cargo-archives-v1-${{ runner.os }}-${{ runner.arch }}-${{ inputs.toolchain }}-${{ hashFiles('Cargo.toml', 'Cargo.lock', 'research/semantic-kernel/Cargo.toml', 'research/semantic-kernel/Cargo.lock') }}", text)


if __name__ == '__main__':
    unittest.main()
