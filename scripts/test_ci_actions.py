#!/usr/bin/env python3
"""Check shared workflow wiring and execute its actual shell adapters locally.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from hashlib import sha256
import io
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import unittest


ROOT = Path(__file__).resolve().parents[1]


def action(name):
    return (ROOT / '.github/actions' / name / 'action.yml').read_text()


# Lanes outside the eight smoke checks, with their own minute budgets.
INDEPENDENT_LANES = {'check-qleisli': 25, 'check-source-audit': 20}


def job(name):
    workflow = (ROOT / '.github/workflows/ci.yml').read_text()
    return re.split(r'(?m)^  [a-z][a-z-]*:\n', workflow.split(f'  {name}:\n')[1])[0]


class CIActions(unittest.TestCase):
    def test_unsigned_mac_inputs_use_both_native_hosts_and_retain_only_the_selection(self):
        workflow = (ROOT / '.github/workflows/v033-macos-inputs.yml').read_text()
        header, job = workflow.split('\njobs:\n')
        self.assertEqual(re.findall(r'(?m)^  ([a-z_]+):$', header), ['workflow_dispatch'])
        self.assertIn('permissions:\n  actions: read\n  contents: read\n', header)
        self.assertIn("github.repository == 'MGYamada/Qleisli' && github.ref == 'refs/heads/main' && github.ref_protected", job)
        self.assertIn('ref: ${{ github.sha }}\n          persist-credentials: false', job)
        self.assertEqual(job.count('GH_TOKEN:'), 1)
        self.assertNotRegex(workflow, r'(?:secrets\.|environment:|: write|notarytool|codesign|continue-on-error)')
        self.assertEqual(job.count('- runner:'), 2)
        for host, target, arch, key in (
                ('macos-15', 'aarch64-apple-darwin', 'arm64', 'arm'),
                ('macos-15-intel', 'x86_64-apple-darwin', 'x86_64', 'intel')):
            block = job.split('- runner: ' + host + '\n')[1].split('- runner:')[0]
            self.assertIn('target: ' + target, block)
            self.assertIn('architecture: ' + arch, block)
            for name in ('run', 'attempt', 'sha256'):
                self.assertIn('${{ inputs.' + key + '_' + name + ' }}', block)
        first, second, third = [textwrap.dedent(block.split('\n      - ')[0]) for block in job.split('run: |\n')[1:]]
        for script in (first, second, third):
            subprocess.run(['bash', '-n'], input=script, text=True, check=True)
        self.assertIn('stage_github_macos_signing_input.py select', second)
        self.assertIn('--sha256 "$DIGEST"', second)
        self.assertIn('--max-filesize "$maximum"', second)
        self.assertIn('stage_github_macos_signing_input.py stage', third)
        self.assertIn('test -s "$work/staged/legacy-checker"', third)
        self.assertNotIn('GH_TOKEN', third)
        self.assertEqual(re.findall(r'(?m)^\s+path: (.+)$', job),
                         ['${{ runner.temp }}/unsigned-review/staged/selection.json'])
        self.assertIn('if-no-files-found: error', job)
        with tempfile.TemporaryDirectory() as tmp:
            manifest = Path(tmp) / 'Cargo.toml'
            manifest.write_text('[package]\nversion = "0.3.3"\n')
            for binary, value in [('uname', 'arm64'), ('sw_vers', '15.0'), ('sysctl', '$TRANSLATED')]:
                path = Path(tmp) / binary
                path.write_text('#!/bin/sh\nprintf "%s\\n" "' + value + '"\n')
                path.chmod(0o755)
            commit, tree = 'a' * 40, 'b' * 40
            git = Path(tmp) / 'git'
            git.write_text(f'#!/bin/sh\ncase "$3" in HEAD) echo {commit};; "HEAD^{{tree}}") echo {tree};; *) exit 1;; esac\n')
            git.chmod(0o755)
            env = os.environ | dict(PATH=tmp + os.pathsep + os.environ['PATH'], GITHUB_SHA=commit,
                                    SOURCE=commit, TREE=tree, ARCHITECTURE='arm64', TRANSLATED='0')
            for change in ({}, {'TREE': 'other'}, {'SOURCE': 'main'}, {'ARCHITECTURE': 'x86_64'}, {'TRANSLATED': '1'}):
                result = subprocess.run(['bash', '-c', first], cwd=tmp, env=env | change, capture_output=True)
                self.assertEqual(result.returncode == 0, not change, result.stderr)
            manifest.write_text('[package]\nversion = "0.3.2"\n')
            self.assertNotEqual(subprocess.run(['bash', '-c', first], cwd=tmp, env=env).returncode, 0)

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

    def test_all_hosted_paths_fit_the_budget_and_keep_eight_real_checks(self):
        workflows = ROOT / '.github/workflows'
        self.assertEqual(sorted(p.name for p in workflows.glob('*.y*ml')),
                         ['audit.yml', 'ci.yml', 'macos-signing-readiness.yml', 'macos-signing-rehearsal.yml',
                          'native-driver-shadow.yml', 'unsigned-package-linux.yml', 'unsigned-package-macos-arm64.yml',
                          'unsigned-package-macos-intel.yml', 'v033-macos-inputs.yml', 'v033-relink-rehearsal.yml',
                          'v033-site-rehearsal.yml', 'v034-macos-inputs.yml', 'v034-native-qualification.yml',
                          'v034-relink-rehearsal.yml', 'v034-site-rehearsal.yml',
                          'v035-candidate-qualification.yml', 'v035-native-qualification.yml',
                          'v035-public-qualification.yml', 'v036-candidate-qualification.yml',
                          'v036-native-qualification.yml', 'v036-public-qualification.yml'])
        workflow = (workflows / 'ci.yml').read_text()
        self.assertIn("tags: ['v*']", workflow)
        self.assertIn("  pull_request:\n  workflow_dispatch:", workflow)
        self.assertIn('completion_pr:', workflow)
        self.assertIn('cancel-in-progress: true', workflow)
        self.assertIn('steps.select.outputs.base', job('changes'))
        self.assertIn('--smoke', job('changes'))
        self.assertNotIn('continue-on-error:', workflow)
        jobs = re.findall(r'(?m)^  ([a-z][a-z0-9-]*):$', workflow.split('\njobs:\n')[1])
        self.assertEqual(len(jobs), 11)
        self.assertTrue(INDEPENDENT_LANES.keys() <= set(jobs))
        paths = {}
        checks = set()
        for name in jobs:
            block = job(name)
            self.assertIn('    steps:', block)
            timeout = int(re.search(r'(?m)^    timeout-minutes: (\d+)$', block)[1])
            self.assertGreater(timeout, 0, name)
            if name == 'deploy-pages':
                self.assertIn('needs: [changes, check-docs]', block)
                timeout += max(paths['changes'], paths['check-docs'])
            else:
                self.assertNotIn('    needs:', block)
                self.assertNotRegex(block, r'(?m)^    if:')
                display = re.search(r'(?m)^    name: (.+)$', block)[1]
                if name in INDEPENDENT_LANES:
                    self.assertEqual(display, name)
                else:
                    checks.add(display)
            self.assertLessEqual(timeout, INDEPENDENT_LANES.get(name, 15), name)
            paths[name] = timeout
        self.assertEqual(checks, {'rust', 'rust-msrv', 'macos-source', 'interop', 'lean',
                                  'lean-kernel', 'distribution', 'docs'})

    def test_versioned_reviews_keep_the_read_only_source_and_artifact_controls(self):
        for task in ("macos-inputs", "site-rehearsal", "relink-rehearsal"):
            with self.subTest(task=task):
                path = ROOT / ".github/workflows"
                current = (path / f"v034-{task}.yml").read_text()
                header, job = current.split("\njobs:\n")
                self.assertEqual(re.findall(r"(?m)^  ([a-z_]+):$", header), ["workflow_dispatch"])
                self.assertIn("options: ['0.3.4', '0.3.5', '0.3.6']\n        default: '0.3.4'", header)
                self.assertIn("contents: read", header)
                self.assertNotRegex(current, r"secrets\.|environment:|: write|continue-on-error|deploy-pages|git push")
                self.assertIn("persist-credentials: false", job)
                self.assertIn("PRODUCT_VERSION: ${{ inputs.product_version }}", job)
                self.assertIn("TREE: ${{ inputs.source_tree }}", job)
                self.assertIn('scripts/check_host_source.py --commit "', job)
                self.assertIn('--tree "$TREE" --version "$PRODUCT_VERSION"', job)
                self.assertEqual(job.count('GH_TOKEN:'), int(task == "macos-inputs"))
                for step in job.split("run: |\n")[1:]:
                    script = textwrap.dedent(step.split("\n      - ")[0])
                    subprocess.run(["bash", "-n"], input=script, text=True, check=True)
                if task == "macos-inputs":
                    self.assertIn("github.ref == 'refs/heads/main' && github.ref_protected", job)
                    self.assertIn("stage_github_macos_signing_input.py select", job)
                    self.assertIn("stage_github_macos_signing_input.py stage", job)
                    self.assertEqual(job.count('--unsigned-version "$PRODUCT_VERSION"'), 2)
                    self.assertNotIn("--unsigned-version", (path / "macos-signing-rehearsal.yml").read_text())
                    self.assertIn(".product_version == $version", job)
                    self.assertIn('test -s "$work/staged/legacy-checker"', job)
                    self.assertEqual(re.findall(r"(?m)^\s+path: (.+)$", job),
                                     ["${{ runner.temp }}/unsigned-review/staged/selection.json"])
                if task == "site-rehearsal":
                    for binding in ('"$PRODUCT_VERSION" == 0.3.4 && -z "$TREE"', 'site="$RUNNER_TEMP/v$PRODUCT_VERSION"',
                                    'qleisli-tooling-$PRODUCT_VERSION.crate', 'assemble_release_site.py rehearse',
                                    'qleisli-tooling-${{ inputs.product_version }}.crate',
                                    'v${{ inputs.product_version }}/release-site.json'):
                        self.assertIn(binding, job)

    def test_versioned_site_rehearsal_is_manual_read_only_and_bound_to_one_source(self):
        workflow = (ROOT / '.github/workflows/v033-site-rehearsal.yml').read_text()
        header, jobs = workflow.split('\njobs:\n', 1)
        triggers, permissions = header.split('\npermissions:\n', 1)
        self.assertEqual(re.findall(r'(?m)^  ([a-z_]+):$', triggers), ['workflow_dispatch'])
        self.assertEqual(permissions.strip(), 'contents: read')
        self.assertNotRegex(jobs, r'permissions:|continue-on-error:|actions/deploy-pages|git push|secrets\.')
        for ref in re.findall(r'(?m)^\s+- uses: (\S+)', jobs):
            self.assertTrue(ref.startswith('./.github/actions/') or re.fullmatch(r'.+@[0-9a-f]{40}', ref))
        for step in ('timeout-minutes: 90', 'persist-credentials: false', 'inputs.source_commit',
                     'test "$GITHUB_SHA" = "$EXPECTED_COMMIT"', 'test "$version" = 0.3.3',
                     'check_maintained_support.py --commit "$GITHUB_SHA"', '--stage-stdlib',
                     'build_qptl_docs.sh', '--branch gh-pages', '--baseline "$retained/v0.3.1"',
                     '--support-audit', '--support-package', 'assemble_release_site.py rehearse',
                     '--retained "$retained"', '--chromium "$chromium"', 'browser-check.log',
                     'v0.3.3/release-site.json'):
            self.assertIn(step, jobs)

    def test_shadow_only_runs_by_explicit_dispatch_and_preserves_all_gates(self):
        workflow = (ROOT / '.github/workflows/native-driver-shadow.yml').read_text()
        header, jobs = workflow.split('\njobs:\n')
        self.assertEqual(re.findall(r'(?m)^  ([a-z_]+):$', header), ['workflow_dispatch'])
        self.assertEqual(header.split('\npermissions:\n')[1].strip(), 'contents: read')
        self.assertNotRegex(workflow, r'continue-on-error|secrets[.]|: write|publish|deploy-pages')
        for action in re.findall(r'(?m)^ +[-] uses: (\S+)', jobs):
            self.assertTrue(action.startswith('./.github/actions/') or re.fullmatch(r'.+@[0-9a-f]{40}', action))
        for token in ('test "$SOURCE_COMMIT" = "$GITHUB_SHA"', 'fetch-depth: 0',
                      'persist-credentials: false', './.github/actions/native-runtime',
                      './.github/actions/pinned-gmp', 'leanchecker --fresh QleisliKernel',
                      'leanchecker --fresh Main', 'shadow_native_drivers.py --first "$FIRST" --workers 4',
                      'shadow_maintained_support.py --head "$SOURCE_COMMIT" --base "$COMPARISON_BASE"',
                      'python3 scripts/ci_experiment_host.py', '${{ runner.temp }}/comparison-host.json',
                      'if: always()', 'if-no-files-found: error', 'driver-shadow/*/*/trace/*',
                      'support-shadow/*/stdlib/reference.json'):
            self.assertIn(token, jobs)
        for body in jobs.split('        run: |\n')[1:]:
            script = textwrap.dedent(body.split('\n      - ')[0])
            subprocess.run(['bash', '-n'], input=script, text=True, check=True)

    def test_reverse_shadow_stays_explicit_and_has_its_own_outputs(self):
        text = (ROOT / '.github/workflows/native-driver-shadow.yml').read_text()
        inputs, jobs = text.split('\njobs:\n')
        self.assertIn('type: boolean\n        default: false', inputs.split('      reverse:\n')[1])
        self.assertEqual(re.findall(r'(?m)^    timeout-minutes: (.+)$', jobs),
                         ["${{ inputs.case == 'manual-kernel' && inputs.reverse && 90 || 60 }}"])
        block = jobs.split('        if: inputs.reverse\n')[1].split('\n      - name: Retain')[0]
        for value in ['standalone) other=shared', 'shared) other=standalone',
                      'shadow_native_drivers.py --first "$other" --workers 4',
                      '--first "$other" --dependencies "$DEPENDENCIES"',
                      '"$RUNNER_TEMP/driver-reverse"', '"$RUNNER_TEMP/support-reverse"',
                      'python3 scripts/check_shadow_orders.py']:
            self.assertIn(value, block)
        for evidence in ('driver-reverse/*/*/trace/*', 'driver-reverse/**/*.json',
                         'support-reverse/*/stdlib/reference.json', 'both-orders.json'):
            self.assertIn('${{ runner.temp }}/' + evidence, jobs)

    def test_manifest_comparison_is_additive_and_separate_from_both_orders(self):
        from measure_ci import phase
        text = (ROOT / '.github/workflows/native-driver-shadow.yml').read_text()
        inputs, jobs = text.split('\njobs:\n')
        self.assertIn('type: boolean\n        default: false', inputs.split('      manifest_cases:\n')[1])
        title = 'Compare original manifest inputs for coverage only'
        self.assertEqual(phase(title), 'manifest-coverage')
        timing, rest = jobs.split('      - name: ' + title + '\n')
        self.assertIn('python3 scripts/check_shadow_orders.py', timing)
        self.assertNotIn('manifest_cases', timing)
        self.assertEqual(jobs.count('--manifest-cases'), 1)
        block, retention = rest.split('      - name: Retain')
        self.assertTrue(block.startswith('        if: inputs.manifest_cases\n'))
        self.assertIn('shadow_native_drivers.py --manifest-cases --first "$FIRST" --workers 4', block)
        self.assertIn('--output "$RUNNER_TEMP/driver-coverage"', block)
        for path in ('**/*.json', '**/*.log', '*/*/trace/*', 'shared/drivers/driver/Main.lean'):
            self.assertIn('${{ runner.temp }}/driver-coverage/' + path, retention)

    def test_support_comparison_override_only_reaches_the_selected_subprocess(self):
        workflow = (ROOT / '.github/workflows/ci.yml').read_text()
        self.assertIn('default: normal\n        options: [normal, baseline, opt0]', workflow)
        self.assertEqual(workflow.count('CARGO_PROFILE_RELEASE_OPT_LEVEL'), 1)
        block = job('check-qleisli')
        self.assertLess(block.index('run: python3 scripts/ci_support_profile.py'),
                        block.index('uses: ./.github/actions/pinned-gmp'))
        self.assertIn('SUPPORT_PROFILE: ${{ steps.support.outputs.profile }}', block)
        self.assertIn('${{ runner.temp }}/comparison-host.json', block)
        audit = block.split('Audit maintained source with the verified support package\n')[1]
        script = textwrap.dedent(audit.split('        run: |\n')[1].split('\n      - ')[0])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'maintained-support').mkdir()
            for command in ('rustup', 'cargo', 'python3'):
                path = root / command
                path.write_text('#!/bin/bash\n' + ('echo "$RUNNER_TEMP/rustc"\n' if command == 'rustup' else
                                'echo "$1 ${CARGO_PROFILE_RELEASE_OPT_LEVEL-unset}" >> "$RUNNER_TEMP/log"\n'
                                'if [[ "$1" == scripts/check_maintained_support.py ]]; then exit "$STATUS"; fi\n'))
                path.chmod(0o755)
            for choice, expected, status in (('normal', 'unset', 0), ('baseline', 'unset', 0), ('opt0', '0', 0),
                                             ('opt0', '0', 7), ('', None, 1), ('other', None, 1)):
                with self.subTest(choice=choice, status=status):
                    log = root / 'log'
                    log.write_text('')
                    env = dict(PATH=tmp + os.pathsep + os.environ['PATH'], RUNNER_TEMP=tmp, GITHUB_SHA='a' * 40,
                               QLEISLI_KERNEL='checker', SUPPORT_PROFILE=choice, STATUS=str(status))
                    result = subprocess.run(['bash', '-euc', script], cwd=root, env=env, capture_output=True)
                    self.assertEqual(result.returncode, status, result.stderr)
                    lines = [] if expected is None else ['scripts/check_maintained_support.py ' + expected]
                    if status == 0:
                        lines += ['metadata unset', 'metadata unset', 'scripts/check_wide_dependencies.py unset']
                    self.assertEqual(log.read_text().splitlines(), lines)

    def test_isolated_registry_only_reaches_the_support_audit(self):
        block = job('check-qleisli')
        stage = block.index('Prepare and record isolated support dependencies')
        audit = block.index('Audit maintained source with the verified support package')
        self.assertIn("if: steps.support.outputs.registry != ''", block[stage:audit])
        self.assertIn('python3 scripts/ci_support_registry.py', block[stage:audit])
        self.assertIn('${{ runner.temp }}/support-registry.json', block)
        script = textwrap.dedent(block[audit:].split('        run: |\n')[1].split('\n      - ')[0])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'support-cargo').mkdir()
            (root / 'maintained-support').mkdir()
            for command in ('rustup', 'cargo', 'python3'):
                path = root / command
                path.write_text('#!/bin/bash\n' + ('echo "$RUNNER_TEMP/rustc"\n' if command == 'rustup' else
                                'echo "${CARGO_HOME-unset} ${CARGO_NET_OFFLINE-unset}" >> "$RUNNER_TEMP/log"\n'))
                path.chmod(0o755)
            for profile, state in (('baseline', 'cold'), ('opt0', 'primed'), ('normal', 'cold'), ('opt0', 'unknown')):
                with self.subTest(profile=profile, state=state):
                    env = dict(PATH=tmp + os.pathsep + os.environ['PATH'], RUNNER_TEMP=tmp, GITHUB_SHA='a' * 40,
                               QLEISLI_KERNEL='checker', SUPPORT_PROFILE=profile, SUPPORT_REGISTRY=state)
                    log = root / 'log'
                    log.write_text('')
                    result = subprocess.run(['bash', '-euc', script], cwd=root, env=env, capture_output=True)
                    if profile == 'normal' or state == 'unknown':
                        self.assertNotEqual(result.returncode, 0)
                        self.assertEqual(log.read_text(), '')
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)
                        mode = 'true' if state == 'primed' else 'unset'
                        self.assertEqual(log.read_text().splitlines(),
                                         [f'{tmp}/support-cargo {mode}'] + ['unset unset'] * 3)

    def test_dependency_audit_is_read_only_pinned_and_covers_every_lockfile(self):
        workflow = (ROOT / '.github/workflows/audit.yml').read_text()
        header, jobs = workflow.split('\njobs:\n', 1)
        self.assertIn('\npermissions:\n  contents: read\n', header)
        self.assertIn('  schedule:\n', header)
        self.assertNotIn('pull_request_target', header)
        self.assertIn('    timeout-minutes: 15\n', jobs)
        self.assertIn('          persist-credentials: false\n', jobs)
        uses = re.findall(r'(?m)^\s+(?:- )?uses: (\S+)', jobs)
        self.assertEqual(len(uses), 1)
        self.assertRegex(uses[0], r'^actions/checkout@[0-9a-f]{40}$')
        self.assertIn('MANIFEST: ${{ matrix.manifest }}', jobs)
        self.assertNotIn('continue-on-error:', jobs)
        manifests = re.findall(r'(?m)^          - (\S*Cargo\.toml)$', jobs)
        locks = subprocess.run(['git', 'ls-files', '*Cargo.lock'], cwd=ROOT, check=True,
                               capture_output=True, text=True).stdout.split()
        self.assertEqual(sorted(manifests), sorted(lock[:-len('lock')] + 'toml' for lock in locks))
        self.assertTrue((ROOT / 'deny.toml').is_file())

    def test_dependency_audit_verifies_the_archive_before_extraction(self):
        workflow = (ROOT / '.github/workflows/audit.yml').read_text()
        step = textwrap.dedent(workflow.split('        run: |\n', 1)[1])
        version = '0.22.2'
        digest = '9f831cfb5d03a5093c0810091a7bd3b5e4724a1288cbe5718d8ce8cef2590adf'
        self.assertIn('release=' + version + '\n', step)
        self.assertIn('digest=' + digest + '\n', step)
        package = f'cargo-deny-{version}-x86_64-unknown-linux-musl'
        url = f'https://github.com/EmbarkStudios/cargo-deny/releases/download/{version}/{package}.tar.gz'
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fixture = root / 'release.tar.gz'
            program = b'#!/bin/sh\nprintf "%s\\n" "$@" > "$ARGS"\nexit 23\n'
            with tarfile.open(fixture, 'w:gz') as archive:
                member = tarfile.TarInfo(f'{package}/cargo-deny')
                member.size = len(program)
                archive.addfile(member, io.BytesIO(program))
            curl = root / 'curl'
            curl.write_text('''#!/bin/sh
set -eu
while [ "$1" != --output ]; do shift; done
test "$3" = "$URL"
cp "$FIXTURE" "$2"
''')
            curl.chmod(0o755)
            args = root / 'args'
            env = os.environ | dict(PATH=tmp + os.pathsep + os.environ['PATH'],
                                    RUNNER_TEMP=tmp, GITHUB_WORKSPACE=tmp, MANIFEST='qlt/cli/Cargo.toml',
                                    ARGS=str(args), URL=url, FIXTURE=str(fixture))
            def run(script):
                return subprocess.run(['bash', '-c', script], cwd=tmp, env=env,
                                      text=True, capture_output=True)

            # The fixture cannot match the real release. It must never be unpacked.
            result = run(step)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(list(root.glob('cargo-deny.*/cargo-deny')), [])
            self.assertFalse(args.exists())
            result = run(step.replace(digest, sha256(fixture.read_bytes()).hexdigest()))
            self.assertEqual(result.returncode, 23, result.stderr)
            self.assertEqual(args.read_text().splitlines(), [
                '--manifest-path', tmp + '/qlt/cli/Cargo.toml', '--config', tmp + '/deny.toml',
                '--all-features', '--locked', 'check', 'advisories', 'licenses', 'sources',
            ])

    def test_macos_signing_readiness_requires_manual_and_environment_approval(self):
        workflow = (ROOT / '.github/workflows/macos-signing-readiness.yml').read_text()
        header, jobs = workflow.split('\njobs:\n', 1)
        self.assertEqual(header.split('\non:\n', 1)[1].split('\n\n', 1)[0], '  workflow_dispatch:')
        self.assertIn('\npermissions: {}\n', header)
        policy, credentials = jobs.split('\n  check-credentials:\n', 1)
        policy_guard = ("    if: github.repository == 'MGYamada/Qleisli' && "
                        "github.ref == 'refs/heads/main' && github.ref_protected\n")
        self.assertIn(policy_guard, policy)
        self.assertIn('run: bash scripts/check_macos_signing_environment.sh', policy)
        rules = (ROOT / 'scripts/check_macos_signing_environment.sh').read_text()
        self.assertIn('.can_admins_bypass == false', rules)
        self.assertIn('"required_reviewers"', rules)
        self.assertIn('{name: "main", type: "branch"}', rules)
        self.assertNotIn('secrets.', policy)
        self.assertIn('    needs: check-environment\n', credentials)
        self.assertIn('    environment: macos-release-signing\n', credentials)
        self.assertIn('          persist-credentials: false\n', credentials)
        self.assertIn('run: python3 scripts/check_macos_signing_credentials.py', credentials)
        self.assertNotIn('continue-on-error:', workflow)

    def test_macos_signing_rehearsal_checks_source_and_cannot_resubmit_on_rerun(self):
        workflow = (ROOT / '.github/workflows/macos-signing-rehearsal.yml').read_text()
        header, jobs = workflow.split('\njobs:\n', 1)
        triggers = header.split('\non:\n', 1)[1].split('\n\n', 1)[0]
        self.assertEqual(re.findall(r'(?m)^  ([a-z_]+):$', triggers), ['workflow_dispatch'])
        preflight, protected = jobs.split('\n  sign-and-notarize:\n', 1)
        self.assertIn("github.ref == 'refs/heads/main' && github.ref_protected", preflight)
        self.assertIn('scripts/check_macos_signing_environment.sh', preflight)
        self.assertIn('git merge-base --is-ancestor "$SOURCE" "$GITHUB_SHA"', preflight)
        self.assertNotIn('secrets.', preflight)
        for fetch in ('ftp.gnu.org', 'mirrors.kernel.org', 'actions/download-artifact@', 'configure', 'make check'):
            self.assertNotIn(fetch, workflow)
        self.assertIn('    needs: select-unsigned\n', protected)
        self.assertIn("    if: github.run_attempt == '1'\n", protected)
        self.assertIn("runs-on: ${{ inputs.target == 'x86_64-apple-darwin' && 'macos-15-intel' || 'macos-15' }}",
                      protected)
        self.assertIn('    environment: macos-release-signing\n', protected)
        self.assertIn('--gmp-prefix "$work/staged/gmp-install" --gmp-receipt "$work/staged/gmp-build.json"', protected)
        positions = [protected.index(step) for step in (
            'stage_github_macos_signing_input.py stage', 'sign-checker --work',
            'build_paired_native.py cli', '.cli.link_map.gmp_archive_sha256', 'sign-product --work', 'notarize --work',
            'verify-installed --install-"$mode"', 'uses: actions/upload-artifact@',
        )]
        self.assertEqual(positions, sorted(positions))
        install_input = triggers.split('      verify_installed:\n', 1)[1]
        self.assertRegex(install_input, r'(?m)^        default: false$')
        install = protected.split('      - name: Install the stapled native package and verify first use\n', 1)[1]
        install = install.split('      - name:', 1)[0]
        self.assertTrue(install.startswith("        if: inputs.verify_installed\n"))
        self.assertIn("TARGET: ${{ inputs.target }}", install)
        self.assertIn('test "$(jq -er .route.target "$receipt")" = "$TARGET"', install)
        self.assertIn('--target "$TARGET"', install)
        self.assertIn('verify-installed --install-"$mode" --offline-first-use', install)
        self.assertIn('Wrong-release refusal is unverified.', install)
        self.assertNotIn('secrets.', install)
        self.assertIn('.archive.sha256 "$receipt"', install)
        self.assertIn('mv "$work/native-installation.json" "$work/receipts/native-installation.json"', install)
        self.assertIn("default: ''", triggers.split('      retention_certificate_sha256:\n')[1])
        self.assertIn('test "$VERIFY_INSTALLED" = true', protected)
        self.assertLess(protected.index('retain_macos_package.py prepare'), protected.index('sign-checker --work'))
        self.assertLess(protected.index('native-installation.json'), protected.index('retain_macos_package.py seal'))
        guard = "if: success() && inputs.verify_installed && inputs.retention_certificate_sha256 != ''"
        self.assertEqual(protected.count(guard), 2)
        transfer = ("if: success() && inputs.distribution_candidate && inputs.verify_installed "
                    "&& inputs.qualification_certificate_sha256 != ''")
        self.assertEqual(protected.count(transfer), 2)
        self.assertIn("default: ''", triggers.split('      qualification_certificate_sha256:\n')[1])
        self.assertNotIn('QLEISLI_V034_TRANSFER_KEY', workflow)
        self.assertNotIn('QLEISLI_V035_TRANSFER_KEY', workflow)
        self.assertNotIn('QLEISLI_V036_TRANSFER_KEY', workflow)
        self.assertNotIn('VERIFICATION_DER_BASE64', preflight)
        self.assertIn('v035_transfer.py route', preflight)
        self.assertIn('if [[ "$transfer" = v035 || "$transfer" = v036 ]]; then', preflight)
        self.assertIn('test "$GITHUB_TRIGGERING_ACTOR" = "$GITHUB_REPOSITORY_OWNER"', preflight)
        self.assertIn('deployments: read', preflight)
        self.assertNotIn('deployments: write', workflow)
        self.assertIn('transfer: ${{ steps.unsigned.outputs.transfer }}', preflight)
        self.assertIn('TRANSFER_PROFILE: ${{ needs.select-unsigned.outputs.transfer }}', protected)
        for label in ('v035', 'v036'):
            choice = f"needs.select-unsigned.outputs.transfer == '{label}' && vars.QLEISLI_{label.upper()}_VERIFICATION_DER_BASE64"
            self.assertEqual(protected.count(choice), 2)
        self.assertEqual(protected.count("v035|v036) python3 -I -B scripts/v035_transfer.py"), 2)
        for job in (preflight, protected):
            self.assertIn('set -- --distribution-candidate', job)
        for profile in ('v034', 'v035'):
            self.assertLess(protected.index(profile + '_transfer.py check'), protected.index('sign-checker --work'))
            self.assertLess(protected.index('retain_macos_package.py seal'), protected.index(profile + '_transfer.py seal'))
        self.assertEqual(protected.count('uses: actions/upload-artifact@'), 3)
        self.assertEqual(re.findall(r'(?m)^          path: (.+)$', protected),
                         ['${{ runner.temp }}/macos-signed-rehearsal/stapled.pkg.cms',
                          '${{ runner.temp }}/macos-signed-rehearsal/qualification-${{ needs.select-unsigned.outputs.transfer }}.cms',
                          '${{ runner.temp }}/macos-signed-rehearsal/receipts/*.json'])

    def test_install_step_with_and_without_a_legacy_checker(self):
        workflow = (ROOT / '.github/workflows/macos-signing-rehearsal.yml').read_text()
        step = workflow.split('      - name: Install the stapled native package and verify first use\n', 1)[1]
        script = textwrap.dedent(step.split('        run: |\n', 1)[1].split('      - name: ', 1)[0])
        stubs = 'jq() { if [[ "$2" == .product_version ]]; then echo "$VERSION"; else echo "$TARGET"; fi; }\npython3() { printf "%s\\n" "$@"; }\n'
        for legacy, version in ((False, None), (True, None), (True, "0.3.2"), (True, "0.3.3"),
                                (True, "0.3.4"), (True, "0.3.5"), (True, "0.3.6")):
            distribution = version is not None
            with self.subTest(legacy=legacy, version=version), tempfile.TemporaryDirectory(prefix='install test ') as tmp:
                work = Path(tmp) / 'macos-signed-rehearsal'
                (work / 'receipts').mkdir(parents=True)
                checker = work / 'staged' / 'legacy-checker'
                if legacy:
                    checker.parent.mkdir()
                    checker.touch()
                env = dict(os.environ, RUNNER_TEMP=tmp, TARGET='aarch64-apple-darwin',
                           GITHUB_STEP_SUMMARY=str(Path(tmp) / 'summary'))
                env['DISTRIBUTION_CANDIDATE'] = str(distribution).lower()
                env['VERSION'] = version or ""
                result = subprocess.run(['/bin/bash', '-c', stubs + script], cwd=tmp, env=env,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual('Wrong-release refusal is unverified.' in result.stdout, not legacy)
                args = (work / 'receipts/native-installation.json').read_text().splitlines()
                mode = 'distribution' if distribution else 'rehearsal'
                self.assertIn('--install-' + mode, args)
                self.assertEqual(args[args.index('--archive') + 1], str(work / f'stapled-{mode}.pkg'))
                controls = ['--legacy-kernel', str(checker)] if legacy else []
                if distribution:
                    controls.extend(['--distribution-version', version])
                self.assertEqual(args[args.index('--offline-first-use') + 1:args.index('--archive')], controls)

    def test_pinned_gmp_tries_each_reviewed_origin_and_refuses_unverified_bytes(self):
        fetch = action('pinned-gmp').split('    - name: Fetch the pinned GMP source\n', 1)[1]
        fetch = textwrap.dedent(fetch.split('      run: |\n', 1)[1].split('    - name: ', 1)[0])
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            downloader = directory / 'curl'
            downloader.write_text('''#!/bin/bash
set -eu
printf '%s\\n' "${@: -1}" >> "$TEST_CURL_LOG"
while [ "$1" != --output ]; do shift; done
if [ "$3" = https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz ]; then
  printf 'partial' > "$2"
  exit 28
fi
printf 'unreviewed archive' > "$2"
''')
            downloader.chmod(0o700)
            log = directory / 'curl.log'
            env = dict(os.environ, GMP_DIRECTORY=str(directory / 'gmp'), TEST_CURL_LOG=str(log))
            env['PATH'] = temporary + os.pathsep + env['PATH']
            refused = subprocess.run(['bash', '-c', fetch], cwd=ROOT, env=env, capture_output=True)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn(b'Could not acquire the pinned GMP source', refused.stderr)
            self.assertEqual(log.read_text().split(), ['https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz',
                                                       'https://mirrors.kernel.org/gnu/gmp/gmp-6.3.0.tar.xz'])
        build = action('pinned-gmp').split('    - name: Build and test the pinned GMP archive\n', 1)[1]
        self.assertIn('python3 scripts/build_pinned_gmp.py build --target "$GMP_TARGET"', build)

    def test_unsigned_rehearsal_builds_against_one_pinned_prefix(self):
        steps = action('unsigned-package-rehearsal')
        order = ('Bind the runner and checkout', 'Verify the locked compiler and AC5 dependency graph',
                 'uses: ./.github/actions/pinned-gmp', 'scripts/build_paired_native.py pair',
                 'scripts/check_paired_checker.py')
        self.assertEqual(sorted(order, key=steps.index), list(order))
        self.assertIn('--manifest-path research/rinf-scalar-gmp/Cargo.toml > /dev/null', steps)
        self.assertIn('--checker-output "$work/stage/bin/qleisli-kernel"', steps)
        self.assertIn('--cli-output "$work/stage/bin/qleisli"', steps)
        linux = steps.split("python3 scripts/rehearse_linux_package.py", 1)[1].split("    - name:", 1)[0]
        self.assertIn('--policy "$baseline" --development-pair "$work/evidence/paired-native-build.json"', linux)
        for option in ("--cli-sha256", "--checker-sha256", "--policy-sha256"):
            self.assertNotIn(option, linux)
        self.assertIn('--minimum-macos "$MACOSX_DEPLOYMENT_TARGET" --wide-phase', steps)
        ac5 = steps.split('Run the AC5 measurements with the package pair\'s GMP', 1)[1]
        self.assertIn('cmp "$toolchain/lib/libgmp.a" "$work/gmp-install/lib/libgmp.a"', ac5)
        self.assertIn('"$toolchain/bin/lake" env "$toolchain/bin/leanc" -O2 -v', ac5)
        self.assertIn('tee "$work/evidence/ac5-reference-link.log"', ac5)

    def test_rust_smoke_requires_diagnostic_and_corpus_checks(self):
        self.assertIn('run: python3 scripts/run_selected_tests.py cargo +1.99.1 test --locked '
                      '--test structured_exit other_abort_macros_refuse_but_unrelated_punctuation_stays_distinct -- --exact',
                      job('check-rust'))
        self.assertIn('run: python3 scripts/run_selected_tests.py cargo +1.99.1 test --locked '
                      '--test native_roundtrip compiled_project_discovery_selects_current_sources -- --exact',
                      job('check-rust'))

    def test_ordinary_ci_checks_wide_execution_and_the_gmp_crates(self):
        rust = job('check-rust')
        self.assertLess(rust.index('uses: ./.github/actions/pinned-gmp'), rust.index('name: Lint and test the GMP crates'))
        self.assertIn('--features qleisli-rinf-gmp/allocation-counts', rust)
        valgrind = rust.split('name: Run the GMP crate tests under Valgrind', 1)[1]
        self.assertIn('CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER: valgrind', valgrind)
        self.assertIn('--error-exitcode=1 --leak-check=full --errors-for-leak-kinds=definite', valgrind)
        self.assertIn('test --locked --manifest-path rinf-gmp/Cargo.toml --workspace --lib', valgrind)
        self.assertIn('cargo +1.85.0 test --locked --manifest-path rinf-gmp/Cargo.toml --workspace',
                      job('check-rust-msrv'))

        native = job('check-qleisli')
        order = ['uses: ./.github/actions/pinned-gmp', 'uses: ./.github/actions/native-runtime',
                 'cargo +1.99.1 build --locked --bin qleisli',
                 'scripts/check_wide_differential.py --source-cli target/debug/qleisli --checker "$QLEISLI_KERNEL"',
                 '--example wire_tool --target-dir "$crates"',
                 'scripts/check_wide_phase_cross.py --tool "$crates/debug/examples/wire_tool"',
                 'Audit maintained source with the verified support package',
                 '${{ runner.temp }}/native-runtime/wide-phase-cross.json']
        self.assertEqual(sorted(order, key=native.index), order)

    def test_only_a_pinned_tag_build_is_cached_by_its_digest(self):
        legacy = action('legacy-kernel')
        cache = 'actions/cache/{}@55cc8345863c7cc4c66a329aec7e433d2d1c52a9 # v6.1.0'
        order = ['python3 scripts/legacy_kernel.py --target "$LEGACY_TARGET" --plan',
                 "      if: steps.plan.outputs.cache-key != ''\n", cache.format('restore'),
                 '${LEGACY_CACHED:+--cached "$LEGACY_CACHED"}',
                 "      if: steps.plan.outputs.cache-key != '' && steps.prepare.outputs.cache != 'hit'\n",
                 cache.format('save')]
        self.assertEqual(sorted(order, key=legacy.index), order)
        self.assertEqual(legacy.count('        key: ${{ steps.plan.outputs.cache-key }}\n'), 2)
        self.assertEqual(legacy.count('        path: ${{ steps.plan.outputs.cache }}\n'), 2)
        self.assertNotIn('restore-keys', legacy)

    def test_unsigned_rehearsals_bind_evidence_and_publish_only_after_success(self):
        steps = action('unsigned-package-rehearsal')
        order = ('Verify the Linux archive from its extracted payload offline',
                 'Verify the macOS installer from its extracted payload',
                 'uses: ./.github/actions/legacy-kernel', 'scripts/check_packaged_qft.py',
                 'scripts/check_v032_wide_package.py',
                 'scripts/check_sparse_matrix_cutover.py',
                 'scripts/measure_wide_limits.py', 'research/rinf-scalar-gmp/check.py',
                 'scripts/rehearse_source_companion.py', 'test -s "$work/evidence/source-companion/receipt.json"',
                 'Retain the verified package and evidence', 'Retain evidence from a failed rehearsal')
        self.assertEqual(sorted(order, key=steps.index), list(order))
        self.assertEqual(steps.count("--payload \"$work/stage\""), 4)
        self.assertIn('cmp "$toolchain/lib/libgmp.a" "$work/gmp-install/lib/libgmp.a"', steps)
        self.assertIn('"$toolchain/bin/lake" env "$toolchain/bin/leanc"', steps)
        self.assertIn('--repetitions 3000 | tee "$work/evidence/ac5-benchmark-$round.txt"', steps)
        package, diagnostics = steps.split('    - name: Retain evidence from a failed rehearsal')
        package = package.split('    - name: Retain the verified package and evidence')[1]
        for path in ('/evidence/', '/output/', '/gmp-install/include/gmp.h', '/gmp-install/lib/libgmp.a'):
            self.assertIn(path, package)
        self.assertNotIn('always()', package)
        self.assertIn('if: failure()', diagnostics)
        self.assertNotIn('/output/', diagnostics)

    def test_offline_source_rehearsal_uses_extraction_digests_and_the_matching_toolchain(self):
        block = action('unsigned-package-rehearsal').split(
            '    - name: Exercise the pinned source companion with the package binaries offline\n')[1]
        script = textwrap.dedent(block.split('      run: |\n')[1].split('    - name:')[0])
        stub = r'''
rustup() {
  if [[ "$1" == target ]]; then printf '%s\n' "$@" >target-args; else echo "/rust bin/cargo"; fi
}
musl-gcc() { return 0; }
sudo() { return 1; }
python3() {
  if [[ "$1" == -c ]]; then command python3 "$@"; return; fi
  printf '%s\n' "$@" >probe-args
  mkdir "$QLEISLI_REHEARSAL/evidence/source-companion"
  if [[ "$OMIT_RECEIPT" == no ]]; then
    echo ok >"$QLEISLI_REHEARSAL/evidence/source-companion/receipt.json"
  fi
}
'''
        hosts = ('x86_64-unknown-linux-gnu', 'aarch64-apple-darwin', 'x86_64-apple-darwin')
        for target, version in itertools.product(hosts, ('0.3.3', '0.3.4', '0.3.5', '0.3.6')):
            with self.subTest(target=target, version=version), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                work = root / 'pair trial'
                evidence = work / 'evidence'
                evidence.mkdir(parents=True)
                receipt = {'wide_phase': {'executables': {'qleisli': 'a' * 64, 'qleisli-kernel': 'b' * 64}}}
                (evidence / 'rehearsal.json').write_text(json.dumps(receipt))
                env = os.environ | dict(EXPECTED_COMMIT='d' * 40, GITHUB_WORKSPACE=str(root),
                                        REHEARSAL_TARGET=target, QLEISLI_REHEARSAL=str(work),
                                        LEGACY_KERNEL='previous checker', LEGACY_KERNEL_SHA256='c' * 64,
                                        REHEARSAL_VERSION=version, OMIT_RECEIPT='yes')
                manifest = root / 'Cargo.toml'
                manifest.write_text('[package]\nversion = "0.3.2"\n')
                command = ['bash', '-c', stub + script]
                subprocess.run(command, cwd=root, env=env | {'REHEARSAL_VERSION': '0.3.2'}, check=True)
                self.assertFalse((root / 'probe-args').exists())
                self.assertNotEqual(subprocess.run(command, cwd=root, env=env).returncode, 0)
                manifest.write_text(f'[package]\nversion = "{version}"\n')
                self.assertNotEqual(subprocess.run(command, cwd=root, env=env).returncode, 0)
                (evidence / 'source-companion').rmdir()
                subprocess.run(command, cwd=root, env=env | {'OMIT_RECEIPT': 'no'}, check=True)
                self.assertEqual((root / 'probe-args').read_text().splitlines(), [
                    '-I', '-B', 'scripts/rehearse_source_companion.py', '--root', str(root),
                    '--commit', 'd' * 40, '--target', target, '--pair', str(evidence / 'paired-native-build.json'),
                    '--payload', str(work / 'stage'), '--cli-sha256', 'a' * 64, '--kernel-sha256', 'b' * 64,
                    '--legacy-kernel', 'previous checker', '--legacy-kernel-sha256', 'c' * 64,
                    '--rust-bin', '/rust bin', '--work', str(work / 'source-companion'),
                    '--evidence', str(evidence / 'source-companion')])
                if target.endswith('-linux-gnu'):
                    self.assertEqual((root / 'target-args').read_text().splitlines(),
                                     ['target', 'add', '--toolchain', '1.99.1', 'x86_64-unknown-linux-musl'])
                else:
                    self.assertFalse((root / 'target-args').exists())

    def test_manual_compatibility_replays_use_one_pinned_pair_and_keep_the_macos_control(self):
        steps = action('unsigned-package-rehearsal')
        block = steps.split('    - name: Check compatibility against the pinned v0.3.1 checker\n')[1]
        block = block.split('    - name:')[0]
        self.assertIn('REHEARSAL_TARGET: ${{ inputs.target }}', block)
        self.assertIn('LEGACY_KERNEL: ${{ steps.legacy.outputs.checker }}', block)
        self.assertIn('LEGACY_KERNEL_SHA256: ${{ steps.legacy.outputs.sha256 }}', block)
        script = textwrap.dedent(block.split('      run: |\n')[1])
        # Record each probe's arguments in its report, without launching a native checker.
        stub = 'python3() { if [[ "$1" == -c ]]; then command python3 "$@"; else printf "%s\\n" "$@"; fi; }\n'
        hosts = ('x86_64-unknown-linux-gnu', 'aarch64-apple-darwin', 'x86_64-apple-darwin')
        for target, version in itertools.product(hosts, ('0.3.3', '0.3.4', '0.3.5', '0.3.6')):
            with self.subTest(target=target, version=version), tempfile.TemporaryDirectory() as directory:
                work = Path(directory) / 'package pair'
                evidence = work / 'evidence'
                evidence.mkdir(parents=True)
                old = work / 'old checker'
                old.write_bytes(target.encode())
                reference = sha256(old.read_bytes()).hexdigest()
                cli, checker = 'a' * 64, 'b' * 64
                receipt = {'wide_phase': {'executables': {'qleisli': cli, 'qleisli-kernel': checker}}}
                (evidence / 'rehearsal.json').write_text(json.dumps(receipt))
                (work / 'Cargo.toml').write_text(f'[package]\nversion = "{version}"\n')
                env = os.environ | dict(REHEARSAL_TARGET=target, REHEARSAL_VERSION=version, QLEISLI_REHEARSAL=str(work),
                                        LEGACY_KERNEL=str(old), LEGACY_KERNEL_SHA256=reference)
                qft = subprocess.run(['bash', '-c', stub + script], cwd=work, env=env, check=True,
                                     stdout=subprocess.PIPE, text=True)
                self.assertEqual(qft.stdout.splitlines(),
                                 ['scripts/check_packaged_qft.py', '--payload', str(work / 'stage'),
                                  '--cli-sha256', cli, '--kernel-sha256', checker,
                                  '--evidence', str(evidence / 'book-qft')])
                scalar = (evidence / 'legacy-compatibility.json').read_text().splitlines()
                self.assertEqual(scalar, ['scripts/check_v032_wide_package.py', '--payload', str(work / 'stage'),
                                          '--product-version', version, '--cli-sha256', cli,
                                          '--kernel-sha256', checker, '--legacy-kernel', str(old),
                                          '--legacy-kernel-sha256', reference])
                readers = ['--reference', str(old), '--reference-sha256', reference, '--candidate',
                           str(work / 'stage/bin/qleisli-kernel'), '--candidate-sha256', checker]
                self.assertEqual((evidence / 'matrix-wire-cutover.json').read_text().splitlines(),
                                 ['scripts/check_sparse_matrix_cutover.py', *readers, '--compiler',
                                  str(work / 'stage/bin/qleisli'), '--compiler-sha256', cli])
                control = evidence / 'v0.3.1-compatibility-checker'
                if target.endswith('-apple-darwin'):
                    self.assertEqual(control.read_bytes(), old.read_bytes())
                    old.write_bytes(b'changed')
                    result = subprocess.run(['bash', '-c', stub + script], cwd=work, env=env,
                                            stdout=subprocess.PIPE)
                    self.assertNotEqual(result.returncode, 0)
                else:
                    self.assertFalse(control.exists())

    def test_each_unsigned_rehearsal_is_manual_and_binds_the_exact_ref(self):
        runners = {
            'linux': ('ubuntu-24.04', 'x86_64-unknown-linux-gnu'),
            'macos-arm64': ('macos-15', 'aarch64-apple-darwin'),
            'macos-intel': ('macos-15-intel', 'x86_64-apple-darwin'),
        }
        for platform, (runner, target) in runners.items():
            workflow = (ROOT / f'.github/workflows/unsigned-package-{platform}.yml').read_text()
            header, block = workflow.split('\njobs:\n', 1)
            triggers = header.split('\non:\n', 1)[1].split('\n\n', 1)[0]
            with self.subTest(platform=platform):
                self.assertEqual(re.findall(r'(?m)^  ([a-z_]+):$', triggers), ['workflow_dispatch'])
                self.assertIn('      source_commit:\n', triggers)
                self.assertIn('        required: true', triggers.splitlines())
                self.assertIn(f'    runs-on: {runner}\n', block)
                self.assertIn(f'          target: {target}\n', block)
                self.assertIn('uses: ./.github/actions/unsigned-package-rehearsal', block)
                self.assertIn('source-commit: ${{ inputs.source_commit }}', block)
        prep = action('unsigned-package-rehearsal').split('    - uses: ./.github/actions/rust-toolchain')[0]
        for source in ('$GITHUB_SHA', '$GITHUB_WORKFLOW_SHA', '$(git rev-parse HEAD)'):
            self.assertIn(f'test "$EXPECTED_COMMIT" = "{source}"', prep)

    def test_ordinary_support_audit_binds_a_fresh_checker_and_keeps_evidence(self):
        block = job('check-qleisli')
        self.assertIn('persist-credentials: false', block)
        self.assertIn("toolchain: '1.99.1'", block)
        # The only hosted run of these native tests, with run_kernel_tests.py's zero-skip guard.
        native_tests = ('          python3 scripts/run_kernel_tests.py -- \\\n'
                        '            cargo +1.99.1 test --locked --test rinf_scalar --test selected_source_cli '
                        '--test sim --test finite_matrix --test verification_boundary '
                        '--test hierarchical_host\n')
        self.assertEqual(block.count(native_tests), 1)
        execution_fixture = ('cargo +1.99.1 test --locked --test hierarchical_execution '
                             '\\\n            frozen_finite_leaf_executes_through_its_actual_definition_index -- --exact')
        self.assertEqual(block.count(execution_fixture), 1)
        self.assertLess(block.index('uses: ./.github/actions/native-runtime'), block.index(native_tests))
        self.assertLess(block.index(native_tests), block.index('python3 scripts/check_maintained_support.py'))
        self.assertLess(block.index('uses: ./.github/actions/native-runtime'),
                        block.index('python3 scripts/check_maintained_support.py'))
        self.assertIn('--commit "$GITHUB_SHA"', block)
        self.assertIn('--kernel "$QLEISLI_KERNEL"', block)
        self.assertIn('--kernel-report "$RUNNER_TEMP/native-runtime/results.json"', block)
        self.assertIn("name: ${{ steps.support.outputs.profile == 'normal' && 'maintained-support' || "
                      "'support-experiment' }}-${{ github.sha }}-${{ github.run_attempt }}", block)
        self.assertIn('/maintained-support/*.json', block)
        self.assertIn('--work "$RUNNER_TEMP/maintained-support" --stage-stdlib', block)
        stage = block.index('--work "$RUNNER_TEMP/maintained-support" --stage-stdlib')
        compare = block.index('python3 scripts/check_wide_dependencies.py')
        graph = block[stage:compare]
        self.assertIn('work="$RUNNER_TEMP/maintained-support"', graph)
        self.assertIn('cargo metadata --locked --format-version 1 > "$work/compiler.metadata.json"', graph)
        self.assertIn('cargo metadata --locked --format-version 1 --manifest-path "$work/support-source/Cargo.toml"', graph)
        self.assertIn('> "$work/support.metadata.json"', graph)
        self.assertIn('--compiler "$work/compiler.metadata.json" --support "$work/support.metadata.json"', block[compare:])
        self.assertIn('/maintained-support/stdlib/', block)
        sparse_gate_test = ('python3 scripts/check_sparse_matrix_gates.py '
                            '--cli target/debug/qleisli --kernel "$QLEISLI_KERNEL"')
        self.assertEqual(block.count(sparse_gate_test), 1)
        self.assertLess(block.index(native_tests), block.index(sparse_gate_test))
        self.assertLess(block.index(sparse_gate_test), block.index('python3 scripts/check_maintained_support.py'))
        self.assertIn('/native-runtime/sparse-matrix-gates.json', block)
        self.assertNotIn('--approved-release-pair', block)

    def test_prebuilt_mathlib_is_checked_before_compiling_project_code(self):
        from unittest.mock import patch
        import fetch_mathlib
        block = job('check-qptl')
        self.assertLess(block.index('fetch_mathlib.py'), block.index('          lake build'))
        self.assertIn("build: 'false'", block)
        self.assertIn('lake test', block)
        self.assertIn('lake env python3 test_audit.py', block)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'Example.lean').write_text('import Mathlib.A\npublic import Mathlib.B -- imports\n'
                                               'import Mathlib.A\nimport QPTL.Local\n')
            with patch.object(fetch_mathlib.subprocess, 'run') as run:
                fetch_mathlib.fetch([root])
                self.assertEqual([c.args[0] for c in run.call_args_list], [
                    ['lake', 'exe', 'cache', 'get', 'Mathlib.A', 'Mathlib.B'],
                    ['lake', '--no-build', 'build', '+Mathlib.A', '+Mathlib.B']])
                self.assertTrue(all(c.kwargs['check'] for c in run.call_args_list))
                run.side_effect = subprocess.CalledProcessError(1, 'lake')
                with self.assertRaises(subprocess.CalledProcessError):
                    fetch_mathlib.fetch([root])
                self.assertEqual(run.call_count, 3)
        docs = (ROOT / 'scripts/build_qptl_docs.sh').read_text()
        self.assertLess(docs.index('qptl_toolchain(ROOT)'), docs.index('ln -s'))
        self.assertLess(docs.index('fetch_mathlib.py'), docs.index('lake build QPTL'))
        self.assertIn('QPTL:docs', docs)

    def test_qptl_project_docs_refresh_only_when_the_source_commit_changes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            doc_data = root / 'qptl/docbuild/.lake/build/doc-data'
            doc_data.mkdir(parents=True)
            stamp = doc_data.parent / 'qptl-source-commit'
            binaries = root / 'bin'
            binaries.mkdir()

            def executable(name, body):
                path = binaries / name
                path.write_text('#!/bin/sh\n' + body + '\n')
                path.chmod(0o755)

            executable('git', 'if [ "$2" = --show-toplevel ]; then pwd; else printf "%s\\n" "$QPTL_TEST_COMMIT"; fi')
            executable('python3', 'echo @qptl:srcUri.github')
            executable('lake', 'exit 0')

            def build(commit):
                env = dict(os.environ, PATH=f"{binaries}:{os.environ['PATH']}", QPTL_TEST_COMMIT=commit)
                subprocess.run(['bash', ROOT / 'scripts/build_qptl_docs.sh'], cwd=root, env=env,
                               check=True, stdout=subprocess.DEVNULL)
                self.assertEqual(stamp.read_text(), commit + '\n')

            markers = [doc_data / name for name in (
                'QPTL.doc', 'QPTL.RInfCanonical.doc', 'QPTL.RInfCanonical.doc.trace', 'QPTL--library.docs_built',
            )]
            dependency = doc_data / 'Mathlib.Test.doc'
            dependency.write_text('dependency')
            for marker in markers:
                marker.write_text('old')
            build('a' * 40)
            self.assertTrue(all(not marker.exists() for marker in markers))

            for marker in markers:
                marker.write_text('current')
            build('a' * 40)
            self.assertTrue(all(marker.read_text() == 'current' for marker in markers))
            build('b' * 40)
            self.assertTrue(all(not marker.exists() for marker in markers))
            self.assertEqual(dependency.read_text(), 'dependency')

    def test_pages_permissions_and_artifact_are_limited_to_protected_main(self):
        workflow = (ROOT / '.github/workflows/ci.yml').read_text()
        build, deploy = job('check-docs'), job('deploy-pages')
        trusted = ("github.ref == 'refs/heads/main' && github.repository == 'MGYamada/Qleisli' &&")
        self.assertIn('name: qleisli-book-${{ github.sha }}-${{ github.run_attempt }}', build)
        self.assertIn('include-hidden-files: true', build)
        self.assertIn(trusted, deploy)
        self.assertIn("github.ref_protected && (github.event_name == 'push' ||", deploy)
        self.assertIn("github.event_name == 'workflow_dispatch' && inputs.pages_release != ''", deploy)
        self.assertIn('needs: [changes, check-docs]', deploy)
        self.assertIn('name: github-pages\n', deploy)
        for permission in ('pages: write', 'id-token: write', 'contents: write', 'issues: read'):
            self.assertIn(permission, deploy)
            self.assertNotIn(permission, workflow.replace(deploy, ''))
        self.assertIn('name: ${{ needs.check-docs.outputs.book_artifact }}', deploy)
        self.assertIn('name: ${{ steps.release.outputs.site_name }}', deploy)
        self.assertIn('name: ${{ steps.release.outputs.readiness_name }}', deploy)
        self.assertEqual(deploy.count('run-id: ${{ steps.release.outputs.run_id }}'), 2)
        compose = deploy.split('    - name: Compose the main Book with retained release sites', 1)[1]
        self.assertLess(compose.index('scripts/pages_release_input.py'),
                        compose.index('scripts/assemble_release_site.py compose'))
        self.assertIn('pages_release_input.py "$PAGES_RELEASE" --extract-site "$release"', compose)
        self.assertIn('--retained "$mirror" --output "$RUNNER_TEMP/site" "${release_args[@]}"', compose)
        self.assertIn('artifact_name: github-pages-${{ github.run_attempt }}', deploy)
        self.assertEqual(workflow.count('uses: actions/deploy-pages@'), 1)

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

    def test_lightweight_rust_checks_and_local_distribution(self):
        for name, version in [('check-rust', '1.99.1'), ('check-rust-msrv', '1.85.0'),
                              ('check-macos-source', '1.85.0')]:
            block = job(name)
            self.assertIn(f"toolchain: '{version}'", block)
            self.assertIn(f'cargo +{version}', block)
            self.assertIn('--locked', block)
        self.assertIn('--test parser', job('check-rust'))
        local = (ROOT / 'scripts/validate_local.sh').read_text()
        for name in ('check_distribution.py', 'check_qleisli_sources.py', 'stage_stdlib_api.py',
                     'assemble_release_site.py rehearse', '--approved-release-pair'):
            self.assertIn(name, local)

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

    def test_each_lean_build_checks_source_before_elaboration(self):
        source = job('check-source-audit')
        self.assertIn('permissions:\n      contents: read', source)
        self.assertIn('persist-credentials: false', source)
        self.assertIn("build: 'false'", source)
        self.assertIn("use-github-cache: 'false'", source)
        self.assertIn('python3 scripts/check_lean_kernel.py --report', source)
        self.assertIn('python3 scripts/test_lean_source_audit.py -v', source)
        self.assertIn('python3 scripts/test_ci_lean_build.py -v', source)
        self.assertIn('if: always()', source)
        self.assertIn('if-no-files-found: error', source)
        self.assertNotRegex(source, r'(?:secrets\.|environment:|: write|continue-on-error)')
        kernel = job('check-lean-kernel')
        self.assertIn("build: 'false'", kernel)
        self.assertIn("test: 'false'", kernel)
        self.assertNotIn('lake build ', kernel)
        self.assertIn('python3 scripts/test_lean_source_audit.py -v', kernel)
        for test in ('test_compiler_names_are_reserved_at_every_depth',
                     'test_elaborator_references_use_resolved_names',
                     'test_explicit_tactic_defaults_are_still_rejected_by_the_parser'):
            self.assertLess(kernel.index(f'StructuralPolicy.{test}'), kernel.index('ci_lean_build.py library'))
        self.assertLess(kernel.index('python3 scripts/ci_lean_build.py library'), kernel.index('lake env lean '))
        self.assertIn('library-audit.json', kernel)
        runtime = (ROOT / '.github/actions/native-runtime/action.yml').read_text()
        self.assertEqual(runtime.count("test: 'false'"), 2)
        self.assertEqual(runtime.count("build: 'false'"), 2)

    def test_unsigned_rehearsal_uses_the_staged_source_review_once(self):
        rehearsal = action('unsigned-package-rehearsal')
        pair = 'python3 scripts/build_paired_native.py pair'
        self.assertEqual(rehearsal.count(pair), 1)
        self.assertNotIn('scripts/check_lean_kernel.py', rehearsal)
        self.assertLess(rehearsal.index(pair), rehearsal.index('python3 scripts/check_paired_checker.py'))
        self.assertNotIn('lake build', rehearsal)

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

    def test_cache_adapter_restricts_cache_to_cargo_archives(self):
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
