"""Version synchronization cannot edit dependencies or silently refresh evidence."""
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib
import unittest
from unittest.mock import patch
from check_production_coverage import bind_rows
import maintain_release as release
import current_metadata


class ReleaseMaintenance(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for name, section in release.MANIFESTS.items():
            header = '[' + section + ']\n' if section else ''
            self.write(name, header + 'name="qleisli"\nversion = "0.2.8"\n[dependencies.test]\nversion="9.8.7"\n')
        self.write('Cargo.lock', 'version=4\n\n[[package]]\nname="other"\nversion="0.2.8"\n\n[[package]]\nname="qleisli"\nversion="0.2.8"\n')
        self.pilot_manifest = 'research/rinf-scalar-gmp/Cargo.toml'
        self.pilot_lock = 'research/rinf-scalar-gmp/Cargo.lock'
        self.write(self.pilot_manifest, '[package]\nname="qleisli-rinf-gmp-pilot"\nversion = "0.2.8"\n'
                   '[dev-dependencies]\nqleisli = { path = "../.." }\n')
        self.write(self.pilot_lock, 'version=4\n\n[[package]]\nname="qleisli"\nversion="0.2.8"\n'
                   '\n[[package]]\nname="qleisli"\nversion="0.2.8"\nsource="registry+https://example.invalid"\n'
                   '\n[[package]]\nname="qleisli-rinf-gmp-pilot"\nversion="0.2.8"\n')
        self.write('python/qleisli/__init__.py', '__version__ = "0.2.8"\n')
        inventory = dict(groups=[dict(id='python')], enums=[], boundaries=[], capacities=[], sources=[
            dict(path='python/qleisli/__init__.py', group='python',
                 sha256=release.digest((self.root/'python/qleisli/__init__.py').read_bytes()), surface=None),
        ])
        self.write(release.INVENTORY, json.dumps(inventory))
        self.write_coverage(inventory)

    def write_coverage(self, inventory):
        coverage = {
            'format': 'qleisli.vm29-coverage', 'version': 3,
            'validation': {
                'current_development': {'version': '0.2.8', 'status': 'unpublished'},
                'published_baseline': {'version': '0.2.7', 'status': 'published and verified'},
                'proof_status': 'open',
            },
            'groups': [dict(id=group['id']) for group in inventory['groups']],
            'boundaries': [dict(id=boundary['id']) for boundary in inventory['boundaries']],
            'paths': [{'id': 'existing-path', 'status': 'open'}],
        }
        bind_rows(coverage, inventory, release.stale_rows(coverage, inventory))
        self.write(release.COVERAGE, json.dumps(coverage))

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if name in current_metadata.CURRENT_PATHS:
            current_metadata.write_json(self.root, name, json.loads(text))
        else:
            path.write_text(text)

    def test_plan_is_read_only_and_preserves_dependency_versions(self):
        before = (self.root/'Cargo.toml').read_bytes()
        changes = release.version_plan(self.root, '0.2.9')
        self.assertEqual(len(changes), 11)
        self.assertIn('qptl/lakefile.toml', changes)
        self.assertEqual((self.root/'Cargo.toml').read_bytes(), before)
        for name in release.MANIFESTS:
            self.assertIn('version="9.8.7"', changes[name])
        self.assertIn('name="other"\nversion="0.2.8"', changes['Cargo.lock'])
        pilot = tomllib.loads(changes[self.pilot_manifest])
        self.assertEqual(pilot['package']['version'], '0.2.9')
        self.assertEqual(pilot['dev-dependencies']['qleisli'], {'path': '../..'})
        packages = tomllib.loads(changes[self.pilot_lock])['package']
        self.assertEqual([package['version'] for package in packages], ['0.2.9', '0.2.8', '0.2.9'])
        data, rows = release.inventory_plan(self.root, changes, [])
        self.assertEqual(rows[0]['classification'], 'version-only')
        self.assertEqual(data['sources'][0]['sha256'], release.digest(changes['python/qleisli/__init__.py'].encode()))

    def test_analysis_workspace_locks_follow_their_local_packages(self):
        for tool in ('qlt', 'qcp', 'qdb'):
            linked = tool != 'qdb'
            manifest = f'[package]\nname="{tool}"\nversion="0.2.8"\n'
            lock = f'version=4\n\n[[package]]\nname="{tool}"\nversion="0.2.8"\n'
            if linked:
                manifest += '[dependencies]\nqleisli = { path = "../.." }\n'
                lock += '\n[[package]]\nname="qleisli"\nversion="0.2.8"\n'
            self.write(f'{tool}/cli/Cargo.toml', manifest)
            self.write(f'{tool}/cli/Cargo.lock', lock)
        changes = release.version_plan(self.root, '0.2.9')
        for tool in ('qlt', 'qcp', 'qdb'):
            self.assertEqual(tomllib.loads(changes[f'{tool}/cli/Cargo.toml'])['package']['version'], '0.2.9')
            packages = tomllib.loads(changes[f'{tool}/cli/Cargo.lock'])['package']
            self.assertEqual({package['version'] for package in packages}, {'0.2.9'})

    def test_older_source_layout_has_no_pilot_to_synchronize(self):
        (self.root / self.pilot_lock).unlink()
        with self.assertRaises(FileNotFoundError):
            release.version_plan(self.root, '0.2.9')
        (self.root / self.pilot_manifest).unlink()
        (self.root / self.pilot_manifest).parent.rmdir()
        changes = release.version_plan(self.root, '0.2.9')
        self.assertNotIn(self.pilot_manifest, changes)
        self.assertNotIn(self.pilot_lock, changes)
        self.assertIn('version = "0.2.9"', changes['Cargo.toml'])

    def test_gmp_crates_share_the_product_version_in_their_lock_and_the_pilot_lock(self):
        backend = f'{release.GMP_BACKEND}/Cargo.toml'
        arithmetic = f'{release.GMP_ARITHMETIC}/Cargo.toml'
        crates_lock = f'{release.GMP_CRATES}/Cargo.lock'
        self.write(backend, '[package]\nname="qleisli-gmp"\nversion="0.2.8"\n')
        self.write(arithmetic, '[package]\nname="qleisli-rinf-gmp"\nversion="0.2.8"\n')
        entries = '\n[[package]]\nname="qleisli-gmp"\nversion="0.2.8"\n' \
                  '\n[[package]]\nname="qleisli-rinf-gmp"\nversion="0.2.8"\ndependencies=["qleisli-gmp"]\n'
        self.write(crates_lock, 'version=4\n' + entries)
        self.write(self.pilot_lock, (self.root / self.pilot_lock).read_text() + entries)
        changes = release.version_plan(self.root, '0.2.9')
        for manifest in (backend, arithmetic):
            self.assertEqual(tomllib.loads(changes[manifest])['package']['version'], '0.2.9')
        for lock in (crates_lock, self.pilot_lock):
            versions = {entry['name']: entry['version'] for entry in tomllib.loads(changes[lock])['package']
                        if entry['name'].startswith('qleisli-') and 'pilot' not in entry['name']}
            self.assertEqual(versions, {'qleisli-gmp': '0.2.9', 'qleisli-rinf-gmp': '0.2.9'})

    def test_the_root_lock_carries_the_gmp_crates_once_the_wide_feature_depends_on_them(self):
        backend = f'{release.GMP_BACKEND}/Cargo.toml'
        arithmetic = f'{release.GMP_ARITHMETIC}/Cargo.toml'
        self.write(backend, '[package]\nname="qleisli-gmp"\nversion="0.2.8"\n')
        self.write(arithmetic, '[package]\nname="qleisli-rinf-gmp"\nversion="0.2.8"\n')
        entries = '\n[[package]]\nname="qleisli-gmp"\nversion="0.2.8"\n' \
                  '\n[[package]]\nname="qleisli-rinf-gmp"\nversion="0.2.8"\ndependencies=["qleisli-gmp"]\n'
        self.write(f'{release.GMP_CRATES}/Cargo.lock', 'version=4\n' + entries)
        self.write(self.pilot_lock, (self.root / self.pilot_lock).read_text() + entries)
        root_lock = (self.root / 'Cargo.lock').read_text()
        self.write('Cargo.toml', (self.root / 'Cargo.toml').read_text()
                   + '[dependencies.qleisli-rinf-gmp]\npath="rinf-gmp/arithmetic"\noptional=true\n')
        with self.assertRaisesRegex(ValueError, 'expected one local qleisli-gmp package in Cargo.lock'):
            release.version_plan(self.root, '0.2.9')
        self.write('Cargo.lock', root_lock + entries)
        changes = release.version_plan(self.root, '0.2.9')
        versions = {entry['name']: entry['version'] for entry in tomllib.loads(changes['Cargo.lock'])['package']}
        self.assertEqual(versions, {'other': '0.2.8', 'qleisli': '0.2.9',
                                    'qleisli-gmp': '0.2.9', 'qleisli-rinf-gmp': '0.2.9'})

    def test_a_gmp_crate_missing_from_its_lock_is_refused(self):
        self.write(f'{release.GMP_BACKEND}/Cargo.toml', '[package]\nname="qleisli-gmp"\nversion="0.2.8"\n')
        self.write(f'{release.GMP_CRATES}/Cargo.lock', 'version=4\n\n[[package]]\nname="other"\nversion="0.2.8"\n')
        with self.assertRaisesRegex(ValueError, 'expected one local qleisli-gmp package'):
            release.version_plan(self.root, '0.2.9')

    def test_preexisting_edits_are_not_disguised_as_version_only(self):
        self.write('python/qleisli/__init__.py', '__version__ = "0.2.8"\nraise RuntimeError("changed behavior")\n')
        changes = release.version_plan(self.root, '0.2.9')
        _, rows = release.inventory_plan(self.root, changes, [])
        self.assertEqual(rows[0]['classification'], 'review-required')
        _, rows = release.inventory_plan(self.root, changes, ['python/qleisli/__init__.py'])
        self.assertEqual(rows[0]['classification'], 'reviewed')

    def git(self, *args):
        return subprocess.check_output(['git', '-C', str(self.root), *args]).decode().strip()

    def test_blocked_plan_records_each_source_against_bound_git_bytes(self):
        cli = 'src/cli.rs'
        removed = 'src/removed.rs'
        added = 'src/analysis.rs'
        body = 'python/qleisli/__init__.py'
        original = 'pub fn parse() -> Option<bool> { None }\n'
        self.write(cli, original)
        self.write(removed, 'pub fn old() {}\n')
        inventory = current_metadata.read_json(self.root, release.INVENTORY)
        inventory['groups'].append(dict(id='source'))
        for name in (cli, removed):
            raw = (self.root / name).read_bytes()
            inventory['sources'].append(dict(path=name, group='source', sha256=release.digest(raw),
                                             surface=release.public_surface(raw.decode())))
        self.write(release.INVENTORY, json.dumps(inventory))
        self.write_coverage(inventory)
        self.git('init', '--quiet')
        self.git('add', '--all')
        self.git('-c', 'user.name=Test', '-c', 'user.email=test@example.invalid',
                 'commit', '--quiet', '-m', 'Capture recorded source bytes')
        base = self.git('rev-parse', 'HEAD')

        self.write(cli, 'pub fn parse() -> Result<bool, String> { Ok(true) }\n')
        (self.root / removed).unlink()
        self.write(added, 'pub fn measure() {}\n')
        self.write(body, '__version__ = "0.2.8"\nCHECK = True\n')
        report = self.root / 'report.json'
        args = ['--root', str(self.root), '--version', '0.2.9', '--inventory-base', base,
                '--report', str(report), '--review-source', cli]
        before = self.git('diff', 'HEAD')
        self.assertEqual(release.main(args + ['--write']), 1)
        self.assertEqual(self.git('diff', 'HEAD'), before)
        result = json.loads(report.read_text())
        self.assertEqual(result['inventory_base'], base)
        self.assertTrue(result['changes'])
        rows = {row['path']: row for row in result['source_review']}
        self.assertEqual({name: row['classification'] for name, row in rows.items()}, {
            cli: 'surface-review-required', body: 'review-required', removed: 'source-removal-review-required',
            added: 'unlisted-source-review-required',
        })
        for name in (cli, body, removed):
            self.assertTrue(rows[name]['diff_base_matches_binding'])
            self.assertIn(f'{base}:{name}', rows[name]['diff'])
        self.assertIn('-' + original, rows[cli]['diff'])
        surface = rows[cli]['surface_change']
        self.assertIn('pub fn parse() -> Option<bool>', surface['recorded']['functions'])
        self.assertIn('pub fn parse() -> Result<bool, String>', surface['proposed']['functions'])

        self.git('add', '--', cli)
        self.git('-c', 'user.name=Test', '-c', 'user.email=test@example.invalid',
                 'commit', '--quiet', '-m', 'Change the current CLI')
        unbound = args.copy()
        unbound[unbound.index(base)] = self.git('rev-parse', 'HEAD')
        self.assertEqual(release.main(unbound), 1)
        result = json.loads(report.read_text())
        self.assertIn('inventory base does not contain recorded source bytes', result['error'])
        cli_row = next(row for row in result['source_review'] if row['path'] == cli)
        self.assertFalse(cli_row['diff_base_matches_binding'])
        self.assertNotIn('diff', cli_row)

    def test_prerelease_updates_exact_product_slots_and_is_repeatable(self):
        self.write('lean-kernel/Protocol/Product.lean', 'def productVersion : String := "0.2.8"\n')
        self.write('README.md', 'Development version: 0.2.8 (unpublished). Latest published version: 0.2.7.\n'
                   'macOS distribution is under consideration.\n')
        source_url = 'https://github.com/MGYamada/Qleisli/blob/v0.2.8/README.md'
        history_url = 'https://github.com/MGYamada/Qleisli/releases/tag/v0.2.7'
        self.write('README.crates.md', 'Package version: **0.2.8**\n'
                   'macOS distribution is under consideration.\n' + source_url + '\n' + history_url + '\n')
        self.write('python/README.md', 'separately installed Qleisli 0.2.8 Rust executable\n')
        self.write('src/lib.rs', '//! [Source](' + source_url + ')\n')
        self.write('CHANGELOG.md', '## 0.2.8\nPreviously selected version.\n')
        for version in ['0.3.0-alpha', '0.3.0-alpha.1', '0.3.0-beta.2', '0.3.0']:
            with self.subTest(version=version):
                changes = release.version_plan(self.root, version)
                self.assertEqual(len(changes), 16)
                for name, section in release.MANIFESTS.items():
                    manifest = tomllib.loads(changes[name])
                    product = manifest[section] if section else manifest
                    self.assertEqual(product['version'], version)
                    self.assertEqual(manifest['dependencies']['test']['version'], '9.8.7')
                packages = tomllib.loads(changes['Cargo.lock'])['package']
                self.assertEqual(packages[0]['version'], '0.2.8')
                self.assertEqual(packages[1]['version'], version)
                self.assertEqual(changes['python/qleisli/__init__.py'], '__version__ = "' + version + '"\n')
                self.assertEqual(changes['lean-kernel/Protocol/Product.lean'],
                                 'def productVersion : String := "' + version + '"\n')
                self.assertIn('Latest published version: 0.2.7.', changes['README.md'])
                self.assertIn('Development version: ' + version, changes['README.md'])
                self.assertIn('Package version: **' + version + '**', changes['README.crates.md'])
                for name in ['README.md', 'README.crates.md']:
                    self.assertIn('macOS distribution is under consideration.', changes[name])
                    self.assertNotIn('cargo install', changes[name])
                self.assertIn('separately installed Qleisli ' + version + ' Rust', changes['python/README.md'])
                for name in ['README.crates.md', 'src/lib.rs']:
                    self.assertIn(source_url.replace('v0.2.8/', 'v' + version + '/'), changes[name])
                self.assertIn(history_url, changes['README.crates.md'])
                self.assertNotIn('CHANGELOG.md', changes)
                for name, text in changes.items():
                    self.write(name, text)
                self.assertEqual(release.version_plan(self.root, version), {})

    def test_malformed_current_document_version_cannot_be_partially_replaced(self):
        for version in ['0.3.0-alpha.01', '0.3.0-', '0.3.0_alpha', '0.3.0-α', '0.3.0+build']:
            self.write('README.md', 'Development version: ' + version + '\n')
            with self.subTest(version=version), self.assertRaisesRegex(ValueError, 'Development version:'):
                release.version_plan(self.root, '0.3.0-alpha')

    def test_shared_semver_python_prerelease_stages(self):
        for version in ['0.3.0-alpha', '0.3.0-alpha.1', '0.3.0-alpha.10',
                        '0.3.0-beta', '0.3.0-beta.2', '0.3.0-rc', '0.3.0-rc.10']:
            with self.subTest(version=version):
                changes = release.version_plan(self.root, version)
                self.assertIn('version = "' + version + '"', changes['Cargo.toml'])

    def test_nonshared_selectors_reject_before_synchronization(self):
        before = {path: path.read_bytes() for path in self.root.rglob('*') if path.is_file()}
        # Unknown stages cannot build Python metadata. Attached counters have
        # lexicographic SemVer order, and .0 aliases the unnumbered Python stage.
        for version in ['0.3.0-dev', '0.3.0-0', '0.3.0-01a', '0.3.0-x-y.Z9',
                        '0.3.0-alpha2', '0.3.0-alpha10', '0.3.0-beta-2',
                        '0.3.0-alpha.0', '0.3.0-beta.0', '0.3.0-rc.0']:
            with self.subTest(version=version), self.assertRaisesRegex(ValueError, 'SemVer/Python ordering'):
                release.version_plan(self.root, version)
        self.assertEqual({path: path.read_bytes() for path in before}, before)

    def test_invalid_versions_and_unknown_review_paths_reject(self):
        for version in ['1.0.0', '0.02.9', '0.3.00', '0.2.9\n', '0.3.0-',
                        '0.3.0-01', '0.3.0-alpha.01', '0.3.0-alpha..1',
                        '0.3.0-.alpha', '0.3.0-alpha.', '0.3.0-alpha_1',
                        '0.3.0-α', '0.3.0+build', '0.3.0-alpha+build', 'v0.3.0-alpha']:
            with self.subTest(version=version), self.assertRaises(ValueError):
                release.version_plan(self.root, version)
        with self.assertRaises(ValueError):
            release.inventory_plan(self.root, {}, ['not-in-inventory'])

    def test_audit_failure_cannot_be_reported_as_completed(self):
        report = self.root/'report.json'
        with patch.object(release, 'command', side_effect=ValueError('audit failed')):
            code = release.main(['--root', str(self.root), '--version', '0.2.9', '--write', '--refresh-registry', '--report', str(report)])
        self.assertEqual(code, 1)
        data = json.loads(report.read_text())
        self.assertEqual(data['status'], 'failed')
        self.assertTrue(data['changes'])
        self.assertEqual(data['error'], 'audit failed')

    def test_cargo_selected_version_updates_only_current_coverage(self):
        cargo = self.root / 'Cargo.toml'
        self.write('Cargo.toml', cargo.read_text().replace('0.2.8', '0.2.9'))
        original = current_metadata.read_bytes(self.root, release.COVERAGE)
        report = self.root / 'report.json'
        args = ['--root', str(self.root), '--report', str(report)]
        self.assertEqual(release.main(args), 0)
        first_plan = json.loads(report.read_text())['coverage_update']
        self.assertEqual(first_plan['path'], release.COVERAGE)
        self.assertEqual(first_plan['before_version'], '0.2.8')
        self.assertEqual(first_plan['after_version'], '0.2.9')
        self.assertEqual(current_metadata.read_bytes(self.root, release.COVERAGE), original)

        with patch.object(release, 'command'):
            self.assertEqual(release.main(args + ['--write']), 0)
        self.assertEqual(json.loads(report.read_text())['coverage_update'], first_plan)
        expected = json.loads(original)
        self.assertEqual(first_plan['version_only_rebound_rows'], ['group:python'])
        expected['validation']['current_development']['version'] = '0.2.9'
        updated_inventory = current_metadata.read_json(self.root, release.INVENTORY)
        bind_rows(expected, updated_inventory, ['group:python'])
        self.assertEqual(current_metadata.read_json(self.root, release.COVERAGE), expected)
        self.assertEqual(release.main(args), 0)
        self.assertNotIn('coverage_update', json.loads(report.read_text()))

    def test_version_update_never_binds_a_changed_coverage_row(self):
        inventory = current_metadata.read_json(self.root, release.INVENTORY)
        inventory['groups'][0]['obligation'] = 'changed without a VM29 review'
        self.write(release.INVENTORY, json.dumps(inventory))
        before = {path: path.read_bytes() for path in self.root.rglob('*') if path.is_file()}
        report = self.root / 'report.json'
        args = ['--root', str(self.root), '--report', str(report), '--version', '0.2.9', '--write']
        self.assertEqual(release.main(args), 1)
        self.assertEqual(json.loads(report.read_text())['error'],
                         'review VM29 coverage before synchronizing the product version: group:python')
        self.assertEqual({path: path.read_bytes() for path in before}, before)

    def test_unscanned_source_edit_needs_coverage_review_before_version_update(self):
        runtime = 'python/qleisli/__init__.py'
        self.write(runtime, '__version__ = "0.2.8"\nraise RuntimeError("changed behavior")\n')
        coverage = current_metadata.read_json(self.root, release.COVERAGE)
        report = self.root / 'report.json'
        args = ['--root', str(self.root), '--report', str(report), '--version', '0.2.9', '--write']
        self.assertEqual(release.main(args), 1)
        self.assertIn('--review-source', json.loads(report.read_text())['error'])
        with patch.object(release, 'command'):
            self.assertEqual(release.main(args + ['--review-source', runtime]), 1)
        self.assertIn('review VM29 coverage before synchronizing the product version: group:python',
                      json.loads(report.read_text())['error'])
        self.assertEqual(current_metadata.read_json(self.root, release.COVERAGE), coverage)
        self.assertIn('0.2.8', (self.root / 'Cargo.toml').read_text())

        # Review and pin the source and coverage at the current version first.
        same_version = ['--root', str(self.root), '--report', str(report), '--write', '--review-source', runtime]
        with patch.object(release, 'command'):
            self.assertEqual(release.main(same_version), 0)
        inventory = current_metadata.read_json(self.root, release.INVENTORY)
        self.assertEqual(release.stale_rows(coverage, inventory), ['group:python'])
        bind_rows(coverage, inventory, ['group:python'])
        current_metadata.write_json(self.root, release.COVERAGE, coverage)
        with patch.object(release, 'command'):
            self.assertEqual(release.main(args), 0)
        self.assertEqual(release.stale_rows(current_metadata.read_json(self.root, release.COVERAGE),
                                           current_metadata.read_json(self.root, release.INVENTORY)), [])


    def test_write_keeps_rows_and_member_order_in_canonical_text_and_report_format(self):
        runtime = 'python/qleisli/__init__.py'
        unchanged = 'python/aaa_metadata.py'
        old_runtime = '__version__ = "0.2.8"\n# ζ ≤ [quoted] and \\escaped\n'
        new_runtime = old_runtime.replace('"0.2.8"', '"0.2.9"', 1)
        self.write(runtime, old_runtime)
        self.write(unchanged, 'LABEL = "unchanged"\n')
        inventory = {
            'format': 'serializer regression',
            'groups': [{'id': 'source \"ζ\"\n[config]'}, {'id': 'source-config'}],
            'enums': [], 'boundaries': [], 'capacities': [],
            'before': {'sources': [], 'note': 'ζ ≤ [brackets] "quoted"\n literal \\u03b6'},
            'sources': [
                {'surface': None, 'group': 'source \"ζ\"\n[config]', 'path': unchanged,
                 'sha256': release.digest((self.root / unchanged).read_bytes())},
                {'path': runtime, 'sha256': release.digest(old_runtime.encode()),
                 'surface': None, 'group': 'source-config'},
            ],
            'after': {'note': '雪\nnewline\ttab\\backslash', 'nested': [{}, []]},
        }
        # Source rows are sorted by path, and each row has a different member
        # order. Nested sources and escaped text are not markers.
        self.write(release.INVENTORY, json.dumps(inventory))
        self.write_coverage(inventory)
        expected = json.loads(json.dumps(inventory))
        expected['sources'][1]['sha256'] = release.digest(new_runtime.encode())
        report = self.root / 'report.json'
        with patch.object(release, 'command') as command:
            code = release.main(['--root', str(self.root), '--version', '0.2.9',
                                 '--write', '--report', str(report)])
        self.assertEqual(code, 0)
        self.assertEqual([call.args[0][1:] for call in command.call_args_list], [
            ['scripts/check_verification_inventory.py'],
            ['scripts/check_production_coverage.py'],
            ['scripts/check_schema_registry.py', '--source-only'],
            ['scripts/check_docs.py'],
            ['scripts/check_editions.py'],
        ])
        self.assertTrue(all(call.args[1] == self.root.resolve() for call in command.call_args_list))
        self.assertEqual((self.root / runtime).read_text(), new_runtime)
        self.assertEqual((self.root / unchanged).read_text(), 'LABEL = "unchanged"\n')
        actual = current_metadata.read_bytes(self.root, release.INVENTORY).decode('utf-8')
        self.assertEqual(actual, current_metadata.render(expected))
        parsed = json.loads(actual)
        self.assertEqual(parsed, expected)
        self.assertEqual(list(parsed), list(inventory))
        self.assertEqual([list(row) for row in parsed['sources']],
                         [list(row) for row in inventory['sources']])
        lines = actual.splitlines()
        start = lines.index('  "sources": [')
        self.assertEqual(lines[start + 1:start + 4], [
            '    ' + json.dumps(expected['sources'][0], separators=(',', ':'), ensure_ascii=False) + ',',
            '    ' + json.dumps(expected['sources'][1], separators=(',', ':'), ensure_ascii=False),
            '  ],',
        ])
        self.assertIn('    "nested": [{},[]]', lines)
        raw_report = report.read_bytes()
        result = json.loads(raw_report)
        self.assertEqual(result['status'], 'passed')
        self.assertEqual(result['version'], '0.2.9')
        self.assertEqual([(row['path'], row['classification']) for row in result['source_review']],
                         [(runtime, 'version-only')])
        # The inventory-specific formatter must not change report encoding.
        self.assertEqual(raw_report, (json.dumps(result, indent=2) + '\n').encode())
        self.assertIn(b'\\u03b6', raw_report)

    def test_noncanonical_inventory_order_is_refused_before_any_write(self):
        inventory = current_metadata.read_json(self.root, release.INVENTORY)
        inventory['sources'].append(dict(path='python/a.py', group='python', sha256='0' * 64, surface=None))
        # Bypass the writer: a hand edit appended the row out of path order.
        (self.root / release.INVENTORY).write_text(current_metadata.render(inventory))
        before = {path: path.read_bytes() for path in self.root.rglob('*') if path.is_file()}
        report = self.root / 'report.json'
        code = release.main(['--root', str(self.root), '--version', '0.2.9', '--write', '--report', str(report)])
        self.assertEqual(code, 1)
        self.assertIn('strictly sorted by path', json.loads(report.read_text())['error'])
        self.assertEqual({path: path.read_bytes() for path in before}, before)


if __name__ == '__main__':
    unittest.main()
