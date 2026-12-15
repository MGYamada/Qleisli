#!/usr/bin/env python3
"""Mutation checks for the #278 historical native-capacity ledger.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import copy
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
from check_native_capacity_dispositions import LEDGER, README, ROOT, SCANNED, check

LIVE_WIRES = 'tests/native_raw.rs::many_live_wires_do_not_require_quadratic_duplicate_checks'
RENAMED = 'tests/source_snapshots.rs::distinct_contract_pairs_and_static_providers_share_original_source_rows'
BOUNDED_WIRES = 'bounded_live_wires_keep_output_order_and_reject_reused_wire_ids'
LIVE_WIRES_IGNORE = ('#[ignore = "#278: historical 80,000-live-wire scaling case; '
                     'maximum-size runs await maintainer authorization"]\n'
                     'fn many_live_wires_do_not_require_quadratic_duplicate_checks')
NATIVE_GATE = ('#[cfg_attr(\n    not(qleisli_native_tests),\n'
               '    ignore = "native-kernel gate: requires QLEISLI_KERNEL"\n)]\n')


class LedgerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(prefix='qleisli-capacity-ledger-')
        cls.addClassCleanup(cls.temp.cleanup)
        cls.baseline = json.loads((ROOT / LEDGER).read_text())
        files = {LEDGER, README, *SCANNED}
        files |= {name.split('::')[0] for case in cls.baseline['cases']
                  for name in case['active_coverage']}
        cls.files = sorted(files)

    def setUp(self):
        self.root = Path(tempfile.mkdtemp(dir=self.temp.name))
        for name in self.files:
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)
        self.data = copy.deepcopy(self.baseline)

    def case(self, historical):
        return next(case for case in self.data['cases'] if case['historical'] == historical)

    def edit(self, name, old, new):
        path = self.root / name
        text = path.read_text()
        self.assertEqual(text.count(old), 1, old)
        path.write_text(text.replace(old, new))

    def bad(self, fragment):
        errors = check(self.root, self.data)
        self.assertTrue(any(fragment in error for error in errors), errors)

    def test_repository_ledger_matches_the_sources(self):
        self.assertEqual(check(ROOT), [])
        self.assertEqual(check(self.root, self.data), [])
        self.assertEqual(len(self.data['cases']), 11)
        self.assertEqual([i for i, case in enumerate(self.data['cases'], 1)
                          if case['disposition'] == 'controlled-regression'], [2, 4, 8, 11])

    def test_reviewed_status_is_specific_to_its_case(self):
        rows = self.data['cases']
        rows[0]['disposition'], rows[1]['disposition'] = rows[1]['disposition'], rows[0]['disposition']
        self.bad('disposition is not a recorded status for this case')

    def test_every_issue_case_needs_exactly_one_row(self):
        del self.data['cases'][0]
        self.bad('exactly the eleven #278 tests')
        self.data = copy.deepcopy(self.baseline)
        self.data['cases'].append(copy.deepcopy(self.data['cases'][0]))
        self.bad('exactly the eleven #278 tests')
        self.data = copy.deepcopy(self.baseline)
        self.case(RENAMED)['issue_name'] = RENAMED
        self.bad('exactly the eleven #278 tests')

    def test_a_rename_maps_the_issue_name_only_while_it_is_absent(self):
        self.case(RENAMED)['historical'] = self.case(RENAMED)['issue_name']
        self.bad('expected one definition, found 0')
        self.bad(f'{RENAMED}: ignored without a #278 ledger row')
        self.data = copy.deepcopy(self.baseline)
        self.edit('tests/source_snapshots.rs', '\nfn providers(',
                  '\nfn distinct_contract_pairs_and_static_providers_share_one_project_snapshot() {}\n'
                  'fn providers(')
        self.bad('the issue name still exists')

    def test_historical_tests_must_stay_ignored_with_the_recorded_reason(self):
        self.edit('tests/native_raw.rs', LIVE_WIRES_IGNORE,
                  'fn many_live_wires_do_not_require_quadratic_duplicate_checks')
        self.bad('exactly one unconditional ignore')

    def test_ignore_reason_drift_and_missing_issue_reference_are_rejected(self):
        self.edit('tests/native_raw.rs', 'historical 80,000-live-wire', 'historical 80k-live-wire')
        self.bad('ignore reason differs from the ledger')
        self.setUp()
        self.edit('tests/native_raw.rs', '"#278: historical 80,000', '"historical 80,000')
        self.case(LIVE_WIRES)['ignore_reason'] = self.case(LIVE_WIRES)['ignore_reason'][6:]
        self.bad('omits #278')

    def test_historical_tests_cannot_switch_to_conditional_or_duplicate_ignores(self):
        reason = self.case(LIVE_WIRES)['ignore_reason']
        self.edit('tests/native_raw.rs', LIVE_WIRES_IGNORE,
                  f'#[cfg_attr(any(), ignore = "{reason}")]\n'
                  'fn many_live_wires_do_not_require_quadratic_duplicate_checks')
        self.bad('exactly one unconditional ignore')
        self.setUp()
        self.edit('tests/native_raw.rs', LIVE_WIRES_IGNORE, NATIVE_GATE + LIVE_WIRES_IGNORE)
        self.bad('exactly one unconditional ignore')
        self.setUp()
        self.edit('tests/native_raw.rs', LIVE_WIRES_IGNORE, '#[ignore]\n' + LIVE_WIRES_IGNORE)
        self.bad('exactly one unconditional ignore')
        # A compiled-out or inverted historical test can no longer run with --ignored.
        for attribute in ('#[cfg(any())]', '# [cfg(any())]', '#[cfg_attr(all(), cfg(any()))]',
                          '#[should_panic]'):
            with self.subTest(attribute=attribute):
                self.setUp()
                self.edit('tests/native_raw.rs', LIVE_WIRES_IGNORE, f'{attribute}\n{LIVE_WIRES_IGNORE}')
                self.bad(f'{LIVE_WIRES}: must be a test with exactly one unconditional ignore')
        self.setUp()
        self.edit('tests/native_raw.rs', 'mod common;\n', '#![cfg(any())]\nmod common;\n')
        self.bad(f'{LIVE_WIRES}: the file carries an inner attribute other than a lint or doc')

    def test_size_witnesses_bind_the_historical_dimensions(self):
        self.edit('tests/native_raw.rs', 'let count = 80_000u32;', 'let count = 8_000u32;')
        self.bad("size witness '80_000u32' is absent")
        self.setUp()
        self.case(LIVE_WIRES)['size_witnesses'] = []
        self.bad('size_witnesses: expected a nonempty list')
        # A comment cannot stand in for a shrunk dimension.
        for smuggled in ('let count = 8u32; // was 80_000u32',
                         'let count = /* 80_000u32 */ 8u32;'):
            with self.subTest(smuggled=smuggled):
                self.setUp()
                self.edit('tests/native_raw.rs', 'let count = 80_000u32;', smuggled)
                self.bad("size witness '80_000u32' is absent")

    def test_stress_fixtures_keep_the_migration_and_historical_load(self):
        path = self.root / 'tests/review_v020.rs'
        original = path.read_text()
        receipt = 'many_receipts_round_trip_shared_source_without_repeated_storage_work'
        trajectory = 'long_source_trajectory_samples_with_the_original_cli_budget'
        selector = 'common::current_source_text('
        for case, witness, replacement in (
                (trajectory, selector, 'read_original('),
                (receipt, selector, 'read_original('),
                (receipt, '24_595usize', '24_565usize'),
                (receipt, 'original.push_str(&" ".repeat(padding))', 'original.clear()')):
            with self.subTest(case=case, witness=witness):
                before, marker, after = original.partition(f'fn {case}()')
                self.assertTrue(marker)
                path.write_text(before + marker + after.replace(witness, replacement, 1))
                self.bad(f"size witness {witness!r} is absent")

    def test_active_coverage_must_exist_and_run(self):
        self.edit('tests/native_raw.rs', f'fn {BOUNDED_WIRES}()', 'fn renamed_bounded_live_wires()')
        self.bad(f'{BOUNDED_WIRES}: expected one definition, found 0')
        self.setUp()
        self.edit('tests/native_raw.rs', f'#[test]\nfn {BOUNDED_WIRES}()',
                  f'#[test]\n#[ignore = "slow"]\nfn {BOUNDED_WIRES}()')
        self.bad(f'{BOUNDED_WIRES}: not an active test')
        self.bad(f'tests/native_raw.rs::{BOUNDED_WIRES}: ignored without a #278 ledger row')
        self.setUp()
        self.edit('tests/native_raw.rs', f'#[test]\nfn {BOUNDED_WIRES}()',
                  f'#[test]\n#[cfg_attr(target_os = "linux", ignore = "slow")]\nfn {BOUNDED_WIRES}()')
        self.bad(f'{BOUNDED_WIRES}: not an active test')
        self.setUp()
        self.edit('tests/native_raw.rs', f'#[test]\nfn {BOUNDED_WIRES}()',
                  f'#[test]\n#[cfg(any())]\nfn {BOUNDED_WIRES}()')
        self.bad(f'{BOUNDED_WIRES}: not an active test')
        self.setUp()
        self.edit('tests/native_raw.rs', f'#[test]\nfn {BOUNDED_WIRES}()', f'fn {BOUNDED_WIRES}()')
        self.bad(f'{BOUNDED_WIRES}: not an active test')

    def test_unit_tests_in_modules_need_the_same_activity(self):
        name = 'terminal_gate_limit_keeps_the_last_admitted_gate'
        self.edit('src/interop/profile.rs', f'    #[test]\n    fn {name}()',
                  f'    #[test]\n    #[ignore]\n    fn {name}()')
        self.bad(f'{name}: not an active test')
        self.setUp()
        self.edit('src/interop/profile.rs', f'    #[test]\n    fn {name}()',
                  f'    #[test]\n    fn {name}() {{}}\n    fn {name}()')
        self.bad(f'{name}: expected one definition, found 2')

    def test_active_tests_cannot_be_compiled_out_or_inverted(self):
        for attribute in ('#[should_panic]', '#[cfg_attr(all(), should_panic)]',
                          '#[cfg_attr(all(), cfg(any()))]', '# [cfg(any())]'):
            with self.subTest(attribute=attribute):
                self.setUp()
                self.edit('tests/native_raw.rs', f'#[test]\nfn {BOUNDED_WIRES}()',
                          f'#[test]\n{attribute}\nfn {BOUNDED_WIRES}()')
                self.bad(f'{BOUNDED_WIRES}: not an active test')
        # This file holds active coverage and no historical test.
        self.setUp()
        self.edit('tests/operation_parameters.rs', 'mod common;\n', '#![cfg(any())]\nmod common;\n')
        self.bad('static_basis_errors_and_concrete_step_instance_limits_reject_without_panics: '
                 'the file carries an inner attribute other than a lint or doc')
        name = 'terminal_gate_limit_keeps_the_last_admitted_gate'
        for old, new, message in (
                ('#[cfg(test)]\nmod tests {', '#[cfg(any())]\n#[cfg(test)]\nmod tests {',
                 'an enclosing module carries an attribute other than #[cfg(test)]'),
                ('#[cfg(test)]\nmod tests {', '#[cfg(test)]\npub(crate) mod tests {\n    #![cfg(any())]',
                 'the file carries an inner attribute other than a lint or doc'),
                ('#[cfg(test)]\nmod tests {', '#[cfg(test)]\nfn tests() {',
                 'defined inside a block other than an inline module')):
            with self.subTest(new=new):
                self.setUp()
                self.edit('src/interop/profile.rs', old, new)
                self.bad(f'{name}: {message}')

    def test_lint_and_doc_attributes_do_not_disable_tests(self):
        self.edit('tests/native_raw.rs', 'mod common;\n',
                  '#![doc = include_str!("README.md")]\n#![allow(dead_code)]\nmod common;\n')
        self.edit('tests/native_raw.rs', f'#[test]\nfn {BOUNDED_WIRES}()',
                  f'#[test]\n#[expect(clippy::too_many_lines, reason = "long")]\nfn {BOUNDED_WIRES}()')
        self.edit('src/interop/profile.rs', '#[cfg(test)]\nmod tests {',
                  '#[cfg(test)]\n#[allow(clippy::unwrap_used)]\nmod tests {')
        self.assertEqual(check(self.root, self.data), [])

    def test_prose_and_literals_cannot_define_active_coverage(self):
        self.edit('tests/native_raw.rs', f'{NATIVE_GATE}#[test]\nfn {BOUNDED_WIRES}()',
                  f'// #[test] fn {BOUNDED_WIRES}() {{}}\n'
                  f'const EXAMPLE: &str = "#[test] fn {BOUNDED_WIRES}() {{}}";\n'
                  f'{NATIVE_GATE}#[test]\nfn renamed_bounded_live_wires()')
        self.bad(f'{BOUNDED_WIRES}: expected one definition, found 0')

    def test_historical_tests_and_unsafe_paths_are_not_active_coverage(self):
        rows = self.case(LIVE_WIRES)['active_coverage']
        rows.append('tests/native_raw.rs::many_branches_share_freshness_history_without_leaking_classical_scopes')
        self.bad('a historical test is not active coverage')
        rows[-1] = '../outside.rs::escape'
        self.bad('expected a repository path.rs::name')
        rows[-1] = BOUNDED_WIRES
        self.bad('expected a repository path.rs::name')
        rows[-1] = rows[0]
        self.bad('expected a nonempty list of distinct nonempty strings')

    def test_lean_coverage_needs_its_namespace_block_and_guards(self):
        lean = 'lean-kernel/Tests.lean'
        self.edit(lean, 'end QleisliKernel.Tests.QirfGraphLimits', 'end QleisliKernel.Tests.Other')
        self.bad('QirfGraphLimits: expected one namespace block')
        self.setUp()
        text = (self.root / lean).read_text()
        start = text.index('namespace QleisliKernel.Tests.QirfGraphLimits')
        end = text.index('end QleisliKernel.Tests.QirfGraphLimits')
        block = text[start:end].replace('#guard', '-- #guard')
        (self.root / lean).write_text(text[:start] + block + text[end:])
        self.bad('QirfGraphLimits: namespace block has no #guard')

    def test_unledgered_ignores_in_the_affected_files_are_rejected(self):
        for path in SCANNED:
            with self.subTest(path=path):
                self.setUp()
                with (self.root / path).open('a') as stream:
                    stream.write('\n#[test]\n#[ignore = "#278 unrelated stress"]\nfn unledgered_stress() {}\n')
                self.bad(f'{path}::unledgered_stress: ignored without a #278 ledger row')
        self.setUp()
        with (self.root / 'tests/review_v020.rs').open('a') as stream:
            stream.write('\n#[cfg_attr(all(), ignore = "always")]\n#[test]\nfn hidden_skip() {}\n')
        self.bad('tests/review_v020.rs::hidden_skip: ignored without a #278 ledger row')
        self.setUp()
        with (self.root / 'tests/review_v020.rs').open('a') as stream:
            stream.write('\n#[ignore = "detached"]\nstruct Detached;\n')
        self.bad('ignore outside a recognized function attribute')

    def test_dispositions_cannot_be_invented(self):
        for status in ('retired', 'equivalent', 'approved', 'pending'):
            with self.subTest(status=status):
                self.data = copy.deepcopy(self.baseline)
                self.case(LIVE_WIRES)['disposition'] = status
                self.bad('disposition is not a recorded status')

    def test_readme_rows_and_remaining_scope_stay_aligned(self):
        self.case(LIVE_WIRES)['remaining_scope'] = 'Nothing remains.'
        self.bad('remaining scope differs from the README')
        self.data = copy.deepcopy(self.baseline)
        self.edit(README, '| 80,000 live wire owners |', '| 80,000 live wires |')
        self.bad('README historical-case rows differ from the ledger')
        self.setUp()
        self.edit(README, '| Historical case | Checked coverage | Remaining scope for #278 |',
                  '| Case | Checked coverage | Remaining scope |')
        self.bad('README: expected one historical-case table')

    def test_ledger_shape_is_closed(self):
        self.data['decision'] = 'approved'
        self.bad('ledger: unexpected top-level fields')
        self.data = copy.deepcopy(self.baseline)
        self.data['version'] = True
        self.bad('ledger: unknown format, version or issue')
        self.data = copy.deepcopy(self.baseline)
        self.case(LIVE_WIRES)['authorized'] = True
        self.bad('ledger: unexpected case fields')
        self.data = copy.deepcopy(self.baseline)
        self.case(LIVE_WIRES)['dimensions'] = ''
        self.bad('ledger: empty or non-string case field')
        self.data = copy.deepcopy(self.baseline)
        self.case(LIVE_WIRES)['active_coverage'] = []
        self.bad('active_coverage: expected a nonempty list')

    def test_missing_files_fail_closed(self):
        (self.root / 'tests/review_v021.rs').unlink()
        self.assertTrue(check(self.root, self.data))
        self.setUp()
        (self.root / LEDGER).unlink()
        self.assertTrue(check(self.root))


if __name__ == '__main__':
    unittest.main()
