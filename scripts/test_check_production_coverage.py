"""Migration coverage must fail closed on omitted or newly exposed paths."""
import copy
import json
from pathlib import Path
import tomllib
import unittest
from unittest.mock import patch
import check_production_coverage as coverage
from check_verification_inventory import variants
from current_metadata import read_json, read_bytes, write_json


def bind_all(data, inventory):
    return coverage.bind_rows(data, inventory, coverage.stale_rows(data, inventory))


class ProductionCoverage(unittest.TestCase):
    def setUp(self):
        self.data = read_json(coverage.ROOT, coverage.COVERAGE)
        self.inventory = read_json(coverage.ROOT, coverage.INVENTORY)

    def test_current_review_accounts_for_all_groups_and_boundaries(self):
        result = coverage.check(coverage.ROOT, self.data, self.inventory)
        self.assertEqual(result['groups'], len(self.inventory['groups']))
        self.assertEqual(result['groups'], 55)
        self.assertEqual(result['public_boundaries'], 31)
        self.assertEqual(result['authority'], 'Lean')
        self.assertEqual(result['target_authority'], 'Lean')
        self.assertEqual(result['migration'], 'single-lean-acceptance-implemented')
        self.assertEqual(result['production_paths'], 51)
        self.assertEqual(result['native_modes'], 28)
        self.assertEqual(result['published_baseline'], '0.2.9')
        product = tomllib.loads((coverage.ROOT / 'Cargo.toml').read_text())['package']
        self.assertEqual(result['development_version'], product['version'])
        self.assertEqual(result['development_status'], 'unpublished')
        raw = next(row for row in self.inventory['enums'] if row['name'] == 'RawOp')
        self.assertEqual(
            set(raw['members']),
            set(variants((coverage.ROOT / raw['path']).read_text(), raw['name'])),
        )

    def test_removed_duplicated_or_unjustified_rows_reject(self):
        for change in [lambda d: d['groups'].pop(), lambda d: d['boundaries'].append(d['boundaries'][0]),
                       lambda d: d['groups'][0].update(blocker=''), lambda d: d['groups'][0].update(cutover_gates=[]),
                       lambda d: d['groups'][0].update(proof_gates=[]),
                       lambda d: d['migration'].update(status='complete'),
                       lambda d: d['boundaries'][0].update(status='untrusted-host'),
                       lambda d: d['boundaries'][0].update(status='component-only'),
                       lambda d: d['boundaries'][0].update(route_test=dict(path='tests/native_paths.rs', test='missing')),
                       lambda d: d['groups'][0].update(status='selected-dual'),
                       lambda d: d.update(authority='Rust'), lambda d: d.update(external_schemas_enabled=True),
                       lambda d: d['gates'][0].update(status='passed')]:
            data = copy.deepcopy(self.data)
            change(data)
            with self.subTest(change=change), self.assertRaises(ValueError):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_draft_analysis_must_remain_a_host_observation(self):
        group = 'analysis-observation'
        self.assertEqual({row['path'] for row in self.inventory['sources'] if row['group'] == group},
                         {'src/analysis.rs', 'src/analysis/commands.rs', 'src/analysis/hierarchy.rs',
                          'src/analysis/simulation.rs', 'src/analysis/suite.rs', 'src/frontend/work.rs',
                          'src/analysis/straight.rs', 'qcp/src/logical.rs', 'qcp/src/target.rs',
                          'qdb/src/debug.rs', 'qdb/macos-arm64.json', 'qdb/environment.py',
                          'qdb/search.py', 'qdb/proof.py', 'qdb/provider.py', 'qdb/worker.py',
                          'qcp/src/measurement.rs', 'qdb/ordered.py', 'qdb/src/obligation.rs',
                          'qdb/src/witness.rs', 'qlt/src/language.rs', 'qlt/src/documentation.rs',
                          'qlt/src/permutation.rs'})
        row = next(row for row in self.data['groups'] if row['id'] == group)
        self.assertEqual(row['status'], 'untrusted-host')
        row['status'] = 'lean-component'
        with self.assertRaisesRegex(ValueError, 'draft analyses'):
            coverage.check(coverage.ROOT, self.data, self.inventory)

    def test_qraii_proposal_producers_cannot_claim_native_authority(self):
        group = 'qraii-local-exit'
        self.assertEqual({row['path'] for row in self.inventory['sources'] if row['group'] == group},
                         {'src/analysis/uncompute/' + name for name in
                          ('capture.rs', 'mod.rs', 'provider.py', 'search.rs', 'tests.rs', 'verify.rs')})
        row = next(row for row in self.data['groups'] if row['id'] == group)
        self.assertEqual(row['status'], 'untrusted-host')
        row['status'] = 'native-execution'
        with self.assertRaisesRegex(ValueError, 'qRAII proposal'):
            coverage.check(coverage.ROOT, self.data, self.inventory)

    def test_new_entrypoint_or_signature_requires_review(self):
        self.inventory['boundaries'][0]['entry_points'].append('new public entry')
        with self.assertRaisesRegex(ValueError, 'surface changed; review VM29 coverage rows boundary:raw,'):
            coverage.check(coverage.ROOT, self.data, self.inventory)
        coverage.bind_rows(self.data, self.inventory, ['boundary:raw'])
        with self.assertRaisesRegex(ValueError, 'entry point'):
            coverage.check(coverage.ROOT, self.data, self.inventory)

    def test_proposals_documentation_and_execution_are_not_acceptance(self):
        paths = {row['id']: row for row in self.data['paths']}
        for name in ('raw-proposal', 'finite-proposal', 'source-documentation',
                     'sized-proposal', 'host-execution', 'hierarchy-execution',
                     'foreign-export', 'checked-views', 'carrier-proposal', 'carrier-views',
                     'ordinary-result-proposal', 'ordinary-result-views', 'qmatch-proposal', 'qmatch-views'):
            data = copy.deepcopy(self.data)
            row = next(row for row in data['paths'] if row['id'] == name)
            self.assertEqual(paths[name]['native_modes'], [])
            row['classification'] = 'native-acceptance'
            with self.subTest(path=name), self.assertRaisesRegex(ValueError, 'classification'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_contract_protocol_cannot_inherit_the_ordinary_root(self):
        row = next(row for row in self.data['paths'] if row['id'] == 'contract-acceptance')
        row['native_modes'] = ['--qirf-native']
        with self.assertRaisesRegex(ValueError, 'classification or binding'):
            coverage.check(coverage.ROOT, self.data, self.inventory)

    def test_carrier_gate_requires_its_own_execution_mode_and_sealed_scope(self):
        for name in ('carrier-check', 'source-carrier-check'):
            for field, value in (
                ('native_modes', ['--qirf-native']),
                ('classification', 'untrusted-proposal'),
                ('boundaries', ['finite-leaf']),
            ):
                data = copy.deepcopy(self.data)
                next(row for row in data['paths'] if row['id'] == name)[field] = value
                with self.subTest(path=name, field=field), self.assertRaisesRegex(ValueError, 'classification or binding'):
                    coverage.check(coverage.ROOT, data, self.inventory)

    def test_carrier_proof_scope_cannot_claim_source_or_guarantee_completion(self):
        for name in ('carrier-check', 'source-carrier-check'):
            for field, value in (
                ('proof_scope', 'Equal metadata proves the full original function AST'),
                ('gaps', 'All runtime, inverse/control and admitted constitutional guarantees are complete'),
            ):
                data = copy.deepcopy(self.data)
                next(row for row in data['paths'] if row['id'] == name)[field] = value
                with self.subTest(path=name, field=field), self.assertRaisesRegex(ValueError, 'finite-carrier proof scope'):
                    coverage.check(coverage.ROOT, data, self.inventory)

    def test_ordinary_result_requires_its_typed_execution_mode(self):
        for field, value in (
            ('native_modes', ['--qirf-native']),
            ('classification', 'untrusted-proposal'),
            ('boundaries', ['finite-leaf']),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == 'ordinary-result-check')[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'classification or binding'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_ordinary_result_proof_scope_cannot_be_widened(self):
        for field, value in (
            ('proof_scope', 'The result storage check proves the complete source function'),
            ('gaps', 'All inputs, quantum nominal interfaces and QS/PR/RS guarantees are complete'),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == 'ordinary-result-check')[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'ordinary-result proof scope'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_runtime_root_keeps_its_native_mode_and_limited_proof_scope(self):
        for field, value, message in (
            ('native_modes', ['--qirf-native'], 'classification or binding'),
            ('proof_scope', 'Complete source and numerical runtime preservation', 'runtime-result proof scope'),
            ('gaps', 'All generic and qmatch obligations are discharged', 'runtime-result proof scope'),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == 'runtime-result-check')[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, message):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_qmatch_component_requires_its_bound_mode_and_explicit_proof_gaps(self):
        for field, value, message in (
            ('native_modes', ['--qirf-native'], 'classification or binding'),
            ('classification', 'untrusted-proposal', 'classification or binding'),
            ('proof_scope', 'The original complete source function is proved', 'qmatch-component proof scope'),
            ('gaps', 'All source/runtime and constitutional obligations are complete', 'qmatch-component proof scope'),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == 'qmatch-check')[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, message):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_qmatch_v5_requires_its_separate_native_mode_and_limited_proof_scope(self):
        for field, value, message in (
            ('native_modes', ['--qmatch-source-check'], 'classification or binding'),
            ('proof_scope', 'Complete source preservation', 'qmatch v5 proof scope'),
            ('gaps', 'All source and runtime proofs are complete', 'qmatch v5 proof scope'),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == 'qmatch-v5-check')[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, message):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_qmatch_and_ordinary_roots_keep_their_original_subject_obligations(self):
        for path, marker in (
            ('src/interchange/native/qmatch.rs', 'qmatch::complete(prepared.graph(), &request)?'),
            ('src/interchange/mod.rs', 'roots.push(programs.len() + evidence)'),
            ('lean-kernel/QleisliKernel/Qirf/Carrier.lean', 'sourceRootFromRoots artifact order attached required [artifact.root]'),
            ('lean-kernel/QleisliKernel/Qirf/Carrier.lean', 'sourceRootWithRows artifact order attached required roots []'),
            ('lean-kernel/Protocol/Qmatch.lean', 'Qirf.ContextSector.check artifact order'),
            ('lean-kernel/Protocol/Qmatch.lean', 'let result ← Qirf.ContextSector.check artifact order request.source.moduleName request.source.functionName\n    request.positions request.sites'),
            ('lean-kernel/Protocol/Qmatch.lean', 'exactWork (Exact.charge (8*(positions.size+1)))'),
            ('lean-kernel/QleisliKernel/Qirf/ContextSector.lean', 'let (context,budget) ← budget.run <| SourceTypes.NaturalAffine.witness\n    (RawTrace.check headers.source.val root.val.dependencies root.val.program positions)\n  return ⟨root,context,budget⟩'),
            ('lean-kernel/QleisliKernel/Qirf/ContextSector.lean', 'let selected ← collect body.context.val.sites'),
            ('lean-kernel/QleisliKernel/Qirf/ContextSector.lean', 'if position : header.request.position = bound.position then'),
            ('lean-kernel/QleisliKernel/Qirf/SelectionCore.lean', 'let (entries,budget) ← budget.run <| SourceTypes.NaturalAffine.witness (header.bindings.val.mapM fun binding =>\n        SourceSector.readEntry artifact root.receipts binding fresh)'),
            ('lean-kernel/QleisliKernel/Qirf/SelectionCore.lean', 'let logical ← SourceTypes.NaturalAffine.witness (NominalSector.checkLogicals'),
            ('lean-kernel/Protocol/ExecutionView/CheckedQmatchV5.lean', 'let checked ← NaturalAffine.witness (RuntimeBodyOperations.read prepared.val\n          artifact.val.2 request.val.combinedRuntime afterPreparation)'),
            ('lean-kernel/Protocol/ExecutionView/CheckedQmatchV5.lean', 'let source ← CheckedQmatchV5.runWith .shared parts.source'),
            ('lean-kernel/QleisliKernel/Qirf/SourceSequence.lean', 'Raw.OwnerFlow.check'),
            ('lean-kernel/QleisliKernel/SourceTypes/SourceTrace.lean', 'theorem Checked.allOriginalCalls '),
            ('lean-kernel/QleisliKernel/Qirf/RawTrace.lean', 'QleisliKernel.Raw.OwnerBoundaries.check'),
            ('lean-kernel/QleisliKernel/Qirf/RawTrace.lean', 'if complete : Qirf.SourceSequence.covers program.operations.length positions = true then'),
            ('lean-kernel/QleisliKernel/Qirf/PrimitiveAction.lean', 'if instruction : interval.slice.operations = [operation kind input output] then'),
            ('lean-kernel/QleisliKernel/Qirf/PrimitiveAction.lean', 'if inputWidth : interval.selected.map (·.bits) = [layout.val.bits] then'),
            ('lean-kernel/QleisliKernel/Qirf/PrimitiveAction.lean', 'if outputWidth : interval.returned.map (·.bits) = [layout.val.bits] then'),
            ('src/interchange/execution_view/finite/qmatch.rs', 'view.list(&request.positions, |w, position| {\n        w.record("source-interval",'),
            ('src/interchange/execution_view/finite/qmatch.rs', 'w.n(site.position.offset as usize)?;'),
            ('src/interchange/execution_view/finite/qmatch.rs', 'w.n(site.position.start as usize)?;'),
            ('src/interchange/execution_view/finite/qmatch.rs', 'w.n(site.position.count as usize)'),
            ('src/interchange/execution_view/finite/qmatch.rs', 'view.list(&request.positions,'),
            ('lean-kernel/Protocol/ExecutionView/CheckedQmatch.lean', '.array (checked.request.positions.map position)'),
            ('lean-kernel/QleisliKernel/Qirf/PureInterval.lean', 'let whole ← SourceTypes.NaturalAffine.witness'),
            ('lean-kernel/Protocol/NativeContext/Bindings.lean', 'theorem run_qmatch_binding '),
        ):
            with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed required original-subject binding')

    def test_carrier_requires_original_source_body_view_and_false_source_claim(self):
        for path, marker in (
            ('lean-kernel/Protocol/Carrier.lean', 'checkSources artifact.sources request'),
            ('lean-kernel/QleisliKernel/Qirf/Carrier.lean', 'guard (actual == specified) .equation'),
            ('lean-kernel/Protocol/ExecutionView/CheckedCarrier.lean', '.inspection | .caller => throw .packet'),
            ('lean-kernel/Protocol/NativeContext/Bindings.lean', 'theorem run_carrier_binding '),
            ('src/frontend/specialize/raw/carrier.rs', 'preservation::validate_subject_with_meanings('),
            ('src/frontend/specialize/raw/carrier.rs', 'pub fn source_meaning_verified(&self) -> bool {\n        false'),
        ):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed reviewed binding')

    def test_provider_reuse_keeps_producer_and_native_root_profiles(self):
        for path, marker in (
            ('src/frontend/compile/instances.rs', 'pub bodies: [BodyState; 4]'),
            ('src/frontend/compile/instances/provider.rs', 'match &self.instances[record].bodies[profile]'),
            ('src/frontend/compile/instances/provider.rs', 'operations::ProviderRoot::of(&body)'),
            ('src/frontend/compile/instances/provider.rs', '!cached.same_artifact(&body)'),
            ('src/frontend/compile/operations.rs', 'ProviderRoot::of(program)'),
            ('src/frontend/compile/operations.rs', '!self.providers[&cache].same_artifact(&self.checked[&key])'),
        ):
            with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed reviewed cache binding')

    def test_contract_bridge_does_not_widen_encoded_or_admitted_guarantees(self):
        for field, claim in (
            ('proof_scope', 'check_sound proves the encoded equation for the original root'),
            ('gaps', 'None; these declarations admit full QS, PR and RS'),
        ):
            data = copy.deepcopy(self.data)
            row = next(row for row in data['paths'] if row['id'] == 'contract-acceptance')
            row[field] = claim
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'native-contract proof scope'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_missing_contract_bridge_or_review_declaration_rejects(self):
        for path, marker in (
            ('lean/Qleisli/NativeContract.lean', 'theorem check_sound'),
            ('tests/fixtures/constitution_v030/native-contract-bridge/Review.lean',
             '#print Qleisli.NativeContract.LeafMeaning'),
        ):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed declaration')

    def test_hierarchy_report_cannot_be_classified_as_ordinary_acceptance(self):
        row = next(row for row in self.data['paths'] if row['id'] == 'hierarchy-request')
        self.assertEqual(row['classification'], 'native-hierarchy-check')
        row['classification'] = 'native-acceptance'
        with self.assertRaisesRegex(ValueError, 'classification'):
            coverage.check(coverage.ROOT, self.data, self.inventory)

    def test_engineering_report_has_a_separate_native_mode_and_cannot_be_exact_acceptance(self):
        path = next(row for row in self.data['paths'] if row['id'] == 'engineering-pure-check')
        self.assertEqual(path['classification'], 'engineering-check')
        self.assertEqual(path['native_modes'], ['--engineering-pure-check'])
        self.assertEqual(path['boundaries'], ['engineering-pure'])
        for field, value in (('classification', 'native-acceptance'),
                             ('classification', 'native-hierarchy-check'),
                             ('native_modes', ['--qirf-contract'])):
            data = copy.deepcopy(self.data)
            row = next(row for row in data['paths'] if row['id'] == 'engineering-pure-check')
            row[field] = value
            with self.subTest(field=field, value=value), self.assertRaisesRegex(ValueError, 'classification or binding'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_engineering_status_cannot_be_promoted_or_reused_for_existing_acceptance(self):
        for section, identifier, status in (
            ('groups', 'engineering-pure', 'native-execution'),
            ('boundaries', 'engineering-pure', 'native-execution'),
            ('groups', 'engineering-instrument', 'native-execution'),
            ('boundaries', 'engineering-instrument', 'native-execution'),
            ('groups', 'engineering-pure-tensor', 'native-execution'),
            ('boundaries', 'engineering-pure-tensor', 'native-execution'),
            ('groups', 'engineering-openqasm', 'native-execution'),
            ('boundaries', 'engineering-openqasm', 'native-execution'),
            ('groups', 'raw-core', 'engineering-check'),
            ('boundaries', 'qirf-native-v029', 'engineering-check'),
        ):
            data = copy.deepcopy(self.data)
            row = next(row for row in data[section] if row['id'] == identifier)
            row['status'] = status
            with self.subTest(section=section, identifier=identifier), self.assertRaisesRegex(ValueError, 'engineering-only status'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_engineering_proof_scope_cannot_claim_source_resources_or_constitutional_discharge(self):
        for field, claim in (
            ('proof_scope', 'epsilon zero promotes the engineering report to exact source Meaning'),
            ('gaps', 'None; the report certifies cleanup, physical realization and QS/PR/RS'),
        ):
            data = copy.deepcopy(self.data)
            row = next(row for row in data['paths'] if row['id'] == 'engineering-pure-check')
            row[field] = claim
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'engineering-pure proof scope'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_missing_engineering_original_byte_or_execution_view_binding_rejects(self):
        for path, marker in (
            ('lean-kernel/Protocol/EngineeringPure.lean', 'theorem checkRetained_bound'),
            ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringPure.lean', 'theorem run_binding'),
            ('lean/Qleisli/NativeEngineeringPureProtocol.lean', 'theorem run_meaning'),
        ):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed declaration')

    def test_instrument_engineering_route_cannot_reuse_exact_or_inspection_acceptance(self):
        path = next(row for row in self.data['paths'] if row['id'] == 'engineering-instrument-check')
        self.assertEqual(path['classification'], 'engineering-check')
        self.assertEqual(path['native_modes'], ['--qirf-engineering-instrument-native'])
        for field, value in (
            ('classification', 'native-acceptance'),
            ('classification', 'native-hierarchy-check'),
            ('native_modes', ['--qirf-contract']),
            ('boundaries', ['engineering-pure']),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == path['id'])[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'classification or binding'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_instrument_scope_cannot_promote_zero_phase_cleanup_resources_or_composition(self):
        for field, claim in (
            ('proof_scope', 'epsilon zero grants exact source Meaning and pure phase/control access'),
            ('proof_scope', 'the Gram contraction and tensor lemmas certify original QIRF native composed handles'),
            ('gaps', 'None; qirf-r8-instrument-v1 certifies hardware cleanup, resources and QS/PR/RS/EXACT'),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == 'engineering-instrument-check')[field] = claim
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'engineering-instrument proof scope'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_instrument_original_roots_public_view_and_actual_meaning_proof_are_required(self):
        for path, marker in (
            ('lean-kernel/Protocol/EngineeringInstrument.lean', 'theorem checkRetained_bound'),
            ('lean-kernel/Protocol/EngineeringInstrument.lean', 'Qirf.read decoded.expectedText.toUTF8'),
            ('lean-kernel/Protocol/ExecutionView/EngineeringInstrument.lean', 'graph value.expected value.checked.expected'),
            ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringInstrument.lean', 'supplied.data == expected.data'),
            ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringInstrument.lean', '.inspection | .caller => throw .packet'),
            ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringInstrument.lean', 'theorem run_binding'),
            ('src/interchange/execution_view/finite/engineering_instrument.rs', 'actual.execution_view_graph().write(w.writer)'),
            ('lean/Qleisli/NativeEngineeringInstrumentProtocol.lean', 'theorem run_meaning'),
        ):
            with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed binding')

    def test_internal_instrument_composition_requires_gram_and_axis_proofs(self):
        for path, marker in (
            ('lean/Qleisli/EngineeringInstrumentPureComparison.lean', 'actual_gram : actual.conjTranspose * actual = 1'),
            ('lean/Qleisli/EngineeringInstrumentComposition.lean', 'theorem gram_completeAdjoint_contraction'),
            ('lean/Qleisli/EngineeringInstrumentComposition.lean', 'theorem feedForward_gram'),
            ('lean/Qleisli/EngineeringInstrumentTensor.lean', 'def rightAxes '),
            ('lean/Qleisli/EngineeringInstrumentTensor.lean', 'theorem tensor_gram'),
        ):
            with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed premise or proof')

    def test_tensor_engineering_route_cannot_reuse_exact_or_single_component_mode(self):
        for field, value in (
            ('classification', 'native-acceptance'),
            ('native_modes', ['--engineering-pure-check']),
            ('boundaries', ['engineering-pure']),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == 'engineering-pure-tensor-check')[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'classification or binding'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_tensor_scope_cannot_replace_composition_or_promote_zero(self):
        for field, claim in (
            ('proof_scope', 'whole-parent Frobenius checking alone certifies additive composition'),
            ('proof_scope', 'epsilon zero grants exact Meaning and target RS'),
            ('gaps', 'None; source, control and emitted-target preservation are complete'),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == 'engineering-pure-tensor-check')[field] = claim
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'engineering-pure-tensor proof scope'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_tensor_originals_total_budget_and_reference_proof_are_required(self):
        for path, marker in (
            ('lean-kernel/Protocol/EngineeringPureTensor.lean', 'theorem checkRetained_bound'),
            ('lean-kernel/QleisliKernel/Qirf/EngineeringPureTensor.lean', 'guard (epsilon == request.epsilon)'),
            ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringPureTensor.lean', 'supplied.data == expected.data'),
            ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringPureTensor.lean', '.inspection | .caller => throw .packet'),
            ('lean/Qleisli/NativeEngineeringPureTensorProtocol.lean', 'theorem run_reference_bound'),
        ):
            with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed required binding')

    def test_target_engineering_requires_its_distinct_execution_mode_and_boundary(self):
        for field, value in (
            ('classification', 'native-acceptance'),
            ('native_modes', ['--qirf-native']),
            ('native_modes', ['--qirf-engineering-instrument-native']),
            ('boundaries', ['engineering-instrument']),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == 'engineering-openqasm-check')[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'classification or binding'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_target_engineering_cannot_claim_source_export_resources_or_exact_promotion(self):
        for field, claim in (
            ('proof_scope', 'The bound proves exact source/export correspondence and target resources'),
            ('gaps', 'No remaining obligation; epsilon zero grants accepted programs and control'),
        ):
            data = copy.deepcopy(self.data)
            next(row for row in data['paths'] if row['id'] == 'engineering-openqasm-check')[field] = claim
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'engineering-openqasm proof scope'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_target_bytes_word_original_ideal_and_full_reference_binding_are_required(self):
        for path, marker in (
            ('lean-kernel/QleisliKernel/Target/CanonicalOpenQasm.lean', 'theorem decode_original'),
            ('lean-kernel/QleisliKernel/Semantics/CanonicalTerminalQasm.lean', 'theorem logical_unit_consumed'),
            ('lean-kernel/QleisliKernel/Qirf/EngineeringOpenQasm.lean', 'exactWork (Exact.charge (1 + request.target.size))'),
            ('lean-kernel/QleisliKernel/Qirf/EngineeringOpenQasm.lean',
             'request.actualSignature == Semantics.CanonicalTerminalQasm.signature'),
            ('lean-kernel/Protocol/EngineeringOpenQasm.lean', 'Qirf.read decoded.expectedText.toUTF8'),
            ('lean-kernel/Protocol/ExecutionView/EngineeringOpenQasm.lean',
             'value.checked.target.original.data.toList'),
            ('lean-kernel/Protocol/ExecutionView/EngineeringOpenQasm.lean', 'value.checked.target.gates.map'),
            ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringOpenQasm.lean',
             '.inspection | .caller => throw .packet'),
            ('lean/Qleisli/NativeEngineeringOpenQasmProtocol.lean', 'theorem run_complete_adjoint_bound'),
        ):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed required binding')

    def test_omitted_route_and_boundary_path_reject(self):
        for change in (lambda d: d['paths'].pop(),
                       lambda d: d['boundaries'][0]['paths'].pop()):
            data = copy.deepcopy(self.data)
            change(data)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, 'path|route'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def check_changed_source(self, name, old, new, checker=None):
        read = Path.read_text
        selected = coverage.ROOT/name
        self.assertIn(old, selected.read_text())
        def altered(path, *args, **kwargs):
            text = read(path, *args, **kwargs)
            return text.replace(old, new, 1) if path == selected else text
        with patch.object(Path, 'read_text', altered):
            if checker is None:
                coverage.check(coverage.ROOT, self.data, self.inventory)
            else:
                checker(coverage.ROOT)

    def test_selected_contracts_and_control_require_the_entry_closure(self):
        for path, marker in (
            ('src/frontend/compile/selected.rs', '                requires_operation_closure,'),
            ('src/frontend/compile/selected.rs', '.map_err(|error| explain_word_limit(&compiler, &closure, error))?;'),
            ('src/frontend/specialize/runtime_selection.rs', 'runtime |= roots.runtime.contains(&callee);'),
            ('src/frontend/specialize/runtime_selection.rs', 'computed |= roots.computed.contains(&callee);'),
            ('src/frontend/specialize/elaborate.rs', 'self.instance.obligations().find(|obligation| {'),
            ('src/frontend/specialize.rs', '.is_none_or(|scope| scope.declarations.contains(&id))'),
            ('src/frontend/specialize.rs', '.filter(|item| self.includes(item.definition))'),
            ('src/frontend/specialize.rs', '.filter(|(id, _)| self.includes(**id))'),
        ):
            with self.subTest(marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed reviewed binding')

    def test_current_native_dispatch_uses_all_canonical_modes(self):
        self.assertEqual(coverage.check_native_dispatch(coverage.ROOT),
                         {mode for row in self.data['paths'] for mode in row['native_modes']})

    def test_new_removed_and_redirected_native_modes_reject(self):
        line = '| "--qirf-native" => some .ordinary'
        replacements = (
            line + '\n  | "--new-mode" => none',
            line + '\n  | "native-alias" => some .ordinary',
            line + '\n  ' + line,
            '',
            '| "--qirf-native" => some .contract',
        )
        for replacement in replacements:
            with self.subTest(replacement=replacement), self.assertRaisesRegex(ValueError, 'native mode'):
                self.check_changed_source('lean-kernel/Protocol/NativeContext.lean', line, replacement,
                                          coverage.check_native_dispatch)

    def test_accepting_default_or_inconsistent_mode_name_rejects(self):
        for old, new in (
            ('| _ => none', '| _ => some .ordinary'),
            ('| .ordinary => "--qirf-native"', '| .ordinary => "--alias"'),
            ('def Mode.parse : String → Option Mode',
             'private def parseOther : String → Option Mode'),
        ):
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, 'native mode'):
                self.check_changed_source('lean-kernel/Protocol/NativeContext.lean', old, new,
                                          coverage.check_native_dispatch)

    def test_hierarchy_calls_must_belong_to_their_own_checkcore_branches(self):
        path = 'lean-kernel/Protocol/ExecutionView/CheckedHierarchy.lean'
        for name, longer in (('Root', 'FourierRoot'), ('Instrument', 'QpeInstrument')):
            call = f'let checked ← structural ({name}.checkAll '
            for replacement in ('', f'let checked ← structural ({longer}.checkAll ',
                                f'let checked ← structural ({name}.checkAllOther ',
                                '-- ' + call):
                with self.subTest(name=name, replacement=replacement), self.assertRaisesRegex(
                        ValueError, 'hierarchy checkCore'):
                    self.check_changed_source(path, call, replacement, coverage.check_native_dispatch)
            # Keep the proof references and all other branches in place.
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, call, f'let checked ← structural ({longer}.checkAll ')

    def test_native_dispatch_checks_single_and_stream_requests_through_the_real_checker(self):
        cli = 'lean-kernel/Cli/NativeContext.lean'
        protocol = 'lean-kernel/Protocol/VerificationRequest.lean'
        for path, call in (
            (cli, '| .ok bytes => replyFor bytes'),
            (cli, 'let (success, reply) := streamReply replyFor bytes'),
            (cli, 'let reply := replyFor bytes'),
            (protocol, 'let (result,left) := check request'),
            (protocol, 'let checked := (NativeContext.run request.obligation productVersion request.packet).run request.work'),
        ):
            with self.subTest(call=call), self.assertRaisesRegex(ValueError, 'native dispatch call'):
                self.check_changed_source(path, call, '-- ' + call, coverage.check_native_dispatch)
        with self.assertRaisesRegex(ValueError, 'source binding changed'):
            self.check_changed_source(cli, '| .ok bytes => replyFor bytes', '| .ok bytes => syntheticReply')
        for row in self.data['paths']:
            self.assertNotIn('runNativeContext', row['checker'])
            if row['native_modes']:
                cli_paths = {s['path'] for s in row['source_bindings'] if s['path'].startswith('lean-kernel/Cli/')}
                self.assertEqual(cli_paths, {cli})
        self.check_changed_source(cli, 'def runNativeContext ', 'def unusedAdapter ')

    def test_native_checker_table_and_main_context_require_review(self):
        for path, old, new in (
            ('lean-kernel/Protocol/NativeContext.lean', '| .hierarchy mode => Native.hierarchy mode',
             '| .hierarchy _ => Native.hierarchy .inspect'),
            ('lean-kernel/Protocol/NativeContext.lean', '| .ordinary => Native.ordinary',
             '| .ordinary => Native.contract'),
            ('lean-kernel/Main.lean', 'open QleisliKernel in', 'open DifferentKernel in'),
            ('lean-kernel/Main.lean', 'import Cli.NativeContext', 'import Other.NativeContext'),
        ):
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, 'native dispatch'):
                self.check_changed_source(path, old, new, coverage.check_native_dispatch)

    def test_native_main_accepts_only_the_current_verification_dispatch(self):
        with self.assertRaisesRegex(ValueError, 'native dispatch'):
            self.check_changed_source('lean-kernel/Main.lean', 'Cli.runWith Protocol.VerificationRequest.reply args',
                                      'Cli.runWith (fun _ => ⟨true, []⟩) args', coverage.check_native_dispatch)

        entry = '| ["--verify-request"] => runVerificationRequest replyFor'
        stream = '| ["--verify-request-stream"] => runVerificationStream replyFor'
        for old, new in (
            (entry, '| ["--verify-request"] => pure 0'),
            (entry, '| ["--verify-request"] => usage'),
            (entry, entry + '\n  | ["--qirf-native", version] => runValidity version'),
            (stream, '| ["--verify-request-stream"] => runVerificationRequest replyFor'),
            ('| [artifact, requirement] =>', '| [artifact, requirement] => pure 0\n  | [artifact, requirement] =>'),
            ('(Protocol.NativeContext.Mode.parse artifact).isSome',
             '(Protocol.NativeContext.Mode.parse artifact).isNone'),
            ('| _ => usage', '| _ => pure 0'),
        ):
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, 'native dispatch'):
                self.check_changed_source('lean-kernel/Cli/NativeContext.lean', old, new,
                                          coverage.check_native_dispatch)

    def test_native_context_guards_and_original_bindings_are_required(self):
        for path, markers in (
            ('lean-kernel/Protocol/NativeContext.lean', [
                'guard (requestedProduct == productVersion) .version\n  let input ← lift (Packet.read bytes)',
                'guard (requestedProduct == productVersion) .version\n      let checked ← check .openQasmPlacement bytes',
                'let input ← lift (Packet.read bytes)\n  let value ← check mode bytes',
                'guard (decide (scope mode value = input.scope)) .packet',
                'theorem run_edition ',
            ]),
            ('lean-kernel/Protocol/VerificationRequest.lean', [
                'let some ⟨obligation, finiteSelection⟩ := readSelector name',
                'some request.selector', 'theorem finite_binding ',
                'theorem ordinary_caller_inclusion_binding ', 'theorem contract_inclusion_binding ',
                'request.includesR3 ∧ decision.scope = .inspection',
            ]),
            ('lean-kernel/Protocol/ExecutionView/Packet.lean', [
                'else if u32 bytes 4 != 2026 then .error .edition',
            ]),
            ('src/interchange/native_context.rs', [
                'fields[1] != mode.base.status()', 'fields[2] != edition.as_str()',
                'fields[3] != env!("CARGO_PKG_VERSION")',
                'fields[4] != mode.argument()', 'fields[5] != scope.name()',
                '!mode.base.permits(scope)',
            ]),
            ('lean-kernel/Protocol/NativeContext/Bindings.lean', [
                'theorem run_ordinary_root_safe ', 'theorem run_contract_binding ',
                'theorem run_hierarchy_binding ', 'theorem run_engineering_pure_binding ',
                'theorem run_engineering_tensor_binding ',
                'theorem run_engineering_instrument_binding ',
                'theorem run_engineering_target_binding ', 'theorem run_openqasm_placement_binding ',
                'theorem run_readout_binding ', 'theorem run_preparation_binding ',
            ]),
        ):
            for marker in markers:
                self.assertEqual((coverage.ROOT/path).read_text().count(marker), 1)
                with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                    self.check_changed_source(path, marker, 'removed binding')

    def test_missing_bound_source_or_checker_declaration_reject(self):
        selected = coverage.ROOT/'lean-kernel/Protocol/NativeContract.lean'
        is_file = Path.is_file
        with patch.object(Path, 'is_file', lambda path: False if path == selected else is_file(path)):
            with self.assertRaisesRegex(ValueError, 'missing production source'):
                coverage.check(coverage.ROOT, self.data, self.inventory)
        with self.assertRaisesRegex(ValueError, 'source binding changed'):
            self.check_changed_source('lean-kernel/Protocol/NativeContract.lean', 'def check ', 'def renamed ')

    def test_missing_documentation_regression_rejects(self):
        with self.assertRaisesRegex(ValueError, 'missing production path regression'):
            self.check_changed_source('tests/cli.rs',
                                      'fn doc_reads_one_file_and_does_not_claim_type_checking()',
                                      'fn renamed_documentation_test()')

    def test_terminal_equation_requires_bound_kernel_full_bodies_and_shared_work(self):
        for marker in (
            'program.kernel()', 'FunctionEvidence::check_retained_with_kernel(',
            'equation.implementation() == &original', 'equation.specification() == &proposed',
            'work: Budget::new(DEFAULT_EXACT_WORK),', 'const MAX_LOCAL_EQUATIONS: usize = 7;',
        ):
            with self.subTest(marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source('src/interop/export/normalization.rs', marker, 'removed binding')

    def test_terminal_target_word_requires_actual_operands_boundaries_and_atomic_replacement(self):
        for path, marker in [('src/interop/profile.rs', 'let mut normalization_barriers = [false; MAX_GATES + 1];'),
 ('src/interop/profile.rs',
  'super::export::finish(&mut circuit, &mut expansion, &normalization_barriers)?;'),
 ('src/interop/export.rs', 'let compaction = expansion.normalizations.terminal(circuit, barriers)?;'),
 ('src/interop/export.rs', '!barriers[*index] && next.wires == op.wires'),
 ('src/interop/export/normalization.rs', 'if barriers[index + 1] || barriers[index + 2] {'),
 ('src/interop/export/normalization.rs', '.charge(circuit.gates.len() + 1)'),
 ('src/interop/export/normalization.rs',
  'let mapped = |op: &GateOp| -> Result<CircuitStep, InteropError> {\n'
  '        let mut step = op.gate.step();'),
 ('src/interop/export/normalization.rs', '|| word[0].wires != word[1].wires'),
 ('src/interop/export/normalization.rs',
  'let mut original = std::mem::take(&mut circuit.gates).into_iter().enumerate();')]:
            self.assertEqual((coverage.ROOT / path).read_text().count(marker), 1)
            with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed terminal binding')

    def test_terminal_target_word_cannot_omit_new_native_and_negative_regressions(self):
        for path, name in [('src/interop/export/normalization.rs',
  'final_target_windows_retain_axes_order_and_nonpure_barriers'),
 ('src/interop/export/normalization.rs',
  'final_target_equation_failure_retains_the_original_gates'),
 ('src/interop/export/normalization.rs',
  'final_target_native_equations_share_full_receipts_and_preserve_all_columns'),
 ('tests/interop.rs', 'ordinary_inlined_hzh_exports_literal_x_across_pure_raw_steps'),
 ('tests/interop.rs', 'final_target_window_does_not_cross_fresh_preparation')]:
            with self.subTest(path=path, test=name), self.assertRaisesRegex(ValueError, 'missing production path regression'):
                self.check_changed_source(path, 'fn ' + name + '(', 'fn omitted_terminal_test(')

    def test_original_source_graph_and_initialization_replay_remain_bound(self):
        for path, marker in [
            ('src/frontend/specialize/lower.rs',
             'pub fn source_trace_graph(&self) -> &[u8] {\n        &self.graph'),
            ('src/frontend/specialize/lower.rs',
             'zero_basis::validate(self)?;\n        preservation::validate(self)'),
            ('src/frontend/specialize/lower.rs',
             'if forward_isometry && !zero_basis::materialized_without_repeat(operation)? {'),
            ('src/frontend/specialize/lower/compact.rs', 'pub(super) fn compact_export('),
            ('src/frontend/specialize/lower/zero_basis.rs',
             'operations::validate_bound(proposal, event, operation, defs, adjoint)'),
            ('src/frontend/specialize/lower/zero_basis/operations.rs',
             'matcher.bound(operation, id, &before, &after, adjoint, 0)'),
            ('src/interchange/hierarchical.rs',
             'pub(crate) fn checker(&self) -> &Path {\n        &self.checker'),
        ]:
            self.assertEqual((coverage.ROOT / path).read_text().count(marker), 1)
            with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed original graph binding')

    def test_ordinary_source_transport_keeps_native_and_source_regressions(self):
        for path, name in [
            ('src/frontend/specialize/lower/zero_basis/transform_tests.rs',
             'forward_preparation_operation_retains_its_original_source_interval'),
            ('src/frontend/specialize/lower/zero_basis/transform_tests.rs',
             'public_isometry_repetition_retains_its_effect_refusal'),
            ('src/frontend/specialize/lower/zero_basis/transform_tests.rs',
             'materialized_unitary_repetition_before_preparation_retains_its_profile_refusal'),
            ('tests/sized_source.rs', 'ordinary_fourier_keeps_each_source_and_its_original_graph'),
            ('tests/sized_source.rs', 'reordered_fourier_roots_and_inverses_preserve_native_phase_and_reference'),
            ('tests/derived_gate_source.rs', 'bundled_fixed_fourier_keeps_positive_exact_coefficients_after_gate_migration'),
            ('src/interchange/hierarchical/runtime.rs',
             'all_native_modes_retain_invoked_canonical_paths_after_alias_and_target_moves'),
        ]:
            with self.subTest(path=path, test=name), self.assertRaisesRegex(ValueError, 'missing production path regression'):
                self.check_changed_source(path, 'fn ' + name + '(', 'fn omitted_original_transport_test(')

    def test_rinf_routes_select_wide_directly_and_charge_before_arithmetic(self):
        control = 'lean-kernel/QleisliKernel/Hierarchical/SparseControlAccess.lean'
        for path, marker in [
            ('lean-kernel/QleisliKernel/CoefficientParadigm.lean', 'match decoded : Wide.decodeWideBytes wire with'),
            ('lean-kernel/QleisliKernel/CoefficientParadigm.lean', 'theorem admitRInfinity_retained '),
            ('lean-kernel/Protocol/ExecutionView/CheckedCoefficient.lean',
             'if input.original[0]! == 3 then runPhase input.original'),
            ('lean-kernel/Protocol/ExecutionView/CheckedCoefficient.lean', 'theorem phaseComputation_exact '),
            ('lean-kernel/Protocol/ExecutionView/CheckedHierarchyCoefficient.lean',
             '| .membership .rInfinity => .wide'),
            (control, 'else RInfScalar.Wide.checkedMul a b'),
            (control, 'exactWork (Exact.charge (productSurcharge left right))'),
            (control, 'exactWork (Exact.charge (conjugateSurcharge value.val.terms))'),
            ('src/interchange/hierarchical/execution.rs', 'work.paradigm == Some(CoefficientParadigm::RInfinity)'),
        ]:
            self.assertEqual((coverage.ROOT/path).read_text().count(marker), 1)
            with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed wide binding')

    def test_prepared_hierarchy_requires_indexed_equivalence_and_paid_full_fallback(self):
        for path, marker in [('lean-kernel/QleisliKernel/Hierarchical/Artifact.lean', 'theorem prepare_proofEndpoints'),
         ('lean-kernel/QleisliKernel/Hierarchical/TypedRule.lean', 'theorem preparedOrdinary_eq'),
         ('lean-kernel/QleisliKernel/Hierarchical/NodeTyping.lean',
          'let charge := selectedRowCost definition scan legacy maps requestBudget +'),
         ('lean-kernel/QleisliKernel/Hierarchical/ContractTyping.lean',
          'let charge := value.selectedRowCost scan legacy (value.mapsCost artifact) requestBudget +'),
         ('lean-kernel/QleisliKernel/Hierarchical/Ports.lean', 'theorem fastPermutation_eq'),
         ('lean-kernel/QleisliKernel/Hierarchical/Ports.lean', 'theorem shapeAfterHeaders_eq'),
         ('lean-kernel/QleisliKernel/Layout.lean', 'theorem identity_structureValid')]:
            with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed prepared binding')

    def test_trace_project_once_requires_actual_projection_precharge_and_original_checks(self):
        for path, marker in [('lean-kernel/QleisliKernel/Hierarchical/CircuitTrace.lean', 'theorem summarizeProjected_eq'),
         ('lean-kernel/QleisliKernel/Hierarchical/CircuitTrace.lean',
          'if state.visits + rawScan atoms d > remaining then .error .limit else\n'
          '    if state.visits + scan atoms d > remaining then .error .limit else'),
         ('lean-kernel/QleisliKernel/Hierarchical/CircuitTrace.lean',
          'scan atoms d + 8 * (1 + node.children.length) * (1 + events) * (1 + span)^2'),
         ('lean-kernel/QleisliKernel/Hierarchical/QpeSchedule.lean',
          'match CircuitTraceStream.inspectOrdered artifact (atoms candidate) artifact.entry.implementation'),
         ('lean-kernel/QleisliKernel/Hierarchical/QpeSchedule.lean',
          'let fourier ← FourierRoot.inspectScheduled artifact view.child ⟨width,view.forward.interface⟩ order remaining'),
         ('lean-kernel/QleisliKernel/Hierarchical/CircuitTraceStream.lean',
          'if precedes ranks index node.children then'),
         ('lean/Qleisli/HierarchicalQpeSchedule.lean',
          'HierarchicalCircuitTraceStream.walks_evaluates'),
         ('lean/Qleisli/HierarchicalQpeSchedule.lean',
          'HierarchicalFourierRoute.inspectScheduled_evaluates leaves'),
         ('lean/Qleisli/HierarchicalFourierRoutePhase.lean',
          'HierarchicalDiagonal.apply_power_at')]:
            with self.subTest(path=path, marker=marker), self.assertRaisesRegex(ValueError, 'source binding changed'):
                self.check_changed_source(path, marker, 'removed prepared binding')

    def test_historical_release_is_not_current_alpha_certification(self):
        for change in (
            lambda d: d['validation']['current_development'].update(status='published and verified'),
            lambda d: d['validation']['published_baseline'].update(version='0.3.0-alpha'),
            lambda d: d['validation'].update(proof_status='discharged'),
        ):
            data = copy.deepcopy(self.data)
            change(data)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, 'status must remain separate'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_new_boundary_requires_an_explicit_route_even_after_surface_refresh(self):
        boundary = copy.deepcopy(self.inventory['boundaries'][0])
        boundary['id'] = 'new-boundary'
        self.inventory['boundaries'].append(boundary)
        row = copy.deepcopy(self.data['boundaries'][0])
        row['id'] = 'new-boundary'
        self.data['boundaries'].append(row)
        bind_all(self.data, self.inventory)
        with self.assertRaisesRegex(ValueError, 'unreviewed public boundary route'):
            coverage.check(coverage.ROOT, self.data, self.inventory)

    def test_coverage_claims_require_review_even_with_current_surface_bindings(self):
        for section, name, field, value in (
            ('paths', 'ordinary-acceptance', 'gaps', 'None.'),
            ('paths', 'hierarchy-qpe', 'proof_scope', 'Full source preservation.'),
            ('groups', 'raw-StructuralCompute', 'status', 'native-execution'),
            ('groups', 'raw-core', 'blocker', 'Complete.'),
            ('boundaries', 'raw', 'blocker', 'Complete.'),
        ):
            with self.subTest(section=section, name=name, field=field):
                data = copy.deepcopy(self.data)
                next(row for row in data[section] if row['id'] == name)[field] = value
                self.assertEqual(coverage.stale_rows(data, self.inventory), [])
                with self.assertRaisesRegex(ValueError, f'unreviewed VM29 coverage claims: {section}:{name}'):
                    coverage.check(coverage.ROOT, data, self.inventory)
        for scope in (None, 'All native checks grant full acceptance.'):
            data = copy.deepcopy(self.data)
            if scope is None:
                del data['classification_scope']
            else:
                data['classification_scope'] = scope
            with self.assertRaisesRegex(ValueError, 'unreviewed VM29 coverage claims: classification_scope'):
                coverage.check(coverage.ROOT, data, self.inventory)

    def test_rebind_cannot_refresh_or_write_over_unreviewed_claims(self):
        self.data['classification_scope'] = 'Expanded scope.'
        self.inventory['groups'][0]['obligation'] = 'changed'
        row = f'group:{self.inventory["groups"][0]["id"]}'
        with patch.object(coverage, 'read_json', side_effect=[self.data, self.inventory]), \
             patch.object(coverage, 'write_json') as write:
            self.assertEqual(coverage.main(['--rebind', row]), 1)
            write.assert_not_called()

    def test_implementation_bytes_alone_keep_described_rust_surfaces_bound(self):
        for source in self.inventory['sources']:
            if source['surface'] and source['surface']['functions']:
                source['sha256'] = '0' * 64
        self.assertEqual(coverage.stale_rows(self.data, self.inventory), [])
        coverage.check(coverage.ROOT, self.data, self.inventory)
        self.assertNotIn('surface_sha256', self.data)
        self.data['surface_sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'per row'):
            coverage.check(coverage.ROOT, self.data, self.inventory)

    def test_extended_rust_items_unbind_only_the_owning_group_after_source_repin(self):
        from check_verification_inventory import public_surface

        rust = next(row for row in self.inventory['sources'] if row['path'] == 'src/interchange/native.rs')
        before = 'pub struct S { n: u8 } pub fn checked() {}'
        rust['surface'] = public_surface(before)
        bind_all(self.data, self.inventory)
        row = 'group:' + rust['group']
        rust['sha256'] = 'a' * 64
        self.assertEqual(coverage.stale_rows(self.data, self.inventory), [])
        for change in (
            before.replace('n: u8', 'pub n: u8'),
            before + ' impl Default for S {}',
            before + ' impl From<u8> for S {}',
            before + ' pub use inner::Handle;',
            before + ' pub const LEVEL: u8 = 3;',
            before + ' pub static EMPTY: u8 = 0;',
            before.replace('pub fn', 'pub unsafe fn'),
            before.replace('pub fn', 'pub async fn'),
            before.replace('pub fn', 'pub extern "C" fn'),
        ):
            with self.subTest(change=change):
                rust['surface'] = public_surface(change)
                self.assertEqual(coverage.stale_rows(self.data, self.inventory), [row])

    def test_an_undescribed_interface_is_bound_to_its_source_digest(self):
        for suffix in ('.lean', '.py', '.qli', '.rs'):
            inventory = copy.deepcopy(self.inventory)
            row = next(row for row in inventory['sources'] if row['path'].endswith(suffix)
                       and (not row['surface'] or not row['surface']['functions']))
            row['sha256'] = '0' * 64
            with self.subTest(path=row['path']):
                self.assertEqual(coverage.stale_rows(self.data, inventory), [f'group:{row["group"]}'])
                with self.assertRaisesRegex(ValueError, 'surface changed; review VM29 coverage rows'):
                    coverage.check(coverage.ROOT, self.data, inventory)

    def test_a_structural_change_unbinds_only_the_rows_it_belongs_to(self):
        sources = {row['path']: row for row in self.inventory['sources']}
        rust = next(row for row in self.inventory['sources'] if row['surface'] and row['surface']['functions'])
        lean = next(row for row in self.inventory['sources'] if row['surface'] is None and row['group'] != rust['group'])
        enum = self.inventory['enums'][0]
        tag, constructor = next(iter(enum['members'].items()))
        capacity = self.inventory['capacities'][0]
        boundary = self.inventory['boundaries'][0]
        group = self.inventory['groups'][0]
        changes = [
            (lambda: rust['surface']['functions'].append('pub fn added()'), [f'group:{rust["group"]}']),
            (lambda: self.inventory['sources'].append(dict(path='src/new.rs', group=lean['group'], sha256='0' * 64,
                                                           surface=None)), [f'group:{lean["group"]}']),
            (lambda: lean.update(group=rust['group']), sorted({f'group:{rust["group"]}', f'group:{lean["group"]}'})),
            (lambda: constructor.update(declaration=constructor['declaration'] + ' changed'),
             [f'group:{constructor["group"]}']),
            (lambda: capacity.update(value='changed'), [f'group:{sources[capacity["source"]]["group"]}']),
            (lambda: boundary.update(request='changed'), [f'boundary:{boundary["id"]}']),
            (lambda: group.update(obligation='changed'), [f'group:{group["id"]}']),
        ]
        pristine = copy.deepcopy(self.inventory)
        for change, expected in changes:
            self.inventory = copy.deepcopy(pristine)
            sources = {row['path']: row for row in self.inventory['sources']}
            rust = next(row for row in self.inventory['sources'] if row['path'] == rust['path'])
            lean = next(row for row in self.inventory['sources'] if row['path'] == lean['path'])
            constructor = self.inventory['enums'][0]['members'][tag]
            capacity, boundary, group = (self.inventory['capacities'][0], self.inventory['boundaries'][0],
                                         self.inventory['groups'][0])
            change()
            with self.subTest(expected=expected):
                order = [f'{kind}:{row["id"]}' for kind, section in coverage.ROW_SECTIONS for row in self.data[section]]
                self.assertEqual(coverage.stale_rows(self.data, self.inventory), sorted(expected, key=order.index))
                with self.assertRaisesRegex(ValueError, 'surface changed; review VM29 coverage rows'):
                    coverage.check(coverage.ROOT, self.data, self.inventory)

    def test_rebind_binds_only_named_stale_rows(self):
        self.inventory['boundaries'][0]['request'] = 'changed'
        self.inventory['groups'][0]['obligation'] = 'changed'
        first, second = f'boundary:{self.inventory["boundaries"][0]["id"]}', f'group:{self.inventory["groups"][0]["id"]}'
        for rows, message in ((['group:missing'], 'not a VM29 coverage row'),
                              ([f'group:{self.inventory["groups"][1]["id"]}'], 'already bound'),
                              ([first, 'boundary:missing'], 'not a VM29 coverage row')):
            data = copy.deepcopy(self.data)
            with self.subTest(rows=rows), self.assertRaisesRegex(ValueError, message):
                coverage.bind_rows(data, self.inventory, rows)
            self.assertEqual(data, self.data)
        coverage.bind_rows(self.data, self.inventory, [first])
        self.assertEqual(coverage.stale_rows(self.data, self.inventory), [second])
        coverage.bind_rows(self.data, self.inventory, [second])
        self.assertEqual(coverage.stale_rows(self.data, self.inventory), [])

    def test_the_rebind_command_rewrites_only_the_named_row_canonically(self):
        import tempfile
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.inventory['groups'][0]['obligation'] = 'changed'
            row = f'group:{self.inventory["groups"][0]["id"]}'
            for name in (coverage.INVENTORY, coverage.COVERAGE):
                (root / name).parent.mkdir(parents=True)
            write_json(root, coverage.INVENTORY, self.inventory)
            write_json(root, coverage.COVERAGE, self.data)
            with patch.object(coverage, 'ROOT', root), patch.object(coverage, 'check', return_value={}):
                self.assertEqual(coverage.main(['--rebind', 'group:missing']), 1)
                self.assertEqual(read_json(root, coverage.COVERAGE), self.data)
                self.assertEqual(coverage.main(['--rebind', row]), 0)
            stored = read_json(root, coverage.COVERAGE)
            self.assertEqual(coverage.stale_rows(stored, self.inventory), [])
            changed = [key for key in self.data if stored[key] != self.data[key]]
            self.assertEqual(changed, ['groups'])
            self.assertEqual([a for a, b in zip(stored['groups'], self.data['groups']) if a != b],
                             [dict(self.data['groups'][0], surface_sha256=coverage.surface_bindings(self.inventory)[row])])
            read_bytes(root, coverage.COVERAGE)


if __name__ == '__main__':
    unittest.main()
