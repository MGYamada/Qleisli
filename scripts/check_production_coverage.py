#!/usr/bin/env python3
"""Check reviewed production routes and historical release binding, not soundness.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import sys
import textwrap
import tomllib
from lean_coverage import lean_code
from check_verification_inventory import INVENTORY, test_names
from coverage_claims import check_claims
from current_metadata import COVERAGE, read_json, write_json

ROOT = Path(__file__).resolve().parents[1]
GATES = {'S05-C1', 'S05-C2', 'S05-C3', 'S05-C4', 'S05-C5'}
CUTOVER = {'MIG-1', 'MIG-2', 'MIG-3', 'MIG-4', 'MIG-5'}
PUBLICATION = 'tests/fixtures/releases/v0.2.9/publication.json'
PUBLISHED_COMMIT = 'a77e68f4d3942cd75cb4c4710350aab9a99f8c8b'
CONTRACT_PROOF = {
    'proof_scope': (
        'NativeContext.run_contract_binding connects the explicit edition/product/scope decision to '
        'ExecutionView.Native.contract_binding and its selected original/compare gate in QLV3. '
        'CheckedContract and CheckedCaller bind typed requests, both retained roots and caller caches to exact QDV1 comparisons. '
        'Protocol.NativeContract.check_acceptance binds original QLV1 body/request bytes, decoded '
        'artifact and request, and continuous checking states. Qleisli.NativeContract.check_root_meaning '
        'and check_sound establish RootMeaning for all request kinds. For leaf requests, leaf_meaning '
        'establishes original-body instrument meaning for the bounded closed unitary fragment, exact '
        'requested matrix/signature/ordered ports, and an actual verification of the output port; '
        'leaf_reference_laws extends both whole-space inverse laws to any finite reference. '
        'For pure-leaf requests, pure_leaf_meaning binds the original body, dependency graph, '
        'separate exact domain/codomain, ordered ports, requested matrix and exact Gram identity; '
        'pure_leaf_reference preserves inner products with arbitrary joint reference amplitudes. '
        'PureLeaf.Postcondition.same_requested_operator composes two original pure-leaf checks '
        'on the same typed requested matrix, giving full exact equality of their reconstructed operators. '
        'The Rust replacement API binds the retained source view and the proposed output separately '
        'under the source decision’s explicit coefficient paradigm. '
        'VerificationRequest.contract_inclusion_binding connects both finite domains to the original '
        'contract comparison in execution and caller scopes. Rust rechecks unitary and pure leaves '
        'with their retained exact boundary, matrix and live execution graph. '
        'Ordinary and selected Raw adapters check actual emitted intervals against these requests; '
        'private original-body/source records grant neither an inverse API nor a source-preservation proof. '
        'For encoded requests, check_encoded_sound and encoded_meaning bind the original root BodyMeaning, '
        'exact Basis interface and Encoded equation; Wrapper.circuitMatrix_entries proves actual wrapper '
        'coefficients equal the original reconstructed matrix, including zero-width phase and axis order. '
        'encoded_reference extends the equation to every reference amplitude function. '
        'For control requests, ControlAcceptance binds decoded signature/axes to the reconstructed original '
        'action; control_meaning establishes original BodyMeaning, exact interface, unitarity and '
        'sector preservation. control_reference proves projector commutation for every joint amplitude '
        'and arbitrary reference. Finite project and supported selected Raw ctrl calls bind fresh native '
        'decisions to actual emitted call intervals and original ordered owner interfaces; general source '
        'preservation, unsupported hierarchy/operator cases and wider alias/resource obligations remain open. '
        'For instrument requests, instrument_meaning binds both original QIRF roots and dependency graphs, '
        'complete Kraus sums, untruncated dimensions and requested complete signature equality to exact '
        'unnormalized public outcome maps on every joint matrix and finite external reference. '
        'A private Rust paired handle retains original accepted artifacts, complete types and source identity. '
        'Both concrete observing adapters freshly check actual emitted intervals and retain private '
        'pair/call sidecars without changing whole-root request disclosure. Selected Raw replay checks '
        'the original implementation, input owner and ordered result before a fresh native equation; '
        'hierarchy and checker-free lowering refuse these calls. Full source preservation remains open.'
    ),
    'gaps': (
        'This separate protocol does not inherit NativeValidity.check_sound. General EffectSound/CPTP, source/compiler '
        'preservation, deployed-binary correspondence, Rust rematerialization, target/runtime preservation, '
        'clean-release and quantitative RS claims remain separate. These bridge theorems are not a new '
        'guarantee admission or S05 closure.'
    ),
}
ENGINEERING_PURE_PROOF = {
    'proof_scope': (
        'NativeContext.run_engineering_pure_binding connects the explicit edition/product/scope decision to '
        'CheckedEngineeringPure.run_binding, which retains the actual QLV3 execution packet, the original QLV1 '
        'body/request bytes, both freshly decoded graphs and the exact QDV1 comparison. '
        'Protocol.EngineeringPure.checkRetained_bound connects those decoded fields to one shared-work '
        'engineering computation. NativeEngineeringPureProtocol.run_meaning and run_reference_square '
        'bind both original pure bodies, their own independent exact matrix equations and Gram checks '
        'to the phase-sensitive Euclidean operator inequality on every finite joint reference input. '
        'The sufficient witness is a bounded exact R8 Frobenius-square comparison. Separate pure '
        'composition lemmas require their stated isometry and ordered-interface premises; the native '
        'request profile remains single-component-v1. The private Rust engineering report retains '
        'both original artifacts, request bytes and selected checker path, and grants no exact '
        'cross-body equation or accepted-program conversion, including at epsilon zero.'
    ),
    'gaps': (
        'This is an engineering check, not exact source correspondence, an inverse/control capability, '
        'cleanup evidence, an instrument bound, a target resource certificate or a constitutional '
        'guarantee admission. qirf-r8-pure-v1 names an IR profile, not a physical target. Source/compiler, '
        'decoder/walker, deployed-binary/native-compiler and runtime preservation remain separate. '
        'The selected checker path is not binary attestation. Native composition, instrument metrics, '
        'actual emitted-resource binding and separate sampling/algorithmic/numerical error claims '
        'remain open. This path does not inherit NativeValidity.check_sound or close S05-C1-C5, '
        'QS, PR, RS or EXACT obligations.'
    ),
}
ENGINEERING_INSTRUMENT_PROOF = {
    'proof_scope': (
        'NativeContext.run_engineering_instrument_binding connects the explicit edition/product/scope decision to '
        'CheckedEngineeringInstrument.run_binding and Native.engineeringInstrument_binding, which retain the actual '
        'QLV3 execution packet, original QLV1 body/request bytes, both freshly decoded graphs, full typed '
        'request and exact QDV1 comparison. Protocol.EngineeringInstrument.checkRetained_bound connects '
        'them to one continuous-work engineering check. NativeEngineeringInstrumentProtocol.run_meaning '
        'binds both original bodies/dependencies, exact Kraus completeness, untruncated dimensions, complete '
        'signature equality and ordered public-output projections to CompleteAdjointBound on every finite '
        'joint reference and every public-outcome observable family. The sufficient exact R8 Choi coefficient '
        'majorants retain all unnormalized hidden histories and residual coherences; no probability-only or '
        'postselected comparison is used. Separate internal mathematical lemmas derive complete adjoint '
        'contraction from full Kraus Gram equations, pure-to-instrument 2-delta bounds from literal pure '
        'gaps and both isometry equations, and additive feed-forward/ordered tensor bounds with explicit '
        'reference-axis regrouping. Their complete component Gram and interface premises remain explicit. '
        'The native profile remains single-component-v1. Private Rust reports retain both original artifacts, '
        'request bytes and selected checker path; epsilon zero grants no exact accepted-program conversion.'
    ),
    'gaps': (
        'This engineering instrument check grants no exact source correspondence, pure phase agreement, '
        'inverse/control capability, cleanup, target-resource certificate or constitutional guarantee. '
        'qirf-r8-instrument-v1 is an IR profile, not a hardware realization. Independent composition lemmas '
        'do not establish original source/QIRF feed-forward or tensor preservation, native composed '
        'certificate generation/consumption or actual emitted-resource binding. Source/compiler, decoder/walker, '
        'native-compiler/deployed-binary and runtime preservation remain separate; checker-path retention '
        'is not binary attestation. Sampling, algorithmic-resolution and numerical-runtime error categories '
        'are not claimed. Exact InstrumentContract acceptance remains separate and unchanged. This route '
        'does not inherit NativeValidity.check_sound or close S05-C1-C5, QS, PR, RS or EXACT obligations.'
    ),
}

ENGINEERING_PURE_TENSOR_PROOF = {
    'proof_scope': (
        'NativeContext.run_engineering_tensor_binding connects the explicit edition/product/scope decision to '
        'CheckedEngineeringPureTensor.run_binding, which retains the actual execution-only QLV3 packet, '
        'original parent body/request bytes and exact QDV1 comparison of the typed context and six '
        'freshly decoded graphs. Protocol.EngineeringPureTensor.checkRetained_bound connects these '
        'fields to one continuous-work core execution. NativeEngineeringPureTensor.check_meaning '
        'binds all six original bodies/dependencies, complete ordered type trees, exact matrix and '
        'Gram equations, both independently computed low-first parent tensors and canonical additive '
        'component budgets. NativeEngineeringPureTensorProtocol.run_meaning and run_reference_bound '
        'connect the actual native computation to the literal parent Euclidean operator bound for '
        'every finite external reference. The explicit total budget equals the checked sum; no '
        'whole-parent Frobenius inequality replaces composition. The private immutable Rust report '
        'retains all six artifacts, request and selected checker path, including at epsilon zero.'
    ),
    'gaps': (
        'Engineering-only ordered two-component tensor comparison; no exact cross-parent Meaning, '
        'accepted-program conversion, inverse/control access, cleanup, instrument bound, actual '
        'emitted-target/resource certificate or constitutional admission. Recursive/sequential/control '
        'and instrument native composition, source/compiler and emitted-target preservation, '
        'decoder/walker, native-compiler/deployed-binary and runtime correspondence remain separate. '
        'The IR target profile is not hardware and checker-path retention is not binary attestation. '
        'Sampling/algorithmic-resolution/numerical-runtime error categories remain unclaimed. This '
        'route does not inherit NativeValidity.check_sound or close S05-C1-C5, QS, PR, RS or EXACT.'
    ),
}


ENGINEERING_OPENQASM_PROOF = {'proof_scope': 'NativeContext.run_engineering_target_binding connects the explicit edition/product/scope decision to '
                'CheckedEngineeringOpenQasm.run_binding, which retains the actual execution-only QLV3 packet, '
                'original target body/request bytes and exact QDV1 comparison of the full typed context, '
                'literal target bytes, independently decoded ordered word, generated actual graph and '
                'freshly decoded ideal graph. Protocol.EngineeringOpenQasm.checkRetained_bound connects the '
                'original ideal read and target core to one continuous-work computation. '
                'Target.CanonicalOpenQasm.decode_original binds the literal target bytes; the independent '
                'Semantics.CanonicalTerminalQasm mapping retains and explicitly consumes the zero-width Unit '
                'owner. CanonicalOpenQasmGates.gate_matrix and gate_meaning bind all eight literal complex '
                'gate matrices before observation. NativeEngineeringOpenQasm.check_meaning and '
                'NativeEngineeringOpenQasmProtocol.run_meaning/run_complete_adjoint_bound bind both actual '
                'original bodies/dependencies, exact Kraus completeness, full Unit -> classical Bit '
                'signatures and ordered public outcomes to CompleteAdjointBound on every finite reference '
                "and observable at the caller's literal epsilon. NativeEngineeringOpenQasmProtocol.run_literal_gate_limits "
                'binds the version 2 gate and T/TDG bounds to the same original target bytes and decoded word. '
                'The immutable private Rust report retains '
                'original target, ideal, request and selected checker path without an accepted-program '
                'conversion, including at epsilon zero.',
 'gaps': 'Engineering-only canonical closed one-qubit target profile; the declared standard-gate '
         'mathematical meaning is an explicit specification assumption. The checked claims cover the target-bound '
         'complete-adjoint relation and the version 2 closed literal gate profile. Source/export preservation, '
         'exact source correspondence, general OpenQASM, hardware, coherent control/inverse, cleanup, broader resource '
         'claims and constitutional admission remain open. Composition and synthesis resource certificates, '
         'source/compiler/export correctness, '
         'decoder/walker/native-compiler/deployed-binary/runtime correspondence remain separate. '
         'Checker-path retention is not binary attestation. Sampling, algorithmic-resolution and '
         'numerical-runtime errors are not claimed. This route does not inherit NativeValidity.check_sound '
         'or close S05-C1-C5, QS, PR, RS or EXACT obligations.'}


FINITE_CARRIER_PROOF = {
    'proof_scope': (
        'NativeContext.run_carrier_binding connects the actual execution-only QLV3 dispatcher to '
        'CheckedCarrier.run_binding and its exact QDV1 graph/interface/logical-matrix comparison. '
        'Protocol.Carrier.check_binding retains the original body/request bytes, freshly decoded '
        'artifact/order, original source declaration checks and one continuous-work core check. '
        'Qirf.Carrier.check_postcondition binds the full ordered typed interface, independently read '
        'input/output code matrices, logical Gram computation, actual pure body reconstruction and '
        'literal physical * inputCode = outputCode * logical equation. CheckedCarrier.Binding.root_safe '
        'derives independent ownership/classical scope for this actual root through the shared '
        'checkRootWithSources result; this does not extend the human-admitted ordinary QLV1 ledger scope. '
        'The explicit Rust source adapter uses the common judgment/Builder, caller-supplied independent '
        'logical matrix and retained-step replay against the same native-compared decoded root.'
    ),
    'gaps': (
        'Check-only carrier equation, not ordinary nominal runtime or original AST-to-step/source-function '
        'preservation. CheckedSourceCarrier.source_meaning_verified always returns false. Descriptors, '
        'source proposals and read-only views grant no native decision themselves; sealed carrier handles '
        'have no Raw/AcceptedProgram conversion or runtime/inverse/control capability. Match/qmatch, '
        'decoder/walker/native-compiler/deployed-binary/runtime preservation, cleanup, target/resource '
        'certification and broader QS/PR/RS/EXACT discharge remain separate; no new guarantee admission '
        'or S05 closure follows. Fresh full proof replay remains an independent required check.'
    ),
}


ORDINARY_RESULT_PROOF = {
    'proof_scope': 'NativeContext.run_typed_ordinary_binding connects the execution-only dispatcher to CheckedOrdinaryRoot.run_binding and exact QDV comparison. Protocol.OrdinaryRoot.check_binding retains original packet bytes, fresh artifact/request reads and the actual OrdinaryFamily check. Original signature reads bind every ordered parameter/result type and the complete source byte envelope. OrdinaryDomain.complete and Checked.every_canonical_input cover the independent canonical code; supplied rows must equal that entire domain. Each Row retains actual input storage, complete original reconstruction and independent RepresentsAll for every hidden output history. Checked.original_safe derives original Raw ownership/classical scope without enlarging either admitted guarantee.',
    'gaps': 'No source-pattern/body/AST preservation, generic selected/dependency integration, quantum nominal interfaces, full qmatch, nominal finite-table consumers, external schema, decoder/walker/native compiler/deployed binary/runtime/target preservation, inverse/control access, cleanup/resource certification, new guarantee or broader QS/PR/RS/EXACT/S05 discharge. Nongeneric selected ordinary roots reuse the existing native result judgment; their Rust producer is not a preservation proof. Existing closed-only simulation rejects nonclosed roots including zero-width source parameters. Untyped recheck and portable export refuse; no independent algorithm specification is inferred.',
}


RUNTIME_RESULT_PROOF = {
    'proof_scope': 'NativeContext.run_typed_runtime_binding connects the execution-only dispatcher to CheckedRuntimeRoot.run_binding and exact retained-object QDV comparison. Protocol.RuntimeRoot.check_binding binds original packet/request reads to RuntimeFamily.check. Its Checked.original_safe reuses the original Raw root gate; complete signature shapes, nominal origins and public effects remain bound. Checked.every_canonical_input and Row.every_hidden_history retain all independent ordinary inputs and exact reconstructed histories. CodeSpace checks actual per-history code equations and complete Gram equality; Checked.unitary_logical_dimensions proves the logical dimension condition. These are exact computation witnesses, not a new human-admitted guarantee.',
    'gaps': 'No original source-body/AST preservation, complex-denotation correspondence, numerical-runtime/native compiler/deployed-binary/target preservation, external schema, arbitrary algorithm specification, inverse/control capability, cleanup/resource certification or broader QS/PR/RS/EXACT/S05 discharge. Nongeneric mixed source interfaces use the same untrusted emitter and actual native graph/request comparison. Selected Basis/Nat roots retain original header tokens and complete actuals. Ordinary Basis/Nat dependencies reuse original static plans and bounded nominal closure, with separate provider preparation. Operation-formal closure, nominal coherent-table/Meaning and wider qmatch integration remain pending. Current canonical proof maintenance, full replay, CI and review remain separately required.',
}


QMATCH_PROOF = {
    'proof_scope': 'NativeContext.run_qmatch_binding retains the actual execution-only QLV3 subject and exact QDV comparison. Protocol.Qmatch.check_binding binds original packet/artifact/request bytes and one successful ContextSector check. SourceTrace retains every original supported primitive call and selection in evaluation order, original callee-token/qmatch-keyword coordinates, lexical scope and complete source owner return. RawTrace binds all literal Raw intervals, exhaustive ordered operation coverage, complete actual owner frames including held/zero-width owners, original parameter/result order and outer public effects. ContextSector connects every selection to the same dependent RawTrace site and fresh original graph. Shared SelectionCore retains original header/operand/arm queries, canonical labels, actual evidence-entry inputs/dependency snapshots and separate main/U/CU sector equations for every selection. Cancellation cannot substitute for local equations. PrimitiveAction checks literal h/global_phase_eighth and supported exact phase instructions. PhaseApplication binds original closed Nat parses, helper/name lookup, every ordinary intermediate and unused initializer; retained checked alias values preserve their earlier lexical meaning. No generic caller actuals or unchecked producer parameter values are inferred. PrimitiveAction retains exact source role types and selected/returned widths through the common PureInterval implementation. PureInterval retains fresh whole-root and literal-body checks with global history and exact local role return; prepared root reuse is indexed by the same actual program/dependencies. FiniteRestriction checked theorems relate the actual step/accumulator/circuit computation to restricted sectors; Raw/QIRF bindings retain the original bodies. CheckedQmatch.Binding.root_safe derives original Raw ownership/classical scope through the shared gate without enlarging the human-admitted ledger scope. Rust view walkers retain the same graph, circuit/matrix caches, every event position and typed selection interface, original function, literal interval and arm indices before a fresh component decision.',
    'gaps': 'Bounded original source context with named-arm selections, direct h/global_phase_eighth/phase calls and closed body-local static Nat aliases. Generic caller-actual binding remains pending. The untrusted compiler adapter submits actual complete call fragments with all quantum parameters, flat quantum-owner results, multiple selections and original source return order and separately checks the whole runtime root; the component handle has no raw conversion. Nominal targets use physical arm proposals bound to original full types and actual code/body/control equations by the same native gate. General expression/call frames, ordinary/observing calls, mixed ordinary/quantum parameters, constructed/static/generic arms and the complete twelve-bit/64-label source profile remain pending. Original named-arm body lowering is not replayed by this context check. No general original source-body lowering, decoder/walker/native compiler/deployed binary/runtime/target preservation theorem, inverse/control grant, cleanup/resource certification, new guarantee admission or broader QS/PR/RS/EXACT/S05 discharge. Headers/names and valid output Raw alone do not prove source-function preservation. Fresh compiled native checks, full canonical proof maintenance and current-head CI remain separately required.',
}


QMATCH_V5_PROOF = {
    'proof_scope': (
        'NativeContext.run_qmatch_v5_binding connects the execution-only mode to the original v5 packet '
        'and the exact QDV comparison. CheckedQmatchV5.check_binding binds the actual source-context '
        'read and description to the complete compared execution view. Original.covers and '
        'Original.root_safe retain the original duty queue and fresh Raw root in the bounded checker. '
        'RuntimePureBody.readInlineArm checks the written arm and its actual Raw body in the original '
        'target frame. RuntimePureBody.selectionNode compares both arm forms against the exact controlled '
        'action and caller Raw sector. RuntimeExclusiveAction binds the written access to its Raw '
        'extraction, independently checked inner call and reassembly. A written ctrl must preserve its '
        'sectors in that exact inner call. The checked extraction and reassembly each preserve the '
        'ordered live wire frame, wire issuance history and live wire count. '
        'RuntimeStaticFold.readPartition checks the original ordered '
        'iterations against the complete contiguous Raw interval, including both routes for an indexed '
        'access. Its owner frames retain the carried '
        'registers and spectators, including zero-width owners. Named and transformed call evidence '
        'retains the actual source read from that occurrence; each literal interval is checked. '
        'The sourceScope field requires checked selections, a basis event, a discharged application, '
        'or an explicitly requested access scope. Access scope requires an original wrapped access '
        'in the checked root, call or branch steps and complete duty coverage of that invocation. '
        'The access tag forms part of the compared QDV; unrelated roots retain their pending duties. '
        'Rust retains the compared runtime request and uses it for recheck. '
        'Active named v5 expansion can defer a missing nongeneric mixed ctrl receipt until '
        'the enclosing source comparison. '
        'After v5 acceptance Rust can reuse the retained module and callee offset for the same '
        'active nongeneric mixed ctrl obligation in the dormant pass.'),
    'gaps': (
        'The bounded v5 route does not establish complete original source or numerical runtime '
        'preservation, full twelve-bit/64-label validation, external schemas, broader QS/PR/RS/EXACT '
        'or S05 discharge, or release readiness. The full original nested provider body proof and '
        'remaining source language coverage are separate.'),
}


ENGINEERING_OPENQASM_GATE_PROOF = {
    'proof_scope': (
        'NativeContext.run_engineering_gate_binding binds the successful execution-scope result and '
        'literal resource payload to the exact original request and independently reconstructed QDV1. '
        'EngineeringOpenQasmGate.checkRetained_bound gives the actual parser and checker work chain. '
        'NativeEngineeringOpenQasmGate.sequential_literal_action and sequential_reference_bound '
        'bind the complete decoded word to the ordered checked slices and their additive bound. '
        'controlled_literal_action and controlled_reference_bound connect the literal phase-sensitive '
        'gate word, original ideal and checked literal counts for every finite reference.'
    ),
    'gaps': (
        'This route establishes engineering operator-distance and literal gate/resource bounds '
        'for the named gate profile. General OpenQASM execution, compiler/export preservation, '
        'hardware scheduling, binary attestation, source inverse and control access, exact cleanup, '
        'exact PR and target RS require separate evidence. No new guarantee or S05-C1-C5 discharge.'
    ),
}


def path_rule(classification, boundaries, modes, sources, tests):
    return dict(classification=classification, boundaries=boundaries.split(),
                native_modes=modes.split(),
                source_bindings=[dict(path=path, markers=markers) for path, markers in sources],
                tests=[dict(path=path, test=name) for path, name in tests])


# Reviewed declarations/dispatch markers, not a proof of the code they describe.
# Every inventory boundary and every NativeContext.Mode must have an explicit rule.
PATHS = {
    'runtime-result-proposal': path_rule('untrusted-proposal', 'runtime-result', '', [
        ('src/interchange/runtime_root.rs', ['pub enum Atom', 'pub enum Storage', 'pub struct Request',
            'pub fn encode(', 'pub fn decode(', '"finite-runtime-root-v2"']),
    ], [('src/interchange/native/runtime_root/tests.rs', 'runtime_request_is_versioned_bounded_metadata_without_an_acceptance_handle')]),
    'runtime-result-check': path_rule('native-acceptance', 'runtime-result', '--runtime-root-check', [
        ('src/interchange/native/runtime_root.rs', ['pub fn check_runtime_root(', 'decode_subject_with_runtime(',
            'runtime_root::complete_bound(', 'prepared.graph(),', 'subject.artifact(),',
            '.expect("original runtime request")', '"--runtime-root-check"', 'prepared.bind(native)?']),
        ('src/interchange/execution_view/finite/runtime_root.rs', ['graph.write(&mut writer)?',
            'write_subject_fields(&mut writer, artifact_bytes, request_bytes)?',
            'graph.write_source_evidence_dag(&mut writer)?',
            'view.list(&request.parameters,', 'view.list(&request.input_storage,', 'view.effect(request.public_effect)?']),
        ('src/frontend/compile/lower/runtime.rs', ['fn type_tree(', 'fn storage(', 'fn inputs(',
            'values: values.to_vec()', 'registers: lower.raw.registers.clone()',
            'ordinary::proposed_rows(&ordinary)?', 'check_runtime_root(proposal.artifact(), &request.encode()?)?']),
        ('src/frontend/compile/lower/mod.rs', ['runtime::inputs(&mut lower, *key, &args)?',
            'runtime::accept(\n                &mut lower,\n                key,\n                &params,\n'
            '                inputs,\n                &result,\n                &raw,\n'
            '                qmatch.as_deref(),']),
        ('src/frontend/compile/selected.rs', ['pub struct SelectedRuntimeProgram',
            'prepare_borrowed_originals(originals, SourceLimits::selected())?', 'source: selected.clone()',
            'check::ObligationKind::Provider { provider, .. } => pending.push(provider)']),
        ('src/frontend/compile/instances/runtime_basis.rs', ['fn runtime_basis(',
            'self.source_environment(environment, module, value.span)?',
            'check::close_type_budgeted(', 'types::typed_basis_capacity(']),
        ('src/frontend/specialize.rs', ['pub fn instantiate_runtime_with_types(', 'pub fn compile_runtime_with_kernel(']),
        ('lean-kernel/Protocol/RuntimeRoot.lean', ['Qirf.RuntimeFamily.check artifact order request', 'theorem check_binding ']),
        ('lean-kernel/Protocol/ExecutionView/CheckedRuntimeRoot.lean', [
            'compareSourceEvidence checked.body checked.requestBytes checked.artifact.sources supplied expected',
            'SourceEvidence.subjectFields checked.body checked.requestBytes',
            'FiniteView.sourceEvidenceDag checked.artifact',
            '.inspection | .caller => throw .packet', 'theorem Binding.root_safe ', 'theorem run_binding ']),
        ('lean-kernel/Protocol/ExecutionView/Gate.lean', [
            'def compareSourceEvidence', 'if supplied.data == expected.data then pure ()',
            'SourceEvidence.snapshotDigest sources']),
        ('lean-kernel/Protocol/SourceEvidence.lean', [
            'RequestDigest.sha256 artifact', 'RequestDigest.sha256 request']),
        ('lean-kernel/Protocol/ExecutionView/Graph.lean', [
            'def sourceEvidenceDag', 'Qirf.nodes artifact', 'entry.sources.map Value.natural']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeFamily.lean', ['SourceTypes.StaticRuntimeSignature.read',
            'TypedSourceRoot.read artifact order',
            'request.inputRows = OrdinaryDomain.assignments domain', 'theorem Checked.original_safe ',
            'theorem Checked.unitary_logical_dimensions ', 'theorem Checked.every_canonical_input ',
            'theorem Row.every_hidden_history ']),
    ], [('tests/selected_runtime_execution.rs', 'source_keeps_mixed_inputs_nominal_quantum_types_and_original_input_order'),
        ('tests/selected_runtime_execution.rs', 'selected_mixed_runtime_binds_foreign_nominal_body_dependencies'),
        ('tests/selected_runtime_execution.rs', 'quantum_record_and_nested_runtime_tuples_keep_distinct_shapes'),
        ('tests/selected_runtime_execution.rs', 'nominal_quantum_products_split_join_without_erasing_basis_or_axis_order'),
        ('src/interchange/native/runtime_root/tests.rs', 'runtime_invalid_result_on_zero_probability_history_is_still_rejected'),
        ('src/interchange/native/runtime_root/tests.rs', 'runtime_physical_unitary_cannot_leak_a_nominal_code_into_padding'),
        ('src/interchange/native/runtime_root/tests.rs', 'runtime_actual_boundary_rejects_type_axis_domain_and_raw_owner_substitution'),
        ('src/interchange/native/runtime_root/tests.rs', 'runtime_public_observe_is_not_sharpened_and_hidden_observation_is_not_unitary'),
        ('src/interchange/native/runtime_root/tests.rs', 'runtime_quantum_interface_requires_an_explicit_public_effect_even_without_operations'),
        ('src/interchange/native/runtime_root/tests.rs', 'runtime_original_request_decoder_and_scope_cannot_be_bypassed_by_a_valid_view'),
        ('src/interchange/native/runtime_root/tests.rs', 'runtime_static_actuals_are_original_complete_and_freshly_retained'),
        ('tests/selected_runtime_execution.rs', 'selected_static_bases_and_naturals_keep_the_original_generic_interface'),
        ('tests/selected_runtime_execution.rs', 'selected_unused_static_nominal_actuals_retain_their_source_in_closed_execution'),
        ('tests/selected_runtime_execution.rs', 'selected_generic_dependencies_preserve_nominal_owners_and_distinct_formals'),
        ('tests/selected_runtime_execution.rs', 'ordinary_generic_calls_check_unused_nominal_actuals_and_closed_partial_widths'),
        ('tests/selected_runtime_execution.rs', 'generic_nominal_calls_preserve_the_callees_public_observe_effect'),
        ('tests/selected_runtime_execution.rs', 'ordinary_generic_forwarding_does_not_grant_nominal_control'),
        ('tests/selected_runtime_execution.rs', 'selected_builtin_qmatch_keeps_the_runtime_root_for_register_primitives'),
        ('tests/selected_runtime_execution.rs', 'selected_builtin_qmatch_keeps_the_runtime_root_for_exclusive_access'),
        ('tests/selected_runtime_execution.rs', 'selected_builtin_qmatch_keeps_the_runtime_root_for_static_continuations'),
        ('tests/selected_runtime_execution.rs', 'selected_qmatch_uses_the_common_original_source_and_named_arm_evidence'),
        ('tests/selected_runtime_execution.rs', 'selected_qmatch_keeps_public_arm_effects_and_checks_inactive_arms')]),
    'runtime-result-views': path_rule('checked-view', 'runtime-result', '', [
        ('src/interchange/native.rs', ['pub fn runtime_result(', 'self.runtime_result().is_some()', '"--runtime-root-check"']),
        ('src/frontend/compile/report.rs', ['pub fn entry_runtime_result_checked(']),
        ('src/bin/qleisli/check_report.rs', ['runtime_result_checked', 'program.runtime_result().is_some()']),
    ], [('src/interchange/native/runtime_root/tests.rs', 'runtime_full_request_is_retained_by_execution_clone_and_fresh_recheck'),
        ('src/interchange/native/runtime_root/tests.rs', 'runtime_stale_retained_type_storage_and_graph_cannot_borrow_original_bytes'),
        ('tests/selected_runtime_execution.rs', 'runtime_cli_reports_actual_scope_and_refuses_open_execution_and_untyped_export')]),
    'qmatch-proposal': path_rule('untrusted-proposal', 'qmatch-component', '', [
        ('src/interchange/qmatch/v5.rs', ['pub const PROFILE: &str = "finite-source-qmatch-context-v5";',
            'pub fn encode(&self) -> Result<Vec<u8>>', 'pub fn decode(bytes: &[u8]) -> Result<Self>',
            'request.bounded()?;', 'Ok(request)']),
        ('src/interchange/native/qmatch.rs', ['pub(crate) fn qmatch_context_view(',
            'qmatch_v5::complete_bound(prepared.graph(), &request, artifact, request_bytes)']),
        ('src/interchange/qmatch.rs', ['pub struct SourceSite', 'pub struct Arm', 'pub struct Request',
            'pub positions: Vec<Position>', 'finite-source-qmatch-context-v4',
            'pub fn encode(', 'pub fn decode(', 'pub(crate) fn proposal(', 'encoder.evidence(evidence)?', 'encoder.program(&arm.controlled)?', 'encoder.evidence_fields(']),
        ('src/frontend/compile/lower/quantum_match/nominal.rs', ['struct Frame', 'fn start(', 'fn finish(',
            'let raw = retained_raw(\n            lower,\n            &name.0,\n            span,\n'
            '            &self.inputs,\n            &self.classical_inputs,\n            self.start,\n'
            '            value,\n            declared_effect,\n        )?;',
            'operations: lower.raw.operations[start..].to_vec()', 'check_qmatch_source(&artifact, &request)',
            'lower.compiler.enum_label(module, label)?', 'arms::prepare(']),
        ('src/frontend/compile/lower/quantum_match/nominal/arms.rs', ['fn prepare(', 'ArmBody::Physical',
            'Access::Controlled', 'circuit::flatten(', 'operations::controlled(', 'retained_sources(']),
        ('src/frontend/compile/carriers.rs', ['fn carrier_description(', 'equivalent_by_budgeted(',
            'carrier_description_budgeted(', 'self.work = work;']),
        ('src/frontend/compile/lower/mod.rs', ['Frame::start(self, *key, &args)?',
            'self.finish_source_context(&value)?', 'frame.finish(self, value)?',
            'self.restore_caller(caller);', 'self.nominal_qmatch = caller.qmatch;']),
        ('src/frontend/compile/lower/recursive.rs', ['Frame::start(self, key, &values)?',
            'frame.check_recursive_body(', 'self.finish_source_context(&value)?',
            'self.restore_caller(saved.caller);']),
    ], [('src/interchange/qmatch/v5/tests.rs', 'body_cannot_masquerade_as_old_context_or_claim_an_effect_or_success'),
        ('src/interchange/qmatch/v5/tests.rs', 'unified_body_subject_variants_are_exact_and_old_profiles_refuse'),
        ('src/interchange/qmatch/tests.rs', 'proposed_success_labels_logical_matrices_roots_and_implementations_refuse'),
        ('src/interchange/qmatch/tests.rs', 'profile_format_version_and_required_fields_are_exact'),
        ('src/interchange/qmatch/tests.rs', 'all_event_positions_retain_postorder_without_inventing_arm_requests'),
        ('src/interchange/qmatch/tests.rs', 'every_context_position_field_is_unsigned_u32_and_has_no_extra_authority'),
        ('src/interchange/qmatch/tests.rs', 'event_positions_share_the_existing_request_allocation_budget'),
        ('tests/selected_runtime_execution.rs', 'selected_nominal_qmatch_binds_the_actual_complete_call'),
        ('tests/selected_runtime_execution.rs', 'selected_nominal_qmatch_keeps_structural_moves_and_suspended_callers'),
        ('tests/selected_runtime_execution.rs', 'selected_nominal_qmatch_retains_named_basis_preparation_and_hidden_observation'),
        ('tests/selected_runtime_execution.rs', 'selected_nominal_qmatch_uses_original_imports_and_public_arm_effects'),
        ('tests/selected_runtime_execution.rs', 'selected_qmatch_preserves_nominal_targets_and_original_phases'),
        ('tests/selected_runtime_execution.rs', 'selected_qmatch_nominal_target_keeps_two_empty_owner_identities'),
        ('tests/selected_runtime_execution.rs', 'selected_nominal_target_arms_keep_original_imports_and_public_effects'),
        ('src/interchange/qmatch/tests.rs', 'physical_arm_proposals_require_full_nominal_code_and_actual_control'),
        ('tests/selected_runtime_execution.rs', 'selected_qmatch_retains_extra_zero_width_owners_and_original_result_order')]),
    'qmatch-check': path_rule('native-acceptance', 'qmatch-component', '--qmatch-source-check', [
        ('src/interchange/native/qmatch.rs', ['pub fn check_qmatch_source(', 'qmatch::complete(prepared.graph(), &request)?',
            '"--qmatch-source-check"', 'prepared.bind(native)?']),
        ('src/interchange/execution_view/finite/qmatch.rs', ['graph.write(&mut writer)?',
            'carrier::interface(w, &site.attached)?', 'carrier::interface(w, &site.required)?',
            'writer.sized(5, 5)?', 'view.record("source-function",',
            'view.list(&request.positions, |w, position| {\n        w.record("source-interval",',
            'view.list(&request.sites,', 'w.n(site.position.offset as usize)?;',
            'w.n(site.position.start as usize)?;', 'w.n(site.position.count as usize)', 'w.list(&site.arms,']),
        ('src/interchange/mod.rs', ['graph_from_roots(programs, entries, &roots, version)?',
            'roots.push(programs.len() + evidence)', 'roots.push(controlled)',
            'ordinary.is_none() && qmatch.is_none() && used.len() != snapshot.len()']),
        ('lean-kernel/Protocol/Qmatch.lean', ['Protocol.Qirf.readAll body', 'Qirf.ContextSector.check artifact order',
            'let result ← Qirf.ContextSector.check artifact order request.source.moduleName request.source.functionName\n    request.positions request.sites',
            'finite-source-qmatch-context-v4',
            'exactWork (Exact.charge (8*(positions.size+1)))',
            'theorem check_binding ']),
        ('lean-kernel/QleisliKernel/Qirf/SourceSector.lean', ['def readRowsWithSignature ', 'def readEntry ']),
        ('lean-kernel/QleisliKernel/Qirf/ContextSector.lean', ['def readHeaders ', 'def prepare ', 'def readLocal ',
            'theorem Checked.originalRoot ', 'theorem Checked.publicEffect ', 'theorem Checked.allOriginalEvents ',
            'let catalogue ← GenericCatalogue.read sources\n  let _ ← SourcePendingMeaning.read catalogue\n'
            '  let signature ← QuantumSignature.readWithArguments sources owner name {} .external (some catalogue)',
            'let body ← SourceTrace.readWithSignature signature\n  return body.checked',
            'let source ← SourceTypes.NaturalAffine.witness (readSource artifact.sources owner name)\n'
            '  guard (source.val.result.events.all fun event => match event with | .named _ | .operation _ => false | _ => true) .request',
            'Validity.checkRootFromRoots artifact order (rows headers) (roots headers)',
            'let (context,budget) ← budget.run <| SourceTypes.NaturalAffine.witness\n    (RawTrace.check headers.source.val root.val.dependencies root.val.program positions)\n  return ⟨root,context,budget⟩',
            'let selected ← collect body.context.val.sites',
            'if position : header.request.position = bound.position then',
            'SelectionCore.check header body.root.val (SelectionContract.rootFresh body.root)']),
        ('lean-kernel/QleisliKernel/Qirf/SelectionCore.lean', ['def readHeader ', 'def prepare ', 'def finish ',
            'SourceArm.readAll artifact table.val.arms request.programs',
            'let (entries,budget) ← budget.run <| SourceTypes.NaturalAffine.witness (header.bindings.val.mapM fun binding =>\n        SourceSector.readEntry artifact root.receipts binding fresh)',
            'let logical ← SourceTypes.NaturalAffine.witness (NominalSector.checkLogicals']),
        ('lean-kernel/QleisliKernel/Qirf/SourceSequence.lean', ['def check ', 'def covers ',
            'theorem tokenOf_original ', 'theorem Checked.completeOperations ',
            'theorem Checked.allOriginalOccurrences ', 'Raw.OwnerFlow.check']),
        ('lean-kernel/QleisliKernel/SourceTypes/SourceTrace.lean', ['def read ',
            'theorem Checked.allOriginalQmatches ', 'theorem Checked.allOriginalCalls ',
            'theorem Checked.completeOwnerReturn ', 'theorem PrimitiveEvent.originalTokens ']),
        ('lean-kernel/QleisliKernel/Qirf/RawTrace.lean', ['def check ',
            'exactWork (Exact.charge (headerWork source program positions))',
            'QleisliKernel.Raw.OwnerBoundaries.check', 'Raw.OwnerFlow.check',
            'if complete : Qirf.SourceSequence.covers program.operations.length positions = true then',
            'theorem Checked.everyOriginalEvent ', 'theorem Checked.completeOperations ']),
        ('lean-kernel/QleisliKernel/Qirf/PrimitiveAction.lean', ['def checkWith ',
            'if inputWidth : interval.selected.map (·.bits) = [layout.val.bits] then',
            'if outputWidth : interval.returned.map (·.bits) = [layout.val.bits] then',
            'if instruction : interval.slice.operations = [operation kind input output] then',
            'theorem Checked.originalInstruction ']),
        ('lean-kernel/QleisliKernel/Qirf/PureInterval.lean', ['def check ', 'Raw.Observation.verify dependencies program',
            'let whole ← SourceTypes.NaturalAffine.witness',
            'retainedFrame : spectators before.val inputs = spectators after.val outputs', 'theorem Checked.boundaryHistory',
            'theorem Checked.toMany_toOriginal ', 'theorem Many.Checked.toOriginal_toMany ']),
        ('lean-kernel/QleisliKernel/SourceTypes/QuantumBody.lean', ['def finish ', 'def read ',
            'complete : owners outcome.remaining = []', 'ownerReturn :', 'resultTypes :',
            'theorem Checked.sourceOwnerReturn ', 'theorem Checked.originalBody ']),
        ('lean-kernel/QleisliKernel/Semantics/RawOwnerFlow.lean', ['def take ', 'def step ',
            'def run ', 'def Returns ', 'program.operations.foldlM step initial',
            'returned program.outputs final']),
        ('lean-kernel/Protocol/ExecutionView/CheckedQmatch.lean', ['supplied.data == expected.data',
            '.array (checked.request.positions.map position)',
            '.inspection | .caller => throw .packet', 'theorem run_binding ', 'theorem Binding.root_safe ']),
    ], [('src/interchange/native/qmatch/tests.rs', 'actual_retained_graph_and_caches_match_both_independent_exact_phase_views'),
        ('src/interchange/qmatch/tests.rs', 'actual_retained_view_binds_all_positions_even_when_selection_requests_match'),
        ('src/interchange/native/qmatch/tests.rs', 'fresh_native_mode_checks_independent_views_and_all_original_substitutions'),
        ('src/interchange/native/qmatch/tests.rs', 'proposal_roots_do_not_relax_ordinary_reachability_or_hide_unrelated_nodes'),
        ('src/interchange/native/qmatch/tests.rs', 'full_source_frames_require_fresh_native_source_body_control_and_qdv_checks'),
        ('src/interchange/qmatch/tests.rs', 'physical_arm_proposals_require_full_nominal_code_and_actual_control'),
        ('tests/selected_runtime_execution.rs', 'selected_nominal_qmatch_checks_every_original_selection_in_order'),
        ('tests/selected_runtime_execution.rs', 'selected_qmatch_context_retains_the_exact_prefix_phase'),
        ('tests/selected_runtime_execution.rs', 'selected_qmatch_context_preserves_grouped_postorder_calls_and_zero_width_owners'),
        ('tests/selected_runtime_execution.rs', 'selected_qmatch_context_checks_builtin_pairs_with_a_nominal_spectator')]),
    'qmatch-v5-check': path_rule('native-acceptance', 'qmatch-component', '--qmatch-source-v5-check', [
        ('src/interchange/native/qmatch.rs', ['pub fn check_qmatch_source_v5(',
            'qmatch_v5::complete_bound(', 'subject.artifact()', '"--qmatch-source-v5-check"',
            'prepared.bind(native)?', 'RetainedRequest::Qmatch(Arc::new(request))']),
        ('src/interchange/native.rs', ['"qmatch recheck requires the complete retained request"',
            'super::execution_view::finite::qmatch_v5::complete_bound(', 'pub fn qmatch_source_checked(']),
        ('src/interchange/execution_view/finite/qmatch_v5.rs', ['graph.write(&mut writer)?',
            'request.view_profile()', 'write_subject_fields(&mut writer, artifact_bytes, request_bytes)?',
            'graph.write_source_evidence_dag(&mut writer)?',
            'source(&mut view, &request.source)?', 'runtime(&mut view, &request.runtime)?',
            'context(&mut view, &request.context)?']),
        ('src/interchange/qmatch/context.rs', ['pub struct InlineBody', 'pub inline_bodies: Vec<InlineBody>',
            'context.check_inline_anchors()?']),
        ('lean-kernel/Protocol/NativeContext.lean', ['| .qmatchSourceV5 => CheckedQmatchV5.run']),
        ('lean-kernel/Protocol/ExecutionView/CheckedQmatchV5.lean', ['Protocol.Qirf.readAll body',
            'Protocol.QmatchV5.readRequest requestBytes', 'RuntimeBodyOperations.prepare artifact.val.1',
            'let checked ← NaturalAffine.witness (RuntimeBodyOperations.read prepared.val\n          artifact.val.2 request.val.combinedRuntime afterPreparation)',
            '0 < checked.selections.count', 'checked.coverage.residual = []',
            'RuntimeSelectionSteps.readBasisResult checked.checked.result',
            'else if standaloneAccess then',
            'RuntimeSelectionSteps.readAccessResult checked.checked.result',
            'return .access noSelections (by with_reducible exact found ▸ access.property) (← readRootCoverage checked)',
            'RuntimeDutyInvocation.identify prepared.source.pending.queue (.root prepared.source.body)',
            'by with_reducible exact outcome ▸ scope.property', 'readForCheck_success',
            'private theorem readScope_remaining ',
            'compareSourceEvidence checked.body checked.requestBytes checked.artifact.sources supplied expected',
            'theorem check_binding ',
            'theorem Original.covers ', 'theorem Original.root_safe ', 'theorem run_binding ']),
        ('lean-kernel/Protocol/ExecutionView/QmatchV5.lean', [
            'if request.standaloneAccess then Protocol.QmatchV5.accessProfile else Protocol.QmatchV5.profile']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeSelectionSteps.lean', ['def readAccessResult ',
            '| .node _ (.exclusive ..) | .step _ (.routedNamed ..) => true',
            '| .child (.transform ..) _ _ => return false']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeDiscoveryData.lean', ['def ordinaryRows ',
            '| .matching event arms =>', 'arm.2.inferredEffect == .unitary && !arm.2.quantumUse',
            'event.labels.labels.sourceRows ++ children']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeBasisAction.lean', ['def readTable ',
            'rowsMatch input.val event.function.outputLayout event.function.rows table = true',
            '.pure (.liftBasis input.port.token output.token output.wires table)']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeComputedPredicate.lean',
            ['SourceRuntimeTrace.readComputedPredicateBody event',
             'SourceMeaningOrdinary.decode fields label',
             '.pure (.computeUseUncompute input.port.token output.token [] [auxiliary] table uses)']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeComputedUse.lean',
            ['SourceRuntimeTrace.readComputedSource event', 'emitted.val.matrix = prepared.action.matrix']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimePureBody.lean',
            ['RuntimeComputedUse.read prepared interval before',
             'RuntimeCertifiedComputed.read prepared interval before',
             'def readInlineArm ', 'RuntimeBodyQueries.foldMixedArms execution.queries position table',
             'guard (actual.logical == logical) .equation',
             'NominalSector.checkLogicals inputCode.val outputCode.val restriction.val.sectors']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeCertifiedComputed.lean',
            ['SourceRuntimeTrace.readComputedSource event',
             'Raw.clean dependencies bits bits 1 literal.table literal.useSteps literal.logicalSteps',
             'let action ← CodeSpace.readMap code.val code.val emitted.val']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeExclusiveAction.lean', [
            'RuntimeAccessPartition.readActiveEntry interval before.bindings (places access)',
            'RuntimeAccessPartition.readActiveExit opening.route returned.val',
            'RuntimeAccessPartition.readBranchExit opening.route projected returned.val',
            'access.written.arguments.zip selected', 'Sector.pureOps_bound _ _ pure',
            'RuntimeAccessInterval.checkFragmentSectors',
            'ControlEvidence access block start count opening.route.selected returned']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeBranchProjection.lean', [
            'PureInterval.ports branch.thenState tokens = some ports',
            'PureInterval.ports branch.elseState tokens = some ports',
            '(selected ++ moves.map (·.2.original.thenBinding.port)).Perm branch.interval.before.quantum.live']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimePureBody.lean', [
            'RuntimeBranchProjection.read actual.val opening.frame tokens ordinary',
            'RuntimeExclusiveAction.readBranchClose opening frame boundary.after event.consumed nested.ordinary']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeAccessPartition.lean', [
            'theorem checked_route_storage ', 'theorem ActiveEntry.storage ', 'theorem ActiveExit.storage ',
            'checked_route_storage opening.preamble.intervalRead opening.routes',
            'checked_route_storage closing.original closing.routes']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeStaticFold.lean', [
            'def readPartition ', 'positions.map (·.offset) = iterations.flatten.map',
            'occupiedFrom : (iterations.flatten.zip positions).mapM occupiedPosition = some occupied',
            'start := position.start-route, count := position.count+2*route',
            'coverage : Ordered parent.start occupied (parent.start+parent.count)',
            'def readBefore ', 'def readAfter ']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeDiscoveryTraversal.lean', [
            'RuntimeStaticFold.readPartition event iterations position slot.1',
            '.retained parent occurrence']),
        ('lean-kernel/Protocol/QmatchV5.lean', ['def usesSelection ',
            'def accessProfile := "finite-source-access-context-v5"',
            'if ← hasMeaningGroup 129 body then pure meaningProfile',
            'if claimed == accessProfile then accessProfile else basisProfile']),
        ('src/frontend/compile/dormant/controls.rs', ['self.check_dormant_controls_inner(None, false)',
            '!inactive && self.declarations[&owner].static_params.is_empty()',
            'if active_nongeneric && replay_mixed_control',
            '.contains(&(module.into(), callee.span.start))',
            'mixed Ctrl checks require independent replay of this original call']),
        ('src/frontend/compile/lower/mod.rs', ['let require_qmatch_v5 = require_qmatch_v5 || planned_meaning']),
        ('src/frontend/compile/lower/quantum_match/nominal.rs', [
            'for (owner, offset) in &context.retained_mixed_control_calls',
            '.insert((owner.clone(), *offset))']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeArmDutyCoverage.lean', ['def Report.hasStandaloneMeaning',
            'body.checked.receipts[entry.2.candidate.receiptIndex].request.origin.isStandaloneMeaning']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeFormalMeaningDuty.lean',
            ['RuntimeDutyInvocation.identifyChild pending.queue event parent prior',
             'readChildActual event slot child.call.application.original',
             'RuntimeOriginalMeaning.readRequestMatch source request']),
        ('lean-kernel/QleisliKernel/Qirf/RuntimeOriginalMeaning.lean',
            ['SourceMeaningAction.prepare artifact catalogue request.meaning held.requests',
             'graphKey request.meaning.graph = graphKey native.request.meaning.graph',
             'asserted.child.action = specification.val.action']),
        ('src/frontend/compile/lower/mod.rs', ['if lower.nominal_basis_used == Some(true) && (qmatch.is_none() || runtime_inputs.is_none())',
            'eval_typed_basis(module, basis, &env, &mut nominal)?',
            'let replay_mixed_control = self.uses_qmatch_v5()',
            'self.call_instance(&key, values, Some(site), instance, replay_mixed_control)?',
            '.retain_mixed_control_call(module, callee.span.start)',
            '.filter(|_| program.source_body_scope().is_some())',
            'quantum_match::nominal::retain_checked_calls(']),
    ], [('src/interchange/native/qmatch/tests.rs', 'v5_checks_the_original_context_and_refuses_a_divergent_view'),
        ('src/interchange/qmatch/v5/tests.rs', 'standalone_access_wire_scope_retains_its_explicit_view_tag'),
        ('src/interchange/qmatch/context.rs', 'inline_context_rejects_unused_duplicate_and_unordered_slots'),
        ('tests/selected_runtime_execution.rs', 'coherent_block_arms_use_the_original_native_gate'),
        ('tests/selected_runtime_execution.rs', 'coherent_block_arm_replays_excl_and_returns_the_original_binding'),
        ('tests/selected_runtime_execution.rs', 'coherent_static_arm_checks_exclusive_routes_and_inner_positions'),
        ('tests/selected_runtime_execution.rs', 'coherent_block_arms_bind_ctrl_to_the_original_ordered_ports'),
        ('tests/selected_runtime_execution.rs', 'mixed_access_requires_the_actual_original_body_and_marked_ports'),
        ('tests/selected_runtime_execution.rs', 'mixed_bit_access_rechecks_the_written_condition_and_restores_parked_owners'),
        ('tests/selected_runtime_execution.rs', 'declared_access_requires_the_original_role_and_raw_action'),
        ('tests/selected_runtime_execution.rs', 'specialized_declared_access_requires_the_original_basis_actual'),
        ('tests/selected_runtime_execution.rs', 'mixed_ctrl_dormant_check_requires_the_same_original_occurrence'),
        ('tests/selected_runtime_execution.rs', 'nested_mixed_ctrl_replays_the_original_module_and_call'),
        ('tests/selected_runtime_execution.rs', 'original_static_fold_binds_routed_control_occurrences_in_order'),
        ('tests/selected_runtime_execution.rs', 'project_coherent_block_arm_preserves_relative_phase'),
        ('tests/axis_routing_boundary.rs', 'original_register_fold_matches_each_raw_iteration'),
        ('src/frontend/compile/lower/quantum_match/nominal/tests.rs', 'original_general_nested_meaning_proposal'),
        ('tests/selected_runtime_execution.rs', 'selected_qmatch_checks_wide_interfaces_in_separate_sectors'),
        ('tests/selected_runtime_execution.rs', 'selected_qmatch_checks_nominal_basis_rows_and_rejects_padding_leaks'),
        ('tests/selected_runtime_execution.rs', 'standalone_basis_checks_the_original_nominal_output_and_scope'),
        ('tests/selected_runtime_execution.rs', 'protected_nominal_predicate_checks_the_original_body_and_literal_table'),
        ('tests/selected_runtime_execution.rs', 'certified_nominal_predicate_binds_both_original_actions'),
        ('tests/selected_runtime_execution.rs', 'certified_nominal_predicate_preserves_split_join_axes'),
        ('tests/selected_runtime_execution.rs', 'nominal_predicate_leaves_padding_between_product_rows'),
        ('tests/selected_runtime_execution.rs', 'project_checks_a_nominal_predicate_with_its_original_callee'),
        ('tests/selected_runtime_execution.rs', 'selected_arm_compares_the_original_nominal_meaning_to_the_applied_operator'),
        ('tests/selected_runtime_execution.rs', 'standalone_nominal_meaning_checks_the_actual_call_interval_and_scope'),
        ('tests/selected_runtime_execution.rs', 'nominal_meaning_checks_the_original_cycle_and_inverse_on_three_labels'),
        ('tests/selected_runtime_execution.rs', 'project_executes_the_checked_nominal_meaning_interval'),
        ('tests/selected_runtime_execution.rs', 'declared_rectangular_nominal_meaning_checks_used_and_unused_supplies'),
        ('tests/selected_runtime_execution.rs', 'composed_meaning_keeps_the_nominal_intermediate_reference'),
        ('tests/selected_runtime_execution.rs', 'tensor_meaning_checks_the_phase_on_the_original_nominal_product_axis'),
        ('tests/ordinary_nominal_execution.rs', 'project_checks_each_original_invocation_of_a_nominal_meaning'),
        ('tests/ordinary_nominal_execution.rs', 'project_runs_standalone_nominal_basis_with_the_original_body_scope'),
        ('tests/selected_runtime_execution.rs', 'selected_qif_and_qmatch_retain_their_original_selection_order')]),
    'qmatch-views': path_rule('checked-view', 'qmatch-component', '', [
        ('src/interchange/native/qmatch.rs', ['pub struct QmatchChecked', 'checked: Checked,', 'request: Arc<Request>',
            'pub fn request_bytes(', 'pub fn native(']),
    ], [('src/interchange/native/qmatch/tests.rs', 'component_retains_the_same_fresh_native_mode_and_original_request')]),
    'ordinary-result-proposal': path_rule('untrusted-proposal', 'ordinary-result', '', [
        ('src/interchange/ordinary_root.rs', ['pub enum Selection', 'pub enum Storage', 'pub struct Request',
            'pub fn encode(', 'pub fn decode(', '"finite-ordinary-root-v2"']),
    ], [('src/interchange/native/ordinary_root/tests.rs', 'strict_request_and_original_output_structure_cannot_be_erased')]),
    'ordinary-result-check': path_rule('native-acceptance', 'ordinary-result', '--ordinary-root-check', [
        ('src/interchange/native/ordinary_root.rs', ['pub fn check_ordinary_root(', 'decode_subject_with_types(',
            'ordinary_root::complete_bound(', 'subject.artifact()', '"--ordinary-root-check"',
            'prepared.bind(native)?', 'RetainedRequest::Ordinary(request)']),
        ('src/interchange/execution_view/finite/ordinary_root.rs', ['graph.write(&mut writer)?',
            'write_subject_fields(&mut writer, artifact_bytes, request_bytes)?',
            'graph.write_source_evidence_dag(&mut writer)?',
            'view.list(&request.parameters,', 'view.list(&request.input_storage, storage)?',
            'view.list(&request.input_rows,',
            'view.list(&request.basis, carrier::atom)?', 'storage(&mut view, &request.storage)?',
            'view.effect(request.public_effect)?']),
        ('src/frontend/compile/lower/ordinary.rs', ['carrier_description_budgeted(', 'storage(result)?',
            'Request {', 'check_ordinary_root(proposed.artifact(), &bytes)?', '.is_subset(&names)']),
        ('src/frontend/compile/lower/mod.rs', ['fn note_nominal(', 'nominal_modules: std::rc::Rc',
            'ordinary::has_nominal(&result.ty())', 'ordinary::accept(&mut lower, key, &params, input_storage, &result, &raw)']),
        ('src/frontend/compile/selected.rs', ['pub struct SelectedRuntimeProgram',
            'prepare_borrowed_originals(originals, SourceLimits::selected())?',
            'let uses = compiler.source.lexical[&key].resolved_uses();',
            'let program = named_instance(&mut compiler, selected, entry, &module, span)\n'
            '        .and_then(|instance| {\n'
            '            lower::lower_instance_function(\n'
            '                &mut compiler,\n'
            '                instance,\n'
            '                requires_operation_closure,\n'
            '                None,\n'
            '            )\n'
            '        })\n'
            '        .map_err(|error| explain_word_limit(&compiler, &closure, error))?;',
            'compiler.check_dormant_operations()?',
            'ClosedSubstitution::named_budgeted(', 'named_instance(&mut compiler, selected, entry,',
            'compiler.check_dormant_controls()?', 'source: selected.clone()', 'pub fn runtime_parameters(']),
        ('src/frontend/compile/selected.rs', ['selected_entry: Some(entry)',
            'prepare_dormant_dependencies(', 'prepare_evidence_dependencies(',
            'compiler.check_dormant_function_contracts()?', 'compiler.checked.insert(key, actual)']),
        ('src/frontend/compile/dormant.rs', ['fn check_dormant_function_contracts(',
            'self.instrument_contract_evidence(', 'self.function_contract_evidence(']),
        ('src/frontend/compile/mod.rs', ['compiler.check_dormant_function_contracts()?']),
        ('src/frontend/compile/lower/ordinary.rs', ['lower.compiler.selected_entry == Some(*key)']),
        ('src/frontend/compile/basis.rs', ['fn prepare_required_classical_table(',
            'self.prepare_selected_classical_tables(Some(&needed))',
            '.prepare_required_classical_table(key, self.module, callee.span)?']),
        ('src/frontend/compile/lower/mod.rs', ['.prepare_required_classical_table(key, module, function.span)?']),
        ('src/frontend/compile/lower/certified.rs', [
            'self.computed_predicate_instance(module, function, key, static_args)?',
            'self.computed_table(module, function, key, &source_reg.basis, instance)?']),
        ('src/frontend/compile/operations.rs', ['self.prepare_required_classical_table(fkey, &key_name.0, function.span)?']),
        ('src/frontend/compile/originals.rs', ['enum Originals', 'Selected(&\'a SourceCollection)',
            'ast: source.syntax()', 'source: source.text()']),
        ('src/frontend/specialize.rs', ['pub fn instantiate_ordinary_with_types(',
            'pub fn compile_ordinary_with_kernel(', 'super::compile::selected::compile(']),
        ('src/bin/qleisli/source_plan.rs', ['program.requires_typed_runtime_transport(&options.entry)?',
            'options.request.is_none()', 'options.provider.is_some()',
            'instantiation.compile_runtime_with_kernel(', 'compiled.runtime_parameters() != 0',
            'fn runtime_execute(', 'finite-ordinary-root-v2']),
        ('src/frontend/specialize/runtime_selection.rs', ['fn roots(', 'index.original_nodes()',
            'ExprKind::QuantumMatch(_)', 'ExprKind::Workspace(_)',
            'index.table.resolved_uses()', 'runtime |= roots.runtime.contains(&callee);',
            'computed |= roots.computed.contains(&callee);']),
        ('lean-kernel/Protocol/OrdinaryRoot.lean', ['def check ', 'Qirf.OrdinaryFamily.check artifact order request',
            'theorem check_binding ']),
        ('lean-kernel/QleisliKernel/Qirf/OrdinaryFamily.lean', ['TypedSourceRoot.read artifact order',
            'Raw.Instrument.reconstruct root.dependencies root.program assignment',
            'ids.result = root.program.classicalInputs',
            'outputs.result = root.program.classicalOutputs',
            'request.inputRows = OrdinaryDomain.assignments domain',
            'theorem Checked.every_canonical_input ', 'theorem Row.all_hidden_histories ',
            'theorem Checked.original_safe ']),
        ('lean-kernel/QleisliKernel/Qirf/TypedSourceRoot.lean', ['Validity.sourcesUsedWithSources artifact signatureRows',
            'SourceRuntimeTrace.read artifact.sources owner name arguments',
            'body.summary.staticRows', 'Validity.checkRootWithSources artifact order rows.val']),
        ('lean-kernel/QleisliKernel/OrdinaryDomain.lean', ['def assignments ', 'theorem complete ',
            'theorem assignment_codes ', 'theorem row_count ']),
        ('lean-kernel/QleisliKernel/SourceTypes/OrdinarySignature.lean', ['def selectionAllowed ',
            'theorem read_selection ', 'theorem Checked.byte_envelope ', 'theorem Checked.parameter_types ',
            'theorem Checked.result_type ']),
        ('tests/ordinary_inputs.lean', ['def main ', 'controls.length == 20 && failures.isEmpty']),
        ('.github/ci/native-comparisons.json', ['"tests/ordinary_inputs.lean"']),
        ('lean-kernel/Protocol/ExecutionView/CheckedOrdinaryRoot.lean', [
            'compareSourceEvidence checked.body checked.requestBytes checked.artifact.sources supplied expected',
            'FiniteView.sourceEvidenceDag checked.artifact',
            '.inspection | .caller => throw .packet', 'theorem run_binding ']),
    ], [('src/interchange/native/ordinary_root/tests.rs', 'actual_typed_result_graph_and_all_histories_reach_native_acceptance'),
        ('src/interchange/native/ordinary_root/tests.rs', 'stale_actual_metadata_and_wrong_scope_refuse_without_fallback'),
        ('tests/ordinary_nominal_execution.rs', 'actual_source_record_enum_and_match_keep_correlated_result_storage'),
        ('src/interchange/native/ordinary_root/tests.rs', 'complete_ordinary_inputs_are_retained_and_last_input_is_actually_checked'),
        ('src/interchange/native/ordinary_root/tests.rs', 'ordinary_input_subsets_permutations_padding_and_same_width_erasure_refuse'),
        ('tests/ordinary_nominal_execution.rs', 'general_ordinary_parameters_use_all_input_native_checks_and_actual_closed_callers'),
        ('tests/ordinary_nominal_execution.rs', 'foreign_nominal_outputs_and_intermediates_use_typed_native_execution'),
        ('tests/ordinary_nominal_execution.rs', 'ordinary_helper_body_binds_foreign_nominal_reexports'),
        ('tests/ordinary_nominal_execution.rs', 'hidden_observation_refuses_and_quantum_nominal_helpers_are_checked'),
        ('tests/selected_ordinary_execution.rs', 'selected_ordinary_uses_actual_public_nominal_types_and_classical_bodies'),
        ('tests/selected_ordinary_execution.rs', 'selected_ordinary_keeps_import_paths_and_every_nominal_input_row'),
        ('tests/selected_ordinary_execution.rs', 'selected_ordinary_preparation_preserves_visibility_bindings_and_unused_checks'),
        ('tests/selected_ordinary_execution.rs', 'selected_ordinary_checks_generic_actuals_and_refuses_quantum_interfaces_without_fallback'),
        ('tests/selected_ordinary_execution.rs', 'selected_ordinary_preserves_word_and_call_depth_capacity'),
        ('tests/selected_ordinary_execution.rs', 'selected_ordinary_cli_reports_actual_typed_scope_and_preserves_export_refusal'),
        ('tests/selected_ordinary_execution.rs', 'selected_ordinary_discharges_unused_function_equalities_in_both_effect_profiles'),
        ('tests/selected_ordinary_execution.rs', 'selected_ordinary_prepares_meanings_for_unused_refined_and_zero_repeat_operations'),
        ('tests/selected_ordinary_execution.rs', 'selected_main_uses_exported_eligibility_while_project_main_keeps_its_contract'),
        ('tests/selected_ordinary_execution.rs', 'selected_ordinary_prepares_only_tables_demanded_by_dormant_operations'),
        ('tests/selected_source_cli.rs', 'selected_qmatch_calls_preserve_interference_and_choose_original_runtime_lowering'),
        ('tests/selected_source_cli.rs', 'selected_workspace_checks_the_original_restoration_contract')]),
    'ordinary-result-views': path_rule('checked-view', 'ordinary-result', '', [
        ('src/interchange/native.rs', ['Ordinary(Arc<super::ordinary_root::Request>)',
            'pub fn ordinary_result(', 'pub fn portable_artifact(', 'self.ordinary_result().is_some()']),
        ('src/frontend/compile/report.rs', ['pub fn entry_ordinary_result_checked(']),
    ], [('src/interchange/native/ordinary_root/tests.rs', 'empty_record_cannot_be_replaced_by_an_equal_width_unit_or_tuple'),
        ('tests/ordinary_nominal_execution.rs', 'checked_cli_reports_actual_result_scope_and_refuses_incomplete_export_before_writing')]),
    'carrier-proposal': path_rule('untrusted-proposal', 'finite-carrier', '', [
        ('src/interchange/carrier.rs', ['pub struct Request', 'pub fn encode(', 'pub fn decode(']),
        ('src/frontend/specialize/basis_binding/carrier.rs', ['pub fn carrier_description(']),
    ], [('src/frontend/specialize/basis_binding/carrier.rs',
         'original_aliases_record_order_and_zero_width_nominals_are_retained')]),
    'carrier-check': path_rule('native-acceptance', 'finite-carrier', '--carrier-pure-check', [
        ('src/interchange/native/carrier.rs', ['pub fn check_carrier(', 'Prepared::with_carrier(',
            'carrier::complete(prepared.graph(), &request)?', '"--carrier-pure-check"', 'prepared.bind(native)?']),
        ('src/interchange/execution_view/finite/carrier.rs', ['writer.text("finite-carrier-pure-v1")?',
            'graph.write(&mut writer)?', 'interface(&mut view, &request.attached)?',
            'interface(&mut view, &request.required)?', 'view.matrix(&request.logical)?']),
        ('lean-kernel/Protocol/Carrier.lean', ['def check ', 'checkSources artifact.sources request',
            'Qirf.Carrier.check artifact order request.attached request.required request.logical', 'theorem check_binding ']),
        ('lean-kernel/QleisliKernel/Qirf/Carrier.lean', ['def sourceRoot ',
            'sourceRootFromRoots artifact order attached required [artifact.root]',
            'sourceRootWithRows artifact order attached required roots []',
            'def check ', 'guard (attached == required)', 'guard iso .notIsometric',
            'guard (actual == specified) .equation', 'theorem check_postcondition ', 'theorem sourceRoot_result ']),
        ('lean-kernel/Protocol/ExecutionView/CheckedCarrier.lean', ['def check ', 'supplied.data == expected.data',
            '.inspection | .caller => throw .packet', 'theorem check_binding ', 'theorem run_binding ', 'theorem Binding.root_safe ']),
    ], [('src/interchange/native/carrier/tests.rs', 'original_carrier_body_source_and_logical_phase_are_bound'),
        ('src/interchange/native/carrier/tests.rs', 'stale_carrier_view_and_wrong_invocation_scope_never_authorize_a_handle'),
        ('src/interchange/native/carrier/tests.rs', 'hidden_observation_never_obtains_a_pure_carrier_label'),
        ('src/interchange/native/carrier/tests.rs', 'nominal_rows_need_actual_carrier_references_without_synthetic_circuit_evidence')]),
    'source-carrier-check': path_rule('native-acceptance', 'finite-carrier', '--carrier-pure-check', [
        ('src/frontend/specialize/raw/carrier.rs', ['pub fn check_carrier(',
            'super::super::elaborate::carrier_preparation(self)?', '.check_carrier(proposal.payload(), request)',
            'preservation::validate_subject_with_meanings(', 'checked.raw()',
            'pub fn source_meaning_verified(&self) -> bool {\n        false']),
    ], [('src/frontend/specialize/raw/carrier/tests.rs', 'actual_enum_record_and_zero_width_source_bodies_use_typed_native_mode'),
        ('src/frontend/specialize/raw/carrier/tests.rs', 'exact_requested_phase_is_independent_of_the_actual_source_body'),
        ('src/frontend/specialize/raw/carrier/tests.rs', 'ordinary_preparation_still_refuses_nominal_execution'),
        ('src/frontend/specialize/raw/carrier/tests.rs', 'helper_only_source_module_is_explicitly_unsupported_before_native_submission')]),
    'carrier-views': path_rule('checked-view', 'finite-carrier', '', [
        ('src/interchange/native/carrier.rs', ['pub struct CarrierChecked', 'checked: Checked,', 'pub fn request_bytes(',
            'pub(crate) fn raw(']),
        ('src/frontend/specialize/raw/carrier.rs', ['pub struct CheckedSourceCarrier', 'source: ElaboratedProgram,',
            'checked: native::CarrierChecked,', 'pub fn source_meaning_verified(&self) -> bool {\n        false']),
    ], [('src/frontend/specialize/raw/carrier/tests.rs', 'public_observing_contract_and_ordinary_nominals_cannot_use_pure_carrier_route')]),
    'raw-proposal': path_rule('untrusted-proposal', 'raw qirf-native-v029', '', [
        ('src/interchange/native.rs', ['pub struct Proposal', 'pub fn from_raw(']),
    ], [('tests/native_acceptance.rs', 'native_handles_execute_bell_and_feedback_without_legacy_receipts')]),
    'finite-proposal': path_rule('untrusted-proposal', 'contract function finite-leaf', '', [
        ('src/contract/mod.rs', ['pub struct Circuit', 'pub struct Encoding', 'pub struct Contract']),
        ('src/contract/meaning.rs', ['pub fn permutation(', 'pub fn phase(', 'pub fn matrix(', 'pub fn target_ir(']),
        ('src/interchange/finite_leaf.rs', ['pub struct UnitaryBoundary']),
        ('src/interchange/pure_leaf.rs', ['pub struct PureBoundary']),
        ('src/interchange/finite_matrix.rs', ['pub use sparse::{decode, encode}']),
        ('src/interchange/finite_matrix/sparse.rs', ['pub fn encode(', 'pub fn decode(', 'fn read_entry(']),
    ], [('tests/semantic_contracts.rs', 'primitive_evidence_preserves_exact_phase')]),
    'ordinary-acceptance': path_rule('native-acceptance',
        'raw function qirf source foreign qirf-native-v028 qirf-native-v029', '--qirf-native', [
        ('src/interchange/native.rs', ['pub fn accept(', 'pub fn accept_with_provenance(',
            'pub enum AdmissionFailure', 'pub fn inspect(', '"--qirf-native"']),
        ('src/contract/function.rs', ['pub fn check(', '.function_evidence(']),
        ('src/contract/meaning.rs', ['pub fn check(', 'FunctionEvidence::']),
        ('src/frontend/compile/mod.rs', ['pub fn compile_project_with_kernel(', 'pub fn check_project_with_kernel(']),
        ('src/frontend/compile/lower/function_contract.rs', ['fn function_contract_evidence(', 'FunctionEvidence::check_retained_with_kernel']),
        ('src/bin/qleisli/source_plan.rs', ['fn raw_execute(', 'finite_kernel(options, kernel, proposal.source().edition())', 'kernel.accept(proposal.proposal())?', 'proposal.validate_source_steps(&checked)']),
        ('src/interchange/mod.rs', ['pub fn import(', 'pub fn convert(']),
        ('src/interop/openqasm.rs', ['pub fn import_openqasm3_with_kernel(']),
        ('lean-kernel/Protocol/NativeContext.lean', ['| .ordinary => Native.ordinary']),
        ('lean-kernel/Protocol/ExecutionView/Native.lean', ['def ordinary ', 'theorem ordinary_original', 'theorem ordinary_root_safe']),
        ('src/interchange/native/binding.rs', [
            'fn check_bound_admission(', '.bind_with_caller(native, caller.cloned())',
            'Self::submit_subject_admission']),
        ('src/interchange/native/runtime.rs', [
            '.invoke_reply_with_work(',
            'AdmissionFailure::NativeRejection { code, diagnostic }']),
        ('src/interchange/process.rs', ['Err(rejection) if status == Some(1) => Ok(Err(rejection))',
            'stream::exchange(executable, &request, timeout, maximum)?',
            'bind_status(reply, Some(response.status), Ok(()))']),
        ('src/interchange/process/stream.rs', ['const FRAME_LIMIT: usize = 256;',
            'read_exact(&mut self.stdout, &mut bytes, deadline)?;',
            'if !wait_for_exit(&mut child, deadline)?.success()']),
        ('lean-kernel/Protocol/Validity.lean', ['def check ', 'theorem check_acceptance', 'theorem check_ownershipSafe']),
        ('lean/Qleisli/NativeValidity.lean', ['theorem check_sound', 'theorem check_scopeSafe']),
    ], [('tests/native_paths.rs', 'native_report_retains_the_exact_artifact_request_and_reconstructed_program'),
        ('tests/function_evidence.rs', 'checks_two_raw_functions_and_retains_their_full_snapshots'),
        ('tests/selected_function_contracts.rs', 'unused_generic_body_keeps_its_closed_function_contract_in_both_adapters'),
        ('tests/selected_function_contracts.rs', 'declared_finite_meaning_keeps_its_request_on_both_adapters'),
        ('scripts/test_source_kernel.py', 'test_native_body_rejection_blocks_every_action_that_selects_it'),
        ('scripts/test_source_kernel.py', 'test_stream_disagreement_or_failed_close_blocks_output'),
        ('scripts/test_interop_native.py', 'test_all_actions_formats_use_real_native_checker'),
        ('tests/selected_source_cli.rs', 'selected_mixed_sources_keep_independent_distributions_and_scope'),
        ('tests/checked_operations.rs', 'canonical_inverse_application_preserves_ordinary_names_and_both_consumers'),
        ('tests/checked_operations.rs', 'canonical_power_literal_execution_keeps_ordinary_names_in_both_consumers'),
        ('tests/checked_operations.rs', 'canonical_control_finite_keeps_ordered_axes_and_ordinary_names'),
        ('tests/checked_operations.rs', 'canonical_control_finite_preserves_zero_width_phase_and_owner'),
        ('tests/checked_operations.rs', 'canonical_constructed_inverse_finite_keeps_order_and_zero_power_effects'),
        ('tests/checked_operations.rs', 'canonical_constructed_inverse_finite_preserves_scalar_and_refuses_false_meaning'),
        ('tests/qli_corpus.rs', 'canonical_control_migration_keeps_fixed_qpe_phase_and_reference_outcomes'),
        ('tests/quantum_unit_source.rs', 'canonical_power_original_program_and_symbolic_counts_preserve_z_phase'),
        ('tests/quantum_unit_source.rs', 'canonical_power_noncommuting_order_and_nested_inverse_have_independent_action'),
        ('tests/quantum_unit_source.rs', 'canonical_power_zero_width_scalar_and_control_keep_exact_phase'),
        ('tests/quantum_unit_source.rs', 'selected_z_direct_inverse_and_control_preserve_reference_phase'),
        ('tests/quantum_unit_source.rs', 'selected_z_interference_matches_finite_and_rejects_wrong_interfaces'),
        ('tests/quantum_unit_source.rs', 'complete_preserved_z_operation_probe_passes_raw_with_explicit_hierarchy_limit'),
        ('src/frontend/specialize/raw/preservation.rs', 'source_z_replay_rejects_native_valid_x_substitution'),
        ('tests/exclusive_access.rs', 'reassembled_owner_and_callee_binders_do_not_restore_old_snapshot'),
        ('tests/exclusive_access.rs', 'exact_owner_shape_and_actual_body_effect_are_required'),
        ('tests/exclusive_access.rs', 'both_source_paths_preserve_ctrl_phase_kickback_and_an_entangled_reference'),
        ('tests/exclusive_access.rs', 'finite_ctrl_rejects_actual_sector_changes_and_unused_lying_calls'),
        ('tests/exclusive_access.rs', 'finite_ctrl_checks_nested_calls_and_keeps_zero_width_phase')]),
    'contract-acceptance': path_rule('native-acceptance', 'contract finite-leaf', '--qirf-contract', [
        ('src/interchange/native/contracts.rs', ['fn check_encoded(', 'fn check_leaf(', 'fn check_pure_leaf(', 'fn check_instrument(', '"--qirf-contract"']),
        ('src/interchange/pure_leaf.rs', ['pub struct CheckedPureLeaf', 'pub fn check_pure(',
         'pub struct SourcePureEquation', 'let program = kernel.check_pure_leaf(', '        native_work,\n    )?']),
        ('src/frontend/compile/operations/pure.rs', ['fn pure_provider_program(', 'SourcePureEquation::bind(',
         'crate::frontend::pure::check(']),
        ('src/frontend/compile/lower/operations.rs', ['fn apply_operation(', 'self.raw.operations[start..].to_vec()',
         'crate::frontend::pure::check(']),
        ('src/frontend/specialize/raw/preservation.rs', ['fn meaning_interval(', 'pure_leaf::check_with_kernel(']),
        ('lean-kernel/QleisliKernel/Qirf/PureLeaf.lean', ['def check ', 'Raw.BranchFunction.reconstruct',
         'Exact.Matrix.isometryWork actual', 'theorem check_postcondition']),
        ('lean/Qleisli/NativePureLeaf.lean', ['theorem pure_leaf_meaning', 'theorem pure_leaf_reference']),
        ('src/contract/instrument.rs', ['struct InstrumentEvidence ', 'struct InstrumentCall ', 'fn check_call(',
         'implementation.artifact()', 'specification.artifact()']),
        ('src/frontend/instrument.rs', ['fn signature<N>', 'ResultAtom::Quantum', 'signature.validate(budget)']),
        ('src/frontend/compile/lower/function_contract.rs', ['fn apply_instrument_contract(',
         'self.raw.operations[first..].to_vec()', '.check_call(', 'fn instrument_contract_evidence(']),
        ('src/frontend/specialize/raw/contracts.rs', ['fn instrument_pair(', 'fn provider_accepted(',
         'InstrumentEvidence::check(', 'retain_instrument_calls(']),
        ('src/frontend/specialize/raw/preservation.rs', ['fn instrument_call(', '.check_call(',
         'self.raw.operations[first..self.cursor].to_vec()', 'fn check_subject_with_meanings(']),
        ('src/frontend/specialize/raw.rs', ['instrument_calls:', 'preservation::check_subject_with_meanings(']),
        ('src/interchange/native.rs', ['source_instruments:', 'source_instrument_calls:', 'fn retain_instruments(', 'fn retain_instrument_calls(']),
        ('lean-kernel/Protocol/NativeContext.lean', ['| .contract => Native.contract']),
        ('lean-kernel/Protocol/ExecutionView/Native.lean', ['def contract ', 'theorem contract_binding']),
        ('lean-kernel/Protocol/NativeContract.lean', ['def check ', 'def checkRetained ',
         'inductive RequestRetained ', 'theorem check_projection', 'theorem checkRetained_acceptance',
         'QleisliKernel.Qirf.checkContractRetained',
         'QleisliKernel.Qirf.check ', 'structure Acceptance ', 'structure LeafAcceptance ',
         'structure ControlAcceptance ', 'QleisliKernel.Qirf.ControlAccess.check', 'theorem check_acceptance']),
        ('lean-kernel/Protocol/InstrumentContract.lean', ['def decode ', 'def check ', 'def checkRetained ',
         'structure Retained ', 'theorem check_projection', 'theorem checkRetained_bound', 'structure Acceptance ',
         'expectedText.toUTF8', 'theorem check_acceptance']),
        ('lean-kernel/QleisliKernel/Qirf/InstrumentContract.lean', ['def interface ', 'def check ',
         'Validity.checkRoot actual actualOrder', 'Validity.checkRoot expected expectedOrder',
         'Raw.InstrumentEquality.compare', 'theorem check_acceptance']),
        ('lean-kernel/QleisliKernel/Qirf/Contract.lean', ['def checkContractRetained ',
         'theorem checkContract_projection', 'theorem checkContractRetained_bound', 'theorem checkContract_bound']),
        ('lean-kernel/QleisliKernel/Qirf/ControlAccess.lean', ['def checkRetained ', 'def checkOwnersRetained ',
         'theorem check_projection', 'theorem checkOwners_projection',
         'theorem checkRetained_bound', 'theorem checkOwnersRetained_bound']),
        ('lean/Qleisli/Qirf.lean', ['theorem reconstruct_semantics', 'theorem check_semantics']),
        ('lean/Qleisli/NativeContract.lean', ['structure LeafMeaning ', 'theorem check_root_meaning',
         'theorem leaf_meaning', 'theorem leaf_reference_laws', 'theorem check_sound',
         'structure EncodedMeaning ', 'theorem encoded_meaning', 'theorem check_encoded_sound',
         'theorem encoded_reference', 'structure ControlMeaning ', 'theorem control_meaning',
         'theorem control_reference', 'structure InstrumentMeaning ', 'theorem instrument_meaning']),
        ('lean/Qleisli/QirfInstrumentContract.lean', ['theorem reconstruct_denotes',
         'theorem reconstruct_kraus_complete', 'theorem check_dimensions', 'theorem check_instrument']),
        ('lean/Qleisli/NativeContractWrapper.lean', ['theorem circuitMatrix_entries',
         'theorem check_encoded_original', 'theorem check_reference_original']),
        ('tests/fixtures/constitution_v030/native-contract-wrapper/Review.lean', [
         '#check @Qleisli.NativeContract.Wrapper.circuitMatrix_entries',
         '#check @Qleisli.NativeContract.check_encoded_sound']),
        ('tests/fixtures/constitution_v030/native-contract-bridge/Review.lean', [
         '#check @QleisliKernel.Protocol.NativeContract.check_acceptance',
         '#check @Qleisli.NativeContract.check_sound', '#print Qleisli.NativeContract.LeafMeaning']),
    ], [('tests/semantic_contracts.rs', 'primitive_evidence_preserves_exact_phase'),
        ('tests/finite_leaf.rs', 'reconstruct_hadamard_in_both_formats_and_bind_complete_bytes'),
        ('tests/pure_leaf.rs', 'original_preparation_and_complete_receipt_binding'),
        ('tests/pure_leaf.rs', 'observation_cannot_be_hidden_behind_pure_effects_or_unreturned_results'),
        ('tests/pure_leaf.rs', 'fresh_dependency_body_check_rejects_substitution_and_stale_evidence'),
        ('tests/rectangular_meanings.rs', 'rectangular_composition_preserves_an_entangled_caller'),
        ('tests/rectangular_meanings.rs', 'ordinary_project_equal_width_distinct_trees_and_inverse'),
        ('scripts/test_native_verification.py', 'test_control_requests'),
        ('scripts/test_native_verification.py', 'test_instrument_requests'),
        ('src/contract/instrument.rs', 'instrument_receipts_bind_original_bytes_and_fresh_call_decisions'),
        ('src/contract/instrument.rs', 'instrument_signature_preflights_frontiers_depth_and_zero_width_types'),
        ('tests/function_contracts.rs', 'observing_contracts_compare_complete_instruments_on_the_emitted_call'),
        ('tests/function_contracts.rs', 'observing_contracts_reject_public_relabeling_and_wrong_residual_channels'),
        ('tests/function_contracts.rs', 'observing_contracts_check_nested_calls_branches_and_hidden_discard_histories'),
        ('tests/selected_function_contracts.rs', 'observing_specialization_checks_calls_and_unused_original_obligations'),
        ('tests/selected_function_contracts.rs', 'observing_specialization_keeps_nested_equations_empty_values_and_references'),
        ('tests/selected_function_contracts.rs', 'observing_specialization_rechecks_changed_reference_dependencies_and_output_order'),
        ('src/frontend/specialize/raw/preservation.rs', 'observing_replay_rejects_native_valid_rewrites_and_rechecks_actual_calls'),
        ('tests/reference_meanings.rs', 'fixed_fourier_reference_meanings_match_independent_exact_coefficients')]),
    'source-documentation': path_rule('documentation', 'source', '', [
        ('src/bin/qleisli.rs', ['source_commands::dispatch(args, json)']),
        ('src/bin/qleisli/source_commands.rs', ['"doc" => {', 'render_markdown(&source)']),
        ('src/frontend/documentation.rs', ['pub fn render_markdown(']),
    ], [('tests/cli.rs', 'doc_reads_one_file_and_does_not_claim_type_checking')]),
    'foreign-export': path_rule('host-transformation', 'foreign', '', [
        ('src/interop/mod.rs', ['pub fn export_openqasm3(program: &AcceptedProgram)', 'pub fn export_qir_base(program: &AcceptedProgram)',
         'program.circuit_specialization_origin(operation, steps)']),
        ('src/interop/profile.rs', ['pub(super) fn extract(', 'ExpansionBudget::for_program(program)',
         'super::export::steps(', '&mut expansion', '(Self::WithBitFanout, &[control], 2, [0, 3])']),
        ('src/interop/llq.rs', ['pub fn export_llq(program: &AcceptedProgram)', '.portable_artifact()',
         'profile::extract_llq(program)?', 'applyGate .{} [{args}]', 'wire_names(&circuit.measurements, ", ")',
         'measureAll #v[{outputs}]', '#run circuit']),
        ('src/interop/export.rs', ['pub(super) fn steps(',
         'contracts::Cursor::new(steps, wires.len(), expansion)?', 'step(circuit, scratch, &merged.step, wires)',
         'positions: Some(merged.positions)']),
        ('src/interop/export/contracts.rs', ['pub(in crate::interop) struct ExpansionBudget', 'fn reserve(',
         'evidence.expanded_steps()', 'budget.reserve(steps)?', 'body: evidence.circuit().steps()',
         'inverse: frame.inverse ^ *adjoint', 'crate::contract::invert_steps(']),
        ('src/interop/export/normalization.rs', ['program.kernel()',
         'FunctionEvidence::check_retained_with_kernel(', 'equation.signature() == &signature',
         'equation.implementation() == &original', 'equation.specification() == &proposed',
         'work: Budget::new(DEFAULT_EXACT_WORK),', 'const MAX_LOCAL_EQUATIONS: usize = 7;',
         'fn candidate(', 'first.controls != middle.controls', 'phases != &[0, 4]']),
    ], [('scripts/test_interop_native.py', 'test_all_actions_formats_use_real_native_checker'),
        ('scripts/test_interop_native.py', 'test_llq_file_and_stdin_use_the_checked_bell_artifact'),
        ('scripts/test_interop_native.py', 'test_llq_compiles_to_ordered_terminal_slots'),
        ('scripts/test_interop_native.py', 'test_llq_rejection_leaves_no_artifact'),
        ('tests/interop.rs', 'llq_uses_exact_named_gates_and_control_first_operands'),
        ('tests/interop.rs', 'llq_long_circuits_share_allocations_across_ordered_blocks'),
        ('tests/interop.rs', 'ordinary_contract_export_preserves_t_phase_and_nested_adjoint'),
        ('tests/interop.rs', 'ordinary_contract_export_keeps_reference_axes_and_reordered_owners'),
        ('tests/interop.rs', 'controlled_ordinary_contract_export_returns_scratch_exactly'),
        ('tests/interop.rs', 'adjacent_contract_phases_merge_before_assigning_workspace'),
        ('tests/interop.rs', 'uncontrolled_unit_contract_phase_is_not_erased_by_export'),
        ('tests/cli_json.rs', 'terminal_workspace_failure_locates_the_original_specialization'),
        ('tests/interop.rs', 'ordinary_contract_adjoint_reverses_noncommuting_body_order'),
        ('src/interop/export/contracts.rs', 'expansion_reservation_is_shared_across_raw_operations'),
        ('src/interop/export/contracts.rs', 'malformed_mapping_of_checked_dependency_returns_an_error'),
        ('src/interop/export/normalization.rs', 'candidate_requires_exact_adjacent_phase_target_and_ordered_controls'),
        ('src/interop/export/normalization.rs', 'equation_failure_keeps_the_original_window_and_shared_budget'),
        ('src/interop/export/normalization.rs', 'existing_native_equation_refuses_wrong_phase_or_control_subjects'),
        ('src/interop/export/normalization.rs', 'actual_retained_hzh_and_adjoint_preserve_all_columns_controls_and_reference'),
        ('tests/interop.rs', 'ordinary_hzh_words_export_existing_x_cx_ccx_with_full_phase'),
        ('tests/interop.rs', 'ordinary_swap_and_structural_axes_keep_distinct_export_work_and_readout_order')]),
    'source-configuration': path_rule('configuration', 'source-edition-configuration', '', [
        ('src/frontend/project.rs', ['pub fn load(', 'pub fn load_with_policy(', 'pub fn read_source_file(',
         'pub fn from_modules(', 'pub fn module_manifest(', 'fn validate_edition_context(', 'fn charge_manifest(',
         'pub fn load_with_policy_and_warnings(', 'warnings.extend(manifest::warnings_for(&captured))']),
        ('src/frontend/project/manifest.rs', ['pub fn select(', 'pub fn manifest(', 'load_anchored_with_manifest', 'pub fn load_with_policy_and_warnings(']),
        ('src/frontend/project/edition.rs', ['pub struct EditionManifest', 'fn read_anchored(', 'let (table, edition) = parse_manifest(']),
        ('src/edition.rs', ['pub enum Edition', 'impl FromStr for Edition']),
        ('src/frontend/compile/mod.rs', ['project.validate_edition_context()']),
        ('src/bin/qleisli/artifacts.rs', ['fn open_regular(', 'fs::symlink_metadata(path)?',
         'OFlags::NOFOLLOW | OFlags::NONBLOCK', 'is_regular(&file.metadata()?)', 'let bytes = read(input.path())?']),
        ('src/bin/qleisli/interop.rs', ['super::artifacts::open_regular(path)']),
        ('src/bin/qleisli/engineering.rs', ['super::artifacts::open_regular(path)']),
        ('src/bin/qleisli/engineering_openqasm.rs', ['fn read_target(', 'read_bounded(',
         '"canonical OpenQASM target requires 1..1024 bytes"']),
        ('src/bin/qleisli/source_plan.rs', ['super::artifacts::open_regular(path)']),
    ], [('tests/review_v021.rs', 'grouped_imports_expand_to_existing_leaves_with_docs_spans_and_resolution'),
        ('tests/editions.rs', 'qrate_selection_retains_its_exact_manifest_without_reselecting_later_edits'),
        ('tests/editions.rs', 'nested_sources_keep_their_own_original_manifest_association'),
        ('tests/editions.rs', 'explicit_in_memory_project_has_no_fabricated_file_manifest'),
        ('tests/editions.rs', 'retained_manifest_bytes_share_the_existing_aggregate_capacity_once'),
        ('src/frontend/compile/mod.rs', 'source_preparation_rejects_a_substituted_edition_inventory'),
        ('src/edition.rs', 'only_an_explicit_supported_identity_parses'),
        ('src/frontend/project/edition.rs', 'a_load_parses_each_manifest_once_even_with_many_empty_sources'),
        ('tests/review_v027.rs', 'project_commands_warn_for_nested_and_qrate_selecting_manifests'),
        ('tests/editions.rs', 'project_commands_reject_nonregular_sources_and_retain_manifest_warnings'),
        ('tests/review_v028.rs', 'cli_artifact_readers_refuse_symlinks_and_special_files_before_reading')]),
    'hierarchy-configuration': path_rule('configuration', 'hierarchy-inspect', '', [
        ('src/interchange/hierarchical.rs', ['pub fn new(']),
    ], [('tests/hierarchical_host.rs', 'native_request_binds_reindexed_shared_powers_and_exact_meaning_bytes')]),
    'host-execution': path_rule('host-execution', 'execution qirf-native-v029', '', [
        ('src/sim.rs', ['pub fn run_closed(']),
        ('src/sim/sampling.rs', ['pub fn sample_closed<']),
        ('src/host.rs', ['pub fn run_trials<']),
    ], [('tests/sampling.rs', 'stochastic_samples_match_independent_bell_and_reset_feedback_contracts')]),
    'hierarchy-execution': path_rule('host-execution', 'hierarchy-execution sized-source-proposal', '', [
        ('src/interchange/hierarchical/execution.rs', ['pub fn execute_pure(', 'pub fn execute_instrument(', 'pub fn sample_normalized_shots<']),
    ], [('tests/hierarchical_execution.rs', 'small_source_clients_match_independent_complex_reference_branches')]),
    'sized-proposal': path_rule('untrusted-proposal', 'sized-source-proposal', '', [
        ('src/frontend/check/body/places.rs', ['fn selected_place(', 'fn disjoint_places(',
         'self.require_access_unitary(name, scope, span)?',
         'CallArguments::Prepared(&prepared)', 'self.control_obligation(span, scope, Some(ports))?']),
        ('src/frontend/specialize/elaborate/places.rs', ['fn partition_step(', 'fn place_call(', 'RuntimeInputs::Values(values)', 'records.into_iter().zip(returned).rev()']),
        ('src/frontend/specialize/lower/places.rs', ['fn partition_step(', 'fn validate_partition(',
         'Operation::TakeBit(', 'Operation::PutBit(']),
        ('src/frontend/compile/lower/places.rs', ['fn prepare_places(', 'fn restore_places(',
         'self.static_natural_value(module, index)?', 'places.accesses.into_iter().zip(returned).rev()']),
        ('src/bin/qleisli.rs', ['source_plan::run(args)']),
        ('src/frontend/compile/mod.rs', ['pub use super::specialize::{']),
        ('src/bin/qleisli/source_plan.rs', ['fn prepare(', 'fn execute(', 'prepared.payload()', 'untrusted-proposal', 'source_meaning_verified']),
        ('src/frontend/specialize.rs', ['pub fn parse(', 'pub fn instantiate(',
         'pub struct BasisBinding', 'pub fn instantiate_with_types(', 'pub fn with_types(',
         'pub fn finite_meaning_target(', 'pub fn requires_typed_ordinary_transport(',
         'pub fn instantiate_ordinary_with_types(']),
        ('src/bin/qleisli/source_plan/options.rs', ['"type" =>', '"operation-type" =>',
         'never ordinary input']),
        ('src/frontend/specialize/raw.rs', ['pub struct RawSourceProposal', 'pub fn validate_source_steps(', 'native::Proposal::from_raw',
         'fn register_bit(', 'self.reserve_operations(3, span)?']),
        ('src/frontend/specialize/lower.rs', ['fn native_operation(', 'leaf.payload()', 'finite_matrix::encode(leaf.meaning())', 'entry.key == key']),
        ('src/frontend/specialize/elaborate.rs', ['pub fn lower_raw_operation(', 'pub fn lower_raw_operation_at(', 'pub fn lower_raw_with_kernel(', 'definitions: Arc<[SourceDefinition]>']),
        ('src/frontend/raw_state.rs', ['pub(crate) struct RawState', 'pub(crate) fn cnot(', 'pub(crate) fn measure_z(',
         'pub(crate) fn take_range(', 'pub(crate) fn put_range(']),
        ('src/frontend/specialize/raw/preservation.rs', ['pub(super) fn validate_subject(', 'fn operation(', 'RawOp::ClassicalAnd', 'RawOp::ClassicalXor']),
    ], [('tests/sized_source.rs', 'untrusted_lowering_retains_source_and_rejects_unproved_effect_retiming'),
        ('tests/exclusive_access.rs', 'selected_register_access_preserves_exact_axes_and_untouched_reference'),
        ('tests/exclusive_access.rs', 'nested_fourier_steps_keep_the_original_axes_and_exact_reference_action'),
        ('tests/exclusive_access.rs', 'selected_register_replay_rejects_native_valid_wrong_partitions_and_axis_order'),
        ('tests/exclusive_access.rs', 'selected_generic_register_access_retains_original_static_bounds'),
        ('tests/exclusive_access.rs', 'indexed_places_retain_original_axis_and_owner_occurrences'),
        ('tests/exclusive_access.rs', 'indexed_places_check_symbolic_bounds_and_ordered_selected_types'),
        ('tests/exclusive_access.rs', 'indexed_places_refuse_unproved_bounds_overlap_and_changed_interfaces'),
        ('tests/exclusive_access.rs', 'indexed_place_obligations_cover_unused_branches_and_empty_loops'),
        ('tests/exclusive_access.rs', 'indexed_place_profiles_preserve_the_common_judgment_before_transport'),
        ('tests/exclusive_access.rs', 'project_selected_places_preserve_phase_and_order_against_explicit_owner_flow'),
        ('tests/exclusive_access.rs', 'project_selected_controls_check_closed_dormant_sites'),
        ('tests/exclusive_access.rs', 'project_static_fold_restores_the_parent_at_each_original_index'),
        ('tests/exclusive_access.rs', 'hierarchy_selected_places_preserve_slice_order_phase_and_reference'),
        ('src/frontend/specialize/lower/places.rs', 'hierarchy_place_replay_refuses_a_native_valid_paired_axis_substitution'),
        ('tests/exclusive_access.rs', 'selected_place_replay_rejects_native_valid_paired_partition_faults'),
        ('tests/exclusive_access.rs', 'selected_place_inverse_keeps_original_phase_axis'),
        ('tests/exclusive_access.rs', 'selected_indexed_places_preserve_exact_axis_phase_and_reference'),
        ('tests/exclusive_access.rs', 'joint_places_reassemble_updated_values_in_original_axis_order'),
        ('tests/exclusive_access.rs', 'slices_keep_empty_views_and_scalar_phase_during_joint_access'),
        ('tests/exclusive_access.rs', 'selected_slices_apply_nontrivial_actions_in_half_open_axis_order'),
        ('tests/exclusive_access.rs', 'selected_place_control_rechecks_bound_provider_and_shared_work'),
        ('tests/exclusive_access.rs', 'selected_places_thread_updated_parents_through_static_branches_and_folds'),
        ('tests/exclusive_access.rs', 'selected_places_mix_distinct_whole_parents_and_selected_owners'),
        ('tests/exclusive_access.rs', 'selected_places_apply_original_bound_operations_and_check_actual_ctrl_body'),
        ('tests/selected_source_cli.rs', 'selected_static_places_route_to_supported_profiles_before_native_acceptance'),
        ('tests/exclusive_access.rs', 'symbolic_place_overlap_requires_original_binder_guards'),
        ('tests/exclusive_access.rs', 'selected_register_access_keeps_zero_width_phase_and_inverse_axis'),
        ('tests/sized_cli.rs', 'sized_cli_emits_only_an_untrusted_proposal_without_a_kernel'),
        ('tests/selected_source_cli.rs', 'selected_open_signature_checks_and_proposals_do_not_claim_closed_execution'),
        ('tests/selected_source_cli.rs', 'selected_caller_h_request_rejects_x_once_without_a_raw_retry'),
        ('tests/ordinary_booleans.rs', 'all_four_truth_rows_match_independent_constants_in_both_profiles'),
        ('tests/ordinary_booleans.rs', 'ordinary_register_pack_rows_and_nested_copies_have_independent_ordered_results'),
        ('tests/ordinary_booleans.rs', 'zero_register_and_nat_helpers_copy_and_drop_without_quantum_owners'),
        ('tests/ordinary_booleans.rs', 'copied_measured_registers_preserve_bell_correlation_and_eager_effects'),
        ('tests/ordinary_booleans.rs', 'ordinary_basis_substitutions_keep_register_and_product_tags'),
        ('tests/ordinary_booleans.rs', 'quantum_provider_calls_retain_unused_ordinary_register_computation'),
        ('tests/ordinary_booleans.rs', 'register_type_coercions_and_quantum_copy_drop_still_reject'),
        ('tests/ordinary_booleans.rs', 'retained_register_source_rejects_another_native_accepted_artifact'),
        ('src/frontend/specialize/raw/preservation.rs', 'ordinary_register_replay_rejects_native_valid_order_and_computation_faults'),
        ('src/frontend/specialize/raw/preservation.rs', 'ordinary_register_storage_is_charged_before_emission'),
        ('tests/mixed_booleans.rs', 'pending_first_argument_keeps_entangled_owner_during_later_argument_measurement'),
        ('tests/mixed_booleans.rs', 'representable_phases_match_independent_exact_targets_and_interference'),
        ('src/frontend/specialize/raw.rs', 'raw_source_replay_rejects_native_valid_semantic_and_structural_mutations'),
        ('tests/basis_polymorphism.rs', 'all_first_opaque_rejections_reach_their_actual_rules_before_binding'),
        ('tests/checked_operations.rs', 'canonical_inverse_checks_unused_zero_count_generic_access'),
        ('tests/checked_operations.rs', 'canonical_power_zero_and_unused_still_require_apply_and_a_valid_count'),
        ('tests/checked_operations.rs', 'canonical_power_zero_evaluates_its_argument_and_bounded_counts_reject'),
        ('tests/checked_operations.rs', 'canonical_control_rejects_alias_arity_type_and_missing_access'),
        ('tests/checked_operations.rs', 'canonical_control_zero_power_evaluates_effectful_arguments_in_source_order'),
        ('tests/quantum_unit_source.rs', 'canonical_inverse_unit_scalar_retains_independent_reference_request'),
        ('tests/classical_functions.rs', 'original_meaning_request_checks_the_actual_provider_bytes_and_exact_phase'),
        ('tests/classical_functions.rs', 'finite_source_targets_preserve_product_tree_and_refuse_width_substitution'),
        ('tests/classical_functions.rs', 'source_meaning_signature_effect_and_budget_guards_precede_native_io'),
        ('tests/classical_functions.rs', 'unused_provider_leaf_checks_its_body_without_replacing_caller_identity'),
        ('tests/classical_functions.rs', 'repeated_unused_binding_checks_composite_action_and_preserves_its_original_caller'),
        ('tests/classical_functions.rs', 'repeated_scalar_binding_keeps_exact_phase_and_zero_repeat_capability_preflight'),
        ('src/frontend/specialize/raw.rs', 'source_meaning_gate_rejects_a_native_valid_replaced_provider'),
        ('src/frontend/specialize/raw.rs', 'checked_operation_bytes_are_used_by_the_actual_emitted_hierarchy'),
        ('tests/basis_polymorphism.rs', 'selected_cli_type_and_provider_bindings_are_separate_from_runtime_basis'),
        ('tests/basis_polymorphism.rs', 'same_algorithm_retains_small_reference_action_and_unit_scalar_phase'),
        ('tests/exclusive_access.rs', 'global_calls_preserve_exact_coefficient_and_external_reference'),
        ('tests/exclusive_access.rs', 'zero_width_owner_keeps_phase_and_cannot_be_duplicated'),
        ('tests/exclusive_access.rs', 'closed_static_branches_and_empty_fold_thread_updated_carry')]),
    'source-meaning-check': path_rule('native-acceptance', 'finite-leaf sized-source-proposal', '--qirf-contract', [
        ('src/frontend/specialize/raw/contracts.rs', ['ObligationKind::FunctionEquality', 'FunctionEvidence::check_retained_with_kernel',
         'MeaningEvidence::check_retained_with_kernel', 'RetainedIdentity::shared', 'finite_leaf::check_with_kernel']),
        ('src/frontend/specialize/raw.rs', ['pub struct SourceMeaningCheck', 'pub fn check_finite_meaning',
         'pub struct CheckedSourceMeanings', 'program.checked.interface(definition.original).statics',
         'program.meaning_targets[&id].expression(span)?', 'target.finite()', 'budget',
         'OperationSite::Step(caller, step)', 'operation.meanings.iter()',
         'lower_operation_site(source, site.clone(), depth, checking)?',
         'finite_leaf::check_with_kernel', 'self.replay_with_work(leaf.program(), budget)?',
         'original operation binding is absent during replay',
         'accepted.artifact() != self.payload', 'self.replay(accepted)',
         'self.meanings.as_deref().map_or(&[], Vec::as_slice)',
         'pub(super) fn lower_with_kernel(', '.entry(definition.original)',
         '.push((calls, &definition.empty_fold_bodies))',
         'if calls.contains(&(obligation.span.start, obligation.span.end))',
         'if allow_empty_folds',
         'start <= obligation.span.start && obligation.span.end <= end',
         'covered &= in_empty_fold', 'accepted.native_exact_work()',
         'preservation::validate_subject_with_meanings(',
         'fn lower_refined_with_control(', 'fn lower_controlled_source(',
         'let meanings = check_operation_meanings(source, kernel, budget)?.leaves',
         'proposal.meanings = Some(meanings)']),
        ('src/frontend/specialize/raw/preservation.rs', ['Quantum(TokenId, Arc<[WireId]>)',
         'Primitive::Split', 'Primitive::Join',
         'Raw split changes its owner or exact ordered partition',
         'Raw join changes or aliases its ordered owners',
         'register repartition changes its source owner or split axis',
         'register repartition changes or aliases its ordered owners',
         'self.control_call(step, &inputs, &output, first_instruction, site)?',
         'self.raw.operations[first..self.cursor].to_vec()',
         '.check_control_owners(&call, &signatures, &axes, self.control_work)']),
        ('src/interchange/finite_leaf.rs', ['pub(crate) fn check_with_kernel(',
         'kernel.check_leaf(payload, boundary, Arc::clone(&meaning))']),
        ('src/frontend/check/body/operations.rs', ['self.control_obligation(span, scope, None)?']),
        ('src/frontend/specialize/elaborate.rs', ['pub fn check_operation_meanings', 'pub(super) fn require_unrefined',
         'pub(super) fn require_control_evidence', 'self.instance.obligations().find(|obligation| {',
         'pub fn check_function_contracts(', 'pub fn has_function_contracts(', 'fn require_function_contracts(']),
        ('src/frontend/specialize.rs', ['.is_none_or(|scope| scope.declarations.contains(&id))',
         '.filter(|item| self.includes(item.definition))', '.filter(|(id, _)| self.includes(**id))']),
        ('src/frontend/specialize/lower.rs', ['source.require_control_evidence()?']),
        ('src/bin/qleisli/source_plan.rs', ['source.has_operation_meanings()', '.check_operation_meanings(']),
        ('src/frontend/meaning.rs', ['pub(super) fn materialize(', 'Node::Reference',
         'FunctionEvidence::check_retained_with_kernel', 'original reference artifact is absent']),
    ], [('src/frontend/specialize/raw.rs', 'control_audit_collects_new_meanings_in_the_expanded_original_graph'),
        ('tests/reference_meanings.rs', 'reference_operation_bindings_retain_requests_in_raw_and_hierarchy'),
        ('tests/reference_meanings.rs', 'mixed_composition_and_tensor_keep_order_and_low_axes'),
        ('tests/reference_meanings.rs', 'scalar_unit_reference_keeps_exact_phase_and_zero_axis_owner'),
        ('tests/reference_meanings.rs', 'reference_does_not_erase_unused_generic_or_zero_repeat_lying_contracts'),
        ('src/frontend/specialize/raw/contracts.rs', 'reference_operation_replay_rejects_equal_matrix_receipt_substitution'),
        ('tests/selected_function_contracts.rs', 'first_hhh_source_runs_unchanged_through_both_adapters_and_cli'),
        ('tests/selected_function_contracts.rs', 'identity_and_negative_h_fail_exact_equations_in_both_adapters'),
        ('tests/selected_function_contracts.rs', 'unused_and_zero_count_contracts_are_not_erased'),
        ('tests/selected_function_contracts.rs', 'absent_kernel_exhausted_budget_and_wrong_tree_fail_closed'),
        ('src/frontend/specialize/raw/contracts.rs', 'source_contract_replay_rejects_same_matrix_different_native_pair'),
        ('src/frontend/specialize/raw.rs', 'finite_meaning_replay_charges_control_sectors_to_the_callers_budget'),
        ('tests/general_operation_arrows.rs', 'source_control_and_meaning_share_actual_audit_bodies_and_exact_requests'),
        ('tests/classical_functions.rs', 'original_meaning_request_checks_the_actual_provider_bytes_and_exact_phase'),
        ('tests/classical_functions.rs', 'original_annotations_check_every_nested_and_unused_provider_before_lowering'),
        ('tests/classical_functions.rs', 'original_meaning_ids_do_not_unify_same_named_targets_in_distinct_modules'),
        ('tests/classical_functions.rs', 'nested_repeated_binding_is_compared_with_its_own_original_annotation'),
        ('tests/classical_functions.rs', 'selected_cli_checks_original_annotations_and_rejects_raw_bypass'),
        ('tests/classical_functions.rs', 'explicit_checked_op_checks_unused_and_zero_repeat_children'),
        ('tests/classical_functions.rs', 'explicit_checked_op_direct_step_and_forwarded_requests_are_not_overwritten'),
        ('tests/classical_functions.rs', 'selected_cli_checks_explicit_requests_without_a_refined_formal'),
        ('tests/classical_functions.rs', 'explicit_scalar_request_is_checked_before_adjoint_and_keeps_exact_phase'),
        ('tests/classical_functions.rs', 'packaged_product_meanings_preserve_swapped_axes_and_zero_width_factor_phase'),
        ('tests/classical_functions.rs', 'packaged_zero_and_nary_bases_keep_their_exact_native_signature'),
        ('src/frontend/specialize/raw/preservation.rs', 'packaged_product_replay_rejects_native_valid_axis_and_owner_substitutions'),
        ('tests/classical_functions.rs', 'unused_provider_leaf_checks_its_body_without_replacing_caller_identity'),
        ('src/frontend/specialize/raw.rs', 'repeated_subject_replay_rejects_its_native_valid_base_artifact'),
        ('tests/classical_functions.rs', 'source_meaning_signature_effect_and_budget_guards_precede_native_io'),
        ('src/frontend/specialize/raw.rs', 'source_meaning_gate_rejects_a_native_valid_replaced_provider'),
        ('src/frontend/specialize/elaborate.rs', 'public_source_control_roles_reach_replay_as_obligations_not_authority'),
        ('src/frontend/specialize/elaborate.rs', 'transformed_source_replay_cannot_erase_control_obligations'),
        ('tests/exclusive_access.rs', 'selected_nonexecuted_control_obligations_refuse_before_transport'),
        ('tests/exclusive_access.rs', 'selected_control_requires_checker_and_one_bounded_budget'),
        ('tests/exclusive_access.rs', 'selected_control_cannot_erase_inactive_original_calls_or_bad_zero_power_providers'),
        ('tests/exclusive_access.rs', 'selected_control_retains_exact_scalar_phase_and_diagonal_meaning'),
        ('tests/selected_source_cli.rs', 'selected_raw_control_checks_without_weakening_emission'),
        ('src/frontend/specialize/elaborate.rs', 'native_replay_checks_actual_call_sectors_instead_of_effect_annotation'),
        ('src/frontend/specialize/elaborate.rs', 'native_control_replay_checks_only_the_consumed_call_and_has_no_fallback'),
        ('src/frontend/specialize/elaborate.rs', 'native_replay_refuses_h_on_control_and_preserves_unit_scalar_phase')]),
    'checked-views': path_rule('checked-view', 'contract function named-qpe-components', '', [
        ('src/contract/mod.rs', ['pub fn check_binding(', 'pub fn check_entry(']),
        ('src/contract/function.rs', ['pub fn check_binding(']),
        ('src/interchange/hierarchical.rs', ['pub fn instrument(', 'pub fn candidate(']),
    ], [('tests/function_evidence.rs', 'checks_two_raw_functions_and_retains_their_full_snapshots')]),
    'finite-component': path_rule('lean-component', 'lean-finite-component-v024', '', [
        ('lean-kernel/QleisliKernel/Finite.lean', ['def check ', 'def checkAll ']),
        ('lean-kernel/Protocol/FiniteCodec.lean', ['def readMatrix ', 'def readMatrixValue ', 'private def readScalar ']),
    ], [('tests/semantic_contracts.rs', 'primitive_evidence_preserves_exact_phase')]),
    'phase-components': path_rule('lean-component', 'native-components', '', [
        ('lean-kernel/Cli/Finite.lean', ['def run ', 'def runDag ', 'def runLayout ', 'def runLayoutDag ', 'def runPhaseLayout ']),
    ], [('tests/hierarchical_host.rs', 'native_request_binds_reindexed_shared_powers_and_exact_meaning_bytes')]),
    'engineering-pure-check': path_rule('engineering-check', 'engineering-pure', '--engineering-pure-check', [
        ('src/interchange/mod.rs', ['pub mod engineering_pure;']),
        ('src/interchange/engineering_pure.rs', ['pub struct DyadicBound', 'pub struct EngineeringPureRequest',
         'pub struct EngineeringPureReport', 'pub fn check_with_kernel(', 'pub fn check_serialized_with_kernel(',
         'Arc::ptr_eq(&self, &decision.subject)']),
        ('src/interchange/engineering_pure/runtime.rs', ['fn invoke_bound(', 'Mode::EngineeringPure',
         'mode.argument()', 'native_context::engineering_response(bytes, edition, mode)']),
        ('src/interchange/execution_view/finite/engineering_pure.rs', ['pub(in crate::interchange) fn complete(',
         '"engineering-pure-request"', 'actual.execution_view_graph().write(w.writer)',
         'ideal.execution_view_graph().write(w.writer)']),
        ('src/bin/qleisli.rs', ['arg == "engineering"', 'engineering::run(&args[1..])']),
        ('src/bin/qleisli/engineering.rs', ['fn execute(',
         'check_serialized_with_kernel(&kernel, &actual, &request)',
         'source correspondence, instrument bound and target resource bound: not established']),
        ('src/bin/qleisli/digest.rs', ['pub(super) fn sha256(']),
        ('lean-kernel/Protocol/NativeContext.lean', ['| .engineeringPure => CheckedEngineeringPure.run']),
        ('lean-kernel/Protocol/EngineeringPure.lean', ['def prepare ', 'structure PreparedBinding ',
         'def checkRetained ', 'theorem checkRetained_bound', 'Qirf.read prepared.body',
         'Qirf.read decoded.expectedText.toUTF8', 'QleisliKernel.Qirf.EngineeringPure.check request']),
        ('lean-kernel/Protocol/ExecutionView/EngineeringPure.lean', ['def engineeringPureRequest ',
         'def engineeringPure ', 'graph value.actual value.checked.actual.root',
         'graph value.ideal value.checked.ideal.root']),
        ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringPure.lean', ['def check ', 'theorem check_binding',
         'supplied.data == expected.data', '.inspection | .caller => throw .packet', 'theorem run_binding']),
        ('lean-kernel/QleisliKernel/Qirf/EngineeringPure.lean', ['def check ', 'PureLeaf.check request.actual.artifact',
         'PureLeaf.check request.ideal.artifact', 'Engineering.Pure.checkMatrices actual.actual ideal.actual']),
        ('lean-kernel/QleisliKernel/Engineering/Pure.lean', ['def checkMatrices ', 'normSqDifferenceWork actual ideal']),
        ('lean/Qleisli/Semantics/EngineeringPure.lean', ['noncomputable def gapCLM ', 'def OperatorBound ']),
        ('lean/Qleisli/EngineeringPure.lean', ['theorem checkMatrices_bound', 'theorem checkMatrices_reference_square']),
        ('lean/Qleisli/NativeEngineeringPure.lean', ['theorem check_meaning', 'theorem check_reference_square']),
        ('lean/Qleisli/NativeEngineeringPureProtocol.lean', ['theorem run_meaning', 'theorem run_reference_square']),
        ('lean/Qleisli/EngineeringPureComposition.lean', ['theorem checked_sequential_reference_bound',
         'theorem checked_tensor_reference_bound', 'theorem checked_controlled_reference_bound']),
    ], [('src/interchange/engineering_pure/tests.rs', 'native_bound_retains_original_bodies_and_zero_stays_engineering'),
        ('src/interchange/engineering_pure/tests.rs', 'native_refuses_tight_bounds_stale_meanings_phase_and_owner_substitution'),
        ('src/interchange/engineering_pure/tests.rs', 'every_typed_context_and_both_original_graph_fields_are_compared_by_lean'),
        ('src/interchange/engineering_pure/tests.rs', 'hidden_observation_reset_and_discard_cannot_receive_pure_engineering_labels'),
        ('src/interchange/engineering_pure/tests.rs', 'rectangular_original_preparations_are_compared_at_their_distinct_ports'),
        ('src/interchange/engineering_pure/runtime.rs', 'engineering_reply_is_strict_and_separate_from_exact_acceptance'),
        ('src/interchange/engineering_pure/runtime.rs', 'incompatible_missing_failed_and_timed_out_checkers_never_fall_back'),
        ('tests/engineering_pure_cli.rs', 'engineering_cli_checks_original_artifacts_and_reports_only_the_declared_bound')]),
    'engineering-instrument-check': path_rule('engineering-check', 'engineering-instrument', '--qirf-engineering-instrument-native', [
        ('src/interchange/mod.rs', ['pub mod engineering_instrument;']),
        ('src/interchange/engineering_instrument.rs', ['pub struct EngineeringInstrumentRequest',
         'pub struct EngineeringInstrumentReport', 'pub fn check_with_kernel(', 'pub fn check_serialized_with_kernel(',
         'Arc::ptr_eq(&self, &decision.subject)', 'const CLAIM_KIND: &str = "engineering-instrument-bound"']),
        ('src/interchange/engineering_instrument/runtime.rs', ['fn invoke_bound(', 'Mode::EngineeringInstrument',
         'mode.argument()', 'native_context::engineering_response(bytes, edition, mode)']),
        ('src/interchange/execution_view/finite/engineering_instrument.rs', ['pub(in crate::interchange) fn complete(',
         '"engineering-instrument-request", 14', 'actual.execution_view_graph().write(w.writer)',
         'expected.execution_view_graph().write(w.writer)']),
        ('src/bin/qleisli/engineering.rs', [
            'Some("compare-instrument") => return super::engineering_instrument::run(args)']),
        ('src/bin/qleisli/engineering_instrument.rs', ['fn execute(',
         'check_serialized_with_kernel(&kernel, &actual, &request)',
         'pure phase agreement, coherent control, inverse, clean release and target resource bounds: not established']),
        ('scripts/test_engineering_instrument_cli.py', ['def baseline(', 'def live(',
         'qleisli.engineering-instrument-native-first-capture']),
        ('lean-kernel/Protocol/NativeContext.lean', ['| .engineeringInstrument => Native.engineeringInstrument']),
        ('lean-kernel/Protocol/EngineeringInstrument.lean', ['def prepare ', 'structure PreparedBinding ',
         'def checkRetained ', 'theorem checkRetained_bound', 'Qirf.read prepared.body',
         'Qirf.read decoded.expectedText.toUTF8', 'QleisliKernel.Qirf.EngineeringInstrument.check request']),
        ('lean-kernel/Protocol/ExecutionView/EngineeringInstrument.lean', ['def engineeringInstrumentRequest ',
         'def engineeringInstrument ', 'graph value.actual value.checked.actual',
         'graph value.expected value.checked.expected']),
        ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringInstrument.lean', ['def check ', 'theorem check_binding',
         'supplied.data == expected.data', '.inspection | .caller => throw .packet', 'theorem run_binding']),
        ('lean-kernel/Protocol/ExecutionView/Native.lean', ['def engineeringInstrument ', 'theorem engineeringInstrument_binding']),
        ('lean-kernel/QleisliKernel/Qirf/EngineeringInstrument.lean', ['def check ', 'Validity.checkRoot request.actual',
         'Validity.checkRoot request.expected', 'Raw.Instrument.reconstruct', 'Raw.InstrumentEquality.prepare',
         'Engineering.Instrument.checkHistories', 'theorem check_acceptance']),
        ('lean-kernel/QleisliKernel/Engineering/Instrument.lean', ['def checkHistories ', 'theorem checkHistories_conditions']),
        ('lean/Qleisli/Semantics/EngineeringInstrument.lean', ['noncomputable def adjointWithReference ',
         'def CompleteAdjointBound ']),
        ('lean/Qleisli/EngineeringInstrument.lean', ['theorem checkHistories_bound']),
        ('lean/Qleisli/NativeEngineeringInstrument.lean', ['structure BodyMeaning ', 'structure Meaning ',
         'theorem check_meaning', 'reconstruct_kraus_complete']),
        ('lean/Qleisli/NativeEngineeringInstrumentProtocol.lean', ['theorem run_meaning']),
        ('lean/Qleisli/Semantics/EngineeringInstrumentComposition.lean', ['def GramComplete ',
         'noncomputable def feedForward ', 'noncomputable def tensor ']),
        ('lean/Qleisli/EngineeringInstrumentPureComparison.lean', ['theorem pure_gap_completeAdjointBound',
         'actual_gram : actual.conjTranspose * actual = 1', 'ideal_gram : ideal.conjTranspose * ideal = 1']),
        ('lean/Qleisli/EngineeringInstrumentComposition.lean', ['theorem gram_completeAdjoint_contraction',
         'theorem feedForward_gram', 'theorem feedForward_bound']),
        ('lean/Qleisli/EngineeringInstrumentTensor.lean', ['def leftAxes ', 'def rightAxes ',
         'theorem tensor_gram', 'theorem tensor_bound']),
    ], [('src/interchange/engineering_instrument/tests.rs', 'native_nonzero_and_zero_reports_keep_original_bytes_and_engineering_status'),
        ('src/interchange/engineering_instrument/tests.rs', 'native_refuses_tight_incomplete_reordered_witnesses_and_hidden_observation_labels'),
        ('src/interchange/engineering_instrument/tests.rs', 'every_view_context_and_original_graph_field_requires_fresh_native_agreement'),
        ('src/interchange/engineering_instrument/tests.rs', 'original_dependency_meanings_are_reconstructed_instead_of_reusing_summaries'),
        ('src/interchange/engineering_instrument/tests.rs', 'residual_coherences_and_reference_correlations_are_not_probability_only_bounds'),
        ('src/interchange/engineering_instrument/tests.rs', 'strict_request_rejects_unknown_missing_open_and_cross_kind_data'),
        ('src/interchange/engineering_instrument/runtime.rs', 'engineering_reply_is_strict_and_separate_from_exact_acceptance'),
        ('src/interchange/engineering_instrument/runtime.rs', 'incompatible_missing_failed_and_timed_out_checkers_never_fall_back'),
        ('tests/engineering_instrument_cli.rs', 'original_instrument_api_cli_sources_and_actual_failures_remain_intact'),
        ('tests/engineering_instrument_cli.rs', 'instrument_cli_checks_residual_reference_maps_and_reports_only_declared_bounds')]),
}

PATHS['engineering-pure-tensor-check'] = path_rule(
    'engineering-check', 'engineering-pure-tensor', '--engineering-pure-tensor-check', [
        ('src/interchange/mod.rs', ['pub mod engineering_pure_tensor;']),
        ('src/interchange/engineering_pure_tensor.rs', [
            'pub struct EngineeringPureTensorRequest', 'pub struct EngineeringPureTensorReport',
            'pub fn check_with_kernel(', 'pub fn check_serialized_with_kernel(',
            'Arc::ptr_eq(&self, &decision.subject)',
            'const CLAIM_KIND: &str = "engineering-pure-tensor-bound"']),
        ('src/interchange/engineering_pure_tensor/runtime.rs', [
            'fn invoke_bound(', 'Mode::EngineeringPureTensor',
            'mode.argument()', 'native_context::engineering_response(bytes, edition, mode)']),
        ('src/interchange/execution_view/finite/engineering_pure_tensor.rs', [
            'pub(in crate::interchange) fn complete(', '"engineering-pure-tensor-request", 16',
            'program.execution_view_graph().write(w.writer)']),
        ('src/bin/qleisli/engineering.rs', [
            'Some("compare-pure-tensor") => return super::engineering_pure_tensor::run(args)']),
        ('src/bin/qleisli/engineering_pure_tensor.rs', ['fn execute(']),
        ('scripts/test_engineering_pure_tensor_native.py', ['def retained(', 'def live(']),
        ('lean-kernel/Protocol/NativeContext.lean', ['| .engineeringPureTensor => CheckedEngineeringPureTensor.run']),
        ('lean-kernel/Protocol/EngineeringPureTensor.lean', [
            'def decode ', 'def Retained.request ', 'def checkRetained ', 'theorem checkRetained_bound',
            'Qirf.read prepared.body', 'Qirf.read decoded.expectedText.toUTF8',
            'Qirf.read decoded.left.actualText.toUTF8', 'Qirf.read decoded.left.idealText.toUTF8',
            'Qirf.read decoded.right.actualText.toUTF8', 'Qirf.read decoded.right.idealText.toUTF8']),
        ('lean-kernel/Protocol/ExecutionView/EngineeringPureTensor.lean', [
            'def engineeringPureTensorRequest ', 'def engineeringPureTensor ',
            'graph value.actual value.checked.parentActual.root',
            'graph value.ideal value.checked.parentIdeal.root',
            'graph value.leftActual value.checked.left.actual.root',
            'graph value.leftIdeal value.checked.left.ideal.root',
            'graph value.rightActual value.checked.right.actual.root',
            'graph value.rightIdeal value.checked.right.ideal.root']),
        ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringPureTensor.lean', [
            'def check ', 'theorem check_binding', 'supplied.data == expected.data',
            '.inspection | .caller => throw .packet', 'theorem run_binding']),
        ('lean-kernel/QleisliKernel/Qirf/EngineeringPureTensor.lean', [
            'def check ', 'EngineeringPure.check request.left', 'EngineeringPure.check request.right',
            'PureLeaf.check request.parentActual.artifact', 'PureLeaf.check request.parentIdeal.artifact',
            'guard (parentActual.actual == actualTensor)', 'guard (parentIdeal.actual == idealTensor)',
            'guard (epsilon == request.epsilon)', 'theorem check_postcondition']),
        ('lean/Qleisli/NativeEngineeringPureTensor.lean', [
            'structure Meaning ', 'theorem check_meaning', 'theorem checked_reference_bound']),
        ('lean/Qleisli/NativeEngineeringPureTensorProtocol.lean', [
            'theorem run_meaning', 'theorem run_reference_bound']),
    ], [('src/interchange/engineering_pure_tensor/tests.rs',
         'native_tensor_composes_component_bounds_without_parent_frobenius')])

PATHS['engineering-openqasm-check'] = path_rule(
    'engineering-check', 'engineering-openqasm', '--engineering-openqasm-check',
    [('src/interchange/mod.rs', ['pub mod engineering_openqasm;']),
 ('src/interchange/engineering_openqasm.rs',
  ['pub struct EngineeringOpenQasmRequest',
   'pub struct EngineeringOpenQasmReport',
   'pub fn check_with_kernel(',
   'pub fn check_serialized_with_kernel(',
   'Arc::ptr_eq(&self, &decision.subject)',
   'target::Decoded::new(target)?',
   'const CLAIM_KIND: &str = "engineering-target-instrument-bound"',
   'const RESOURCE_CLAIM_KIND: &str = "engineering-target-instrument-resource-bound"',
   'pub fn with_resource_limits(']),
 ('src/interchange/engineering_openqasm/runtime.rs',
  ['fn invoke_bound(', 'Mode::EngineeringOpenQasm',
   'mode.argument()', 'native_context::engineering_response(bytes, edition, mode)']),
 ('src/interchange/engineering_openqasm/target.rs',
  ['const MAX_TARGET_BYTES: usize = 1024', 'const MAX_TARGET_GATES: usize = 8', 'fn operation(']),
 ('src/interchange/execution_view/finite/engineering_openqasm.rs',
  ['pub(in crate::interchange) fn complete(',
   '"engineering-openqasm-request"',
   '14 + usize::from(limits.is_some())',
   'w.record("resource-limits", 3',
   'w.list(target,',
   'w.list(gates,',
   'actual.write(w.writer)?',
   'ideal.execution_view_graph().write(w.writer)']),
 ('src/bin/qleisli/engineering.rs', [
   'Some("compare-openqasm3") => return super::engineering_openqasm::run(args)']),
 ('src/bin/qleisli/engineering_openqasm.rs',
  ['fn execute(', 'target_artifact_sha256', 'source_preservation_verified']),
 ('scripts/test_engineering_openqasm_native.py', ['def retained(', 'def live(', 'def independent_oracle(', 'same-instrument-exceeds-t-limit']),
 ('scripts/test_engineering_openqasm_cli.py', ['def baseline(', 'def live(']),
 ('lean-kernel/Protocol/NativeContext.lean', ['| .engineeringOpenQasm => CheckedEngineeringOpenQasm.run']),
 ('lean-kernel/QleisliKernel/Semantics/CanonicalTerminalQasm.lean',
  ['def gateOp ',
   'def program ',
   'theorem logical_unit_input',
   'theorem logical_unit_consumed',
   'theorem terminal_result']),
 ('lean-kernel/QleisliKernel/Target/CanonicalOpenQasm.lean',
  ['def maxBytes : Nat := 1024', 'def maxGates : Nat := 8', 'def decode ', 'theorem decode_original']),
 ('lean-kernel/QleisliKernel/Target/CanonicalOpenQasmGates.lean',
  ['theorem gate_matrix',
   'theorem wrong_y_phase_refused',
   'theorem wrong_s_direction_refused',
   'theorem wrong_t_direction_refused']),
 ('lean-kernel/QleisliKernel/Qirf/EngineeringOpenQasm.lean',
  ['def actualArtifact ',
   'def Request.instrument ',
   'def check ',
   'exactWork (Exact.charge (1 + request.target.size))',
   'request.actualSignature == Semantics.CanonicalTerminalQasm.signature',
   'EngineeringInstrument.check (request.instrument target)',
   'theorem check_postcondition']),
 ('lean-kernel/Protocol/EngineeringOpenQasm.lean',
  ['def decode ',
   'def Retained.request ',
   'def checkRetained ',
   'theorem checkRetained_bound',
   'checkResources checked.target decoded.limits',
   'Qirf.read decoded.expectedText.toUTF8']),
 ('lean-kernel/Protocol/ExecutionView/EngineeringOpenQasm.lean',
  ['def engineeringOpenQasmRequest ',
   'def engineeringOpenQasm ',
   'engineeringRecord "resource-limits"',
   'value.checked.target.original.data.toList',
   'value.checked.target.gates.map',
   'graph (Qirf.EngineeringOpenQasm.actualArtifact value.checked.target)',
   'graph value.expected value.checked.instrument.expected']),
 ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringOpenQasm.lean',
  ['def check ',
   'theorem check_binding',
   'supplied.data == expected.data',
   '.inspection | .caller => throw .packet',
   'theorem run_binding']),
 ('lean/Qleisli/CanonicalOpenQasmGates.lean', ['theorem gate_meaning']),
 ('lean/Qleisli/NativeEngineeringOpenQasm.lean', ['structure Meaning ', 'theorem check_meaning']),
 ('lean/Qleisli/NativeEngineeringOpenQasmProtocol.lean',
  ['theorem run_meaning', 'theorem run_complete_adjoint_bound', 'theorem run_literal_gate_limits'])],
    [('src/interchange/engineering_openqasm/tests.rs',
  'native_checks_actual_backend_target_bytes_against_an_original_ideal_and_zero_stays_engineering'),
 ('src/interchange/engineering_openqasm/tests.rs',
  'altered_original_ideal_tight_bound_or_cell_witness_refuses_without_fallback'),
 ('src/interchange/engineering_openqasm/tests.rs',
  'native_binds_literal_target_gate_word_typed_context_and_both_original_graphs'),
 ('src/interchange/engineering_openqasm/runtime.rs',
  'incompatible_missing_failed_and_timed_out_checkers_never_fall_back'),
 ('tests/engineering_openqasm_cli.rs',
  'openqasm_cli_checks_literal_target_and_original_ideal_with_honest_scope')])

# Each dedicated hierarchy protocol has its own request, checker and result;
# none is silently covered by the QLV1 ordinary-root theorem.
HIERARCHY_CHECKS = {}
for _id, _boundaries, _mode, _method, _arm, _check, _test in [
    ('hierarchy-inspect', 'hierarchy-inspect', '--hierarchy-pending', 'inspect_native', '.inspect', 'Conditional.checkAll', ('tests/hierarchical_host.rs', 'native_request_binds_reindexed_shared_powers_and_exact_meaning_bytes')),
    ('hierarchy-request', 'hierarchy-inspect sized-source-proposal', '--hierarchy-request-pending', 'check_against_native', '.request | .controlRequest', 'Root.checkAll', ('tests/hierarchical_host.rs', 'native_request_binds_reindexed_shared_powers_and_exact_meaning_bytes')),
    ('hierarchy-fourier', 'hierarchy-inspect sized-source-proposal', '--hierarchy-fourier-pending', 'check_against_native', '.fourier', 'FourierRoot.checkAll', ('tests/sized_source.rs', 'reordered_fourier_roots_and_inverses_preserve_native_phase_and_reference')),
    ('hierarchy-instrument', 'instrument-composition sized-source-proposal', '--instrument-pending', 'check_instrument_native', '.instrument', 'Instrument.checkAll', ('tests/hierarchical_host.rs', 'native_instrument_binds_all_stages_and_reconstructs_finite_obligations')),
    ('hierarchy-qpe', 'named-qpe-components sized-source-proposal', '--qpe-instrument-pending', 'check_qpe_instrument_native', '.qpeInstrument', 'QpeInstrument.checkAll', ('tests/hierarchical_qpe_host.rs', 'native_qpe_instrument_binds_provider_phase_hadamards_and_all_boundaries')),
]:
    HIERARCHY_CHECKS[_arm] = _check
    PATHS[_id] = path_rule('native-hierarchy-check', _boundaries, _mode, [
        ('src/interchange/hierarchical.rs', [f'pub fn {_method}(', 'pub struct NativeChecked']),
        ('src/interchange/hierarchical/runtime.rs', [f'"{_mode}"']),
        ('lean-kernel/Protocol/NativeContext.lean', ['| .hierarchy mode => Native.hierarchy mode']),
        ('lean-kernel/Protocol/ExecutionView/Native.lean', ['def hierarchy ', 'theorem hierarchy_binding']),
        ('lean-kernel/Protocol/ExecutionView/CheckedHierarchy.lean', [
            f'let checked ← structural ({_check} ', 'HierarchyView.reconstructLeaves',
            'native (core.extra sparseCoefficients arithmetic)']),
        ('lean/Qleisli/NativeHierarchy.lean', ['theorem checkLeaves_semantics']),
    ], [_test])

PATHS['hierarchy-control'] = path_rule(
    'native-hierarchy-check', 'sized-source-proposal', '--hierarchy-control-pending', [
        ('src/frontend/specialize/lower/control_access.rs',
         ['zero_basis::validate(proposal)?', 'control_subjects(source', 'requests.push(ControlRequest']),
        ('src/frontend/specialize/lower.rs',
         ['pub fn check_pure_with_native(', '.check_against_native_with_controls(']),
        ('src/interchange/hierarchical.rs', ['Mode::ControlRequest', 'view.is_none()']),
        ('lean-kernel/Protocol/Hierarchical.lean', ['"QLR2"', 'readControlRequests']),
        ('lean-kernel/Protocol/ExecutionView/CheckedHierarchy.lean',
         ['HierarchicalFinite.checkControls p.artifact p.controls', 'native (core.extra sparseCoefficients arithmetic)']),
        ('lean-kernel/QleisliKernel/Hierarchical/ControlAccess.lean',
         ['request.matches root.interface', 'ControlAccess.checkMatrix', 'theorem check_bound']),
    ], [('tests/selected_source_cli.rs',
         'selected_hierarchy_checks_the_original_control_roles_on_the_executed_graph'),
        ('src/frontend/specialize/lower/control_access.rs',
         'same_graph_without_its_native_control_requests_cannot_validate_source')])

PATHS['hierarchy-instrument']['source_bindings'].append(
    {'path': 'src/bin/qleisli/source_plan.rs',
     'markers': ['.lower_composition_hierarchy()?',
                 'source.lower_composition_hierarchy(check_controls)?',
                 '.check_instrument_native_in_paradigm(']}
)
PATHS['hierarchy-instrument']['tests'].append(
    {'path': 'tests/selected_source_cli.rs',
     'test': 'selected_precision_four_qpe_checks_the_ordinary_composition'}
)

PATHS['hierarchy-request']['source_bindings'].append(
    {'path': 'lean-kernel/QleisliKernel/Hierarchical/Root.lean',
     'markers': ['Conditional.checkAll artifact order (requestBudget := true)',
                 'theorem checkAll_conditions']}
)
PATHS['hierarchy-request']['tests'].append(
    {'path': 'tests/qft_hierarchy.rs',
     'test': 'stdlib_fourier_matches_the_original_complete_operator_in_both_domains'}
)

# General same-artifact prepared predicates remain equivalent to the complete
# original checks. These bindings preserve their actual proof/context and paid
# fallback routes; trace descriptions remain unaccepted data.
PATHS['hierarchy-inspect']['source_bindings'].extend(
    [{'path': 'lean-kernel/QleisliKernel/Hierarchical/Artifact.lean',
      'markers': ['def ProofEndpoints (artifact : Artifact) : Prop :=',
                  'theorem prepare_proofEndpoints']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/Power.lean',
      'markers': ['def preparedIdentityEquation',
                  'theorem preparedIdentityEquation_eq',
                  'let .identity := input.body | none\n'
                  '    let .identity := output.body | none\n'
                  '    return proof.kind == Kind.equation']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/TypedRule.lean',
      'markers': ['structure PreparedContext (artifact : Artifact) : Prop',
                  'theorem preparedContext_of_checkAll',
                  'theorem preparedOrdinary_eq',
                  'def checkPrepared',
                  'let scan := initial + 16 * proof.premises.size',
                  '16 * (1 + proof.premises.size)',
                  'theorem checkPrepared_conditions']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/Conditional.lean',
      'markers': ['(TypedRule.checkPrepared artifact context)',
                  'TypedRule.preparedContext_of_checkAll artifact order typed typing',
                  'theorem checkAll_conditions']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/NodeTyping.lean',
      'markers': ['private theorem preparedConditions_eq',
                  'portsAfterHeaders false definition.interface.inputs callee.interface.inputs '
                  'input',
                  'let probe := mapAttempts Ports.identityScanCharge artifact definition',
                  'let attempt := mapAttempts',
                  'Ports.identityAttemptCharge source destination map requestBudget',
                  'let charge := selectedRowCost definition scan legacy maps requestBudget +',
                  'selectedMapsCost artifact definition requestBudget']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/ContractTyping.lean',
      'markers': ['private theorem subjectAfterHeaders_eq',
                  'let probe := value.mapAttempts Ports.identityScanCharge artifact',
                  'let attempt := value.mapAttempts',
                  'Ports.identityAttemptCharge source destination map requestBudget',
                  'let charge := value.selectedRowCost scan legacy (value.mapsCost artifact) requestBudget +',
                  'value.selectedMapsCost artifact requestBudget']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/Ports.lean',
      'markers': ['def positionalIdentity',
                  'theorem fastPermutation_eq',
                  'theorem arrayPortsMatch_eq',
                  'theorem shapeAfterHeaders_eq',
                  'identityAttemptCharge source destination map requestBudget +',
                  'if positionalIdentity source destination map then 0',
                  'preparedMappingCharge source destination map requestBudget',
                  'private theorem dropping_a_zero_owner_is_rejected',
                  'private theorem equal_width_reordered_type_tree_is_rejected',
                  'private theorem owner_axis_disagreement_is_rejected',
                  'private theorem classical_bases_are_complete_types']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/Structural.lean',
      'markers': ['theorem takeBit_axes', 'theorem putBit_axes', 'theorem preparedValid_eq',
                  'def preparedWorkCharge']},
     {'path': 'lean-kernel/QleisliKernel/Layout.lean',
      'markers': ['theorem range_permutation', 'theorem identity_structureValid']}]
)
PATHS['hierarchy-inspect']['tests'].extend(
    [{'path': 'tests/hierarchical_host.rs',
      'test': 'native_phase_fault_remains_an_obligation_under_zero_repeat'},
     {'path': 'tests/hierarchical_host.rs',
      'test': 'native_actual_counts_premises_and_encodings_are_checked'}]
)
PATHS['hierarchy-fourier']['source_bindings'].extend([
    {'path': 'lean-kernel/QleisliKernel/Hierarchical/FourierRoot.lean',
     'markers': ['let routed ← inspectRouted artifact root request (remaining-orderVisits)',
                 'theorem inspectScheduled_conditions']},
    {'path': 'lean-kernel/QleisliKernel/Hierarchical/FourierRoute.lean',
     'markers': ['checked.gates.map (Gate.scaled count)',
                 'theorem inspect_traverses']},
    {'path': 'lean/Qleisli/HierarchicalFourierRoutePhase.lean',
     'markers': ['theorem block_diagonal', 'HierarchicalDiagonal.apply_power_at']},
    {'path': 'lean-kernel/Protocol/ExecutionView/CheckedHierarchy.lean',
     'markers': ['| .fourier _ c => c.binding.hadamards']},
])
PATHS['hierarchy-fourier']['tests'].append(
    {'path': 'tests/qft_hierarchy.rs', 'test': 'native_fourier_request_faults'}
)

PATHS['hierarchy-qpe']['source_bindings'].extend(
    [{'path': 'lean-kernel/QleisliKernel/Hierarchical/CircuitTrace.lean',
      'markers': ['def summarizeProjected',
                  'theorem summarizeProjected_eq',
                  'Wiring.scan d + 32 * (1 + d.interface.scan + Wiring.bodySize d + atoms.size)',
                  '32 * (sideFields d.interface.inputs + sideFields d.interface.outputs) +\n'
                  '    8 * span^2 + 8 * (1 + d.interface.scan) * span',
                  'if state.visits + rawScan atoms d > remaining then .error .limit else\n'
                  '    if state.visits + scan atoms d > remaining then .error .limit else',
                  'match summarizeProjected state.cache node d with',
                  'rw [summarizeProjected_eq atoms state.cache index d node projected] at computed',
                  'scan atoms d + 8 * (1 + node.children.length) * (1 + events) * (1 + span)^2']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/QpeRoot.lean',
      'markers': ['let checked ← Conditional.checkAll packet.artifact packet.order',
                  'theorem checkAll_conditions']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/QpeSchedule.lean',
      'markers': ['match CircuitTraceStream.inspectOrdered artifact (atoms candidate) artifact.entry.implementation',
                  'CircuitTraceStream.inspectOrdered_walks',
                  'let fourier ← FourierRoot.inspectScheduled artifact view.child ⟨width,view.forward.interface⟩ order remaining']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/FourierRoot.lean',
      'markers': ['let selected ← FourierRoute.inspect artifact root request.width (remaining-cost)',
                  'theorem inspectRouted_conditions']},
     {'path': 'lean-kernel/Protocol/ExecutionView/CheckedHierarchy.lean',
      'markers': ['c.circuit.schedule.inverse.fourier.hadamards']},
     {'path': 'src/interchange/hierarchical/bridge/qpe.rs',
      'markers': ['let hadamards = expected_hadamards(original, &candidate, width)?;']},
     {'path': 'src/bin/qleisli/source_plan.rs',
      'markers': ['.lower_composition_hierarchy()?']},
     {'path': 'lean-kernel/QleisliKernel/Hierarchical/CircuitTraceStream.lean',
      'markers': ['if precedes ranks index node.children then',
                  'theorem inspectOrdered_walks']},
     {'path': 'lean/Qleisli/HierarchicalQpeSchedule.lean',
      'markers': ['HierarchicalCircuitTraceStream.walks_evaluates',
                  'HierarchicalFourierRoute.inspectScheduled_evaluates leaves']}]
)
PATHS['hierarchy-qpe']['tests'].extend(
    [{'path': 'src/frontend/specialize/qpe.rs',
      'test': 'native_named_qpe_commuting_fourier_variants_have_the_same_outcome'},
     {'path': 'src/frontend/specialize/qpe.rs',
      'test': 'native_named_qpe_from_rust_source_checks_phase_reference_and_provider_mutation'},
     {'path': 'src/frontend/specialize/qpe.rs',
      'test': 'native_named_qpe_binds_a_separately_elaborated_provider'},
     {'path': 'src/frontend/specialize/qpe.rs',
      'test': 'native_named_qpe_uses_the_canonical_fourier_at_the_retained_widths'},
     {'path': 'tests/hierarchical_qpe_host.rs',
      'test': 'qpe_host_rejects_missing_duplicate_and_substituted_runtime_obligations'}]
)

ENGINEERING_OPENQASM_GATE_TEST = (
    'tests/engineering_openqasm_gate_cli.rs',
    'openqasm_gate_cli_checks_ordered_and_controlled_resource_bounds',
)
PATHS['engineering-openqasm-gate-check'] = path_rule(
    'engineering-check', 'engineering-openqasm-gate', '--engineering-openqasm-gate-check', [
        ('src/interchange/mod.rs', ['pub mod engineering_openqasm_gate;']),
        ('src/interchange/engineering_openqasm_gate.rs', ['compare_serialized_with_kernel']),
        ('src/interchange/execution_view/finite/engineering_openqasm_gate.rs', [
            'engineering-openqasm-gate-request', 'gate-tape']),
        ('src/bin/qleisli/engineering.rs', [
            'Some("compare-openqasm3-gate") => return super::engineering_openqasm_gate::run(args)']),
        ('src/bin/qleisli/engineering_openqasm_gate.rs', [
            'engineering_resource_counts', 'target_artifact_sha256']),
        ('lean-kernel/Protocol/EngineeringOpenQasmGate.lean', [
            'def decode ', 'ordered-sequential-two-v1', 'controlled-low-selector-v1',
            'def checkRetained ', 'theorem checkRetained_bound ']),
        ('lean-kernel/Protocol/ExecutionView/CheckedEngineeringOpenQasmGate.lean', [
            'supplied.data == expected.data', 'theorem run_binding ']),
        ('lean-kernel/Protocol/ExecutionView/EngineeringOpenQasmGate.lean', [
            'engineeringOpenQasmGateRequest', 'engineeringOpenQasmGateTape', 'let idealGraph ← graph']),
        ('lean-kernel/QleisliKernel/Qirf/EngineeringOpenQasmGate.lean', [
            'def checkBlock ', 'def checkSequential ', 'def checkControlled ',
            'target.block.instructions.take request.split', 'target.block.instructions.drop request.split',
            'OperationIRMeaning.controlled ideal.val.actual']),
        ('lean/Qleisli/NativeEngineeringOpenQasmGate.lean', [
            'theorem sequential_literal_action ', 'theorem sequential_reference_bound ',
            'theorem controlled_literal_action ', 'theorem controlled_reference_bound ']),
    ], [ENGINEERING_OPENQASM_GATE_TEST,
        ('src/interop/placement.rs', 'numerically_selected_controlled_phase_requires_exact_target_check')])


NATIVE_DISPATCH = {
    '--runtime-root-check': '.runtimeRoot',
    '--qmatch-source-check': '.qmatchSource',
    '--qmatch-source-v5-check': '.qmatchSourceV5',
    '--openqasm-placement-check': '.openQasmPlacement',
    '--ordinary-root-check': '.ordinaryRoot',
    '--qirf-native': '.ordinary',
    '--qirf-r3-check': '(.finiteCoefficient .r3)',
    '--qirf-r-infty-check': '(.finiteCoefficient .rInfinity)',
    '--coefficient-check': '.coefficient',
    '--hierarchy-coefficient-check': '.hierarchyCoefficient',
    '--hierarchy-equivalence-check': '.hierarchyEquivalence',
    '--hierarchy-instrument-equivalence-check': '.hierarchyInstrumentEquivalence',
    '--hierarchy-openqasm-check': '.hierarchyOpenQasm',
    '--qirf-contract': '.contract',
    '--carrier-pure-check': '.carrierPure',
    '--engineering-openqasm-check': '.engineeringOpenQasm',
    '--engineering-openqasm-gate-check': '.engineeringOpenQasmGate',
    '--engineering-pure-check': '.engineeringPure',
    '--engineering-pure-tensor-check': '.engineeringPureTensor',
    '--qirf-engineering-instrument-native': '.engineeringInstrument',
    '--hierarchy-pending': '(.hierarchy .inspect)',
    '--hierarchy-request-pending': '(.hierarchy .request)',
    '--hierarchy-control-pending': '(.hierarchy .controlRequest)',
    '--hierarchy-fourier-pending': '(.hierarchy .fourier)',
    '--instrument-pending': '(.hierarchy .instrument)',
    '--qpe-instrument-pending': '(.hierarchy .qpeInstrument)',
    '--readout-check': '.readout',
    '--preparation-check': '.preparation',
}


# Bind each call inside the definition main reaches, not in a proof, a
# neighboring adapter or a helper that main no longer uses.
REQUEST_CALLS = {
    'lean-kernel/Cli/NativeContext.lean': {
        'runVerificationRequest': '| .ok bytes => replyFor bytes',
        'runVerificationStream': 'let (success, reply) := streamReply replyFor bytes',
        'streamReply': 'let reply := replyFor bytes',
    },
    'lean-kernel/Protocol/VerificationRequest.lean': {
        'reply': 'let (result,left) := check request',
        'check': 'let checked := (NativeContext.run request.obligation productVersion request.packet).run request.work',
    },
}


def lean_definition(code, name):
    """Read one top-level def and its indented continuation lines."""
    matches = re.findall(r'^(?:private )?def ' + re.escape(name) + r' [^\n]*(?:\n(?: [^\n]*|$))*',
                         code, re.MULTILINE)
    if len(matches) != 1:
        raise ValueError('unreviewed native dispatch definition: ' + name)
    return matches[0].strip()


def check_request_dispatch(root):
    for path, calls in REQUEST_CALLS.items():
        code = lean_code((root/path).read_text())
        for function, call in calls.items():
            lines = lean_definition(code, function).splitlines()
            if [line.strip() for line in lines].count(call) != 1:
                raise ValueError('unreviewed native dispatch call in ' + function)

    code = lean_code((root/'lean-kernel/Protocol/ExecutionView/CheckedHierarchy.lean').read_text())
    core = lean_definition(code, 'checkCore')
    arms = re.split(r'^  \| (.+) =>[ \t]*$', core, flags=re.MULTILINE)
    if arms[1::2] != list(HIERARCHY_CHECKS):
        raise ValueError('unreviewed hierarchy checkCore branches')
    for arm, body in zip(arms[1::2], arms[2::2]):
        calls = re.findall(r'^    let checked ← structural \((\S+) ', body, re.MULTILINE)
        if calls != [HIERARCHY_CHECKS[arm]]:
            raise ValueError('unreviewed hierarchy checkCore call in ' + arm)


def check_native_dispatch(root):
    """Review Main imports and open scope, QLR1 request calls and dispatch.

    Bind flag ↔ Mode, Mode → checker and hierarchy arm → structural checker.

    This recognizes one explicit source shape, not arbitrary Lean semantics.
    Extra clauses (including aliases without `--`), accepting defaults and
    changed adapters require review even if source digests were refreshed.
    """
    def require(value, message):
        if not value:
            raise ValueError(message)

    text = (root/'lean-kernel/Protocol/NativeContext.lean').read_text()

    def equations(header, end):
        require(text.count(header) == 1 and text.count(end) == 1,
                'unreviewed native mode table structure')
        body = text.split(header, 1)[1].split(end, 1)[0]
        return [' '.join(line.split()) for line in body.splitlines() if line.strip()]

    parsed = equations('def Mode.parse : String → Option Mode',
                       'theorem Mode.parse_name ')
    expected = [f'| "{flag}" => some {mode}' for flag, mode in NATIVE_DISPATCH.items()]
    require(len(parsed) == len(expected) + 1 and parsed[-1] == '| _ => none'
            and sorted(parsed[:-1]) == sorted(expected),
            'unreviewed native mode coverage')
    names = equations('def Mode.name : Mode → String',
                      'def Mode.parse : String → Option Mode')
    expected = [f'| {mode.removeprefix("(").removesuffix(")")} => "{flag}"'
                for flag, mode in NATIVE_DISPATCH.items()]
    require(sorted(names) == sorted(expected), 'unreviewed native mode names')

    # Match all checker equations, including the inner hierarchy mode.
    check = lean_definition(lean_code(text), 'check')
    expected = """
def check : (mode : Mode) → ByteArray → CheckM (Value mode)
  | .finiteCoefficient paradigm => checkFinite paradigm
  | .coefficient => CheckedCoefficient.run
  | .hierarchyCoefficient => CheckedHierarchyCoefficient.run
  | .hierarchyEquivalence => CheckedHierarchyEquivalence.run
  | .hierarchyInstrumentEquivalence => CheckedHierarchyInstrumentEquivalence.run
  | .hierarchyOpenQasm => CheckedHierarchyOpenQasm.run
  | .ordinary => Native.ordinary
  | .contract => Native.contract
  | .hierarchy mode => Native.hierarchy mode
  | .engineeringPure => CheckedEngineeringPure.run
  | .engineeringPureTensor => CheckedEngineeringPureTensor.run
  | .engineeringInstrument => Native.engineeringInstrument
  | .engineeringOpenQasm => CheckedEngineeringOpenQasm.run
  | .engineeringOpenQasmGate => CheckedEngineeringOpenQasmGate.run
  | .readout => readout
  | .preparation => preparation
  | .carrierPure => CheckedCarrier.run
  | .ordinaryRoot => CheckedOrdinaryRoot.run
  | .runtimeRoot => CheckedRuntimeRoot.run
  | .qmatchSource => CheckedQmatch.run
  | .qmatchSourceV5 => CheckedQmatchV5.run
  | .openQasmPlacement => fun bytes => do
    return ⟨bytes,← CheckedQmatchV5.PlacementPacket.check bytes⟩
"""
    require(check == expected.strip(), 'unreviewed native dispatch checker table')

    main = lean_code((root/'lean-kernel/Main.lean').read_text())
    expected = """
import Protocol.ExecutionView.CheckedContract
import Protocol.ExecutionView.CheckedCaller
import Protocol.ExecutionView.CheckedHierarchy
import Protocol.ExecutionView.Contracts
import Cli.NativeContext
import Cli.Validity
import Cli.Hierarchical
import Cli.EngineeringPure
import Cli.EngineeringPureTensor
import Cli.EngineeringInstrument
import Cli.EngineeringOpenQasm
import Protocol.Product
import Protocol.ExecutionView.CheckedFinite
import Protocol.ExecutionView.CheckedQmatch
import Protocol.ExecutionView.QmatchV5
import Protocol.NativeContext.Bindings
open QleisliKernel in
def main (args : List String) : IO UInt32 :=
  Cli.runWith Protocol.VerificationRequest.reply args
"""
    require(main.split() == expected.split(), 'unreviewed native dispatch entry point')
    check_request_dispatch(root)

    def dispatch_body(path, header, end):
        source = (root/path).read_text()
        require(source.count(header) == 1, 'unreviewed native dispatch structure')
        body = source.split(header, 1)[1]
        require(body.count(end) == 1 and not body.split(end, 1)[1].strip(),
                'unreviewed native dispatch structure')
        body = body.split(end, 1)[0]
        # Ignore only complete comment lines; keep flag literals intact.
        return textwrap.dedent('\n'.join(line for line in body.splitlines()
                                         if not line.lstrip().startswith('--'))).strip()

    body = dispatch_body('lean-kernel/Cli/NativeContext.lean',
                         'def runWith (replyFor : ByteArray → Protocol.NativeContext.Reply) (args : List String) : IO UInt32 :=',
                         'end QleisliKernel.Cli')
    expected = """
      match args with
      | ["--verify-request"] => runVerificationRequest replyFor
      | ["--verify-request-stream"] => runVerificationStream replyFor
      | [artifact, requirement] =>
        if (Protocol.NativeContext.Mode.parse artifact).isSome then usage
        else run artifact requirement
      | ["--phase-layout", artifact, requirement] => runPhaseLayout artifact requirement
      | ["--layout-dag", artifact, requirement] => runLayoutDag artifact requirement
      | ["--layout", artifact, requirement] => runLayout artifact requirement
      | ["--phase-dag", artifact, requirement] => runDag artifact requirement
      | _ => usage
    """
    require(body == textwrap.dedent(expected).strip(), 'unreviewed native dispatch adapter')
    return set(NATIVE_DISPATCH)


for _id, _mode, _parser, _check, _test in [
    ('readout-component', '--readout-check', 'parseReadout', 'Readout.check', ('scripts/test_hierarchical_readout.py', 'test_native_branches')),
    ('preparation-component', '--preparation-check', 'parsePreparation', 'Preparation.check', ('scripts/test_hierarchical_preparation.py', 'test_zero_reference')),
]:
    PATHS[_id] = path_rule('lean-component', _id, _mode, [
        ('lean-kernel/Protocol/NativeContext.lean', [f'Protocol.Hierarchical.{_parser}', f'Hierarchical.{_check}']),
    ], [_test])


# Public source permissions and actual native artifact effects remain distinct.
# These ordinary regressions exercise existing routes; no new native mode or
# acceptance authority is introduced by the public-effect API migration (#355).
for _path, _tests in {
    'ordinary-acceptance': [
        'public_observe_identity_retains_actual_unitary_raw_and_same_module_precision',
        'classical_public_interface_body_replacement_keeps_both_source_paths_stable',
        'explicit_pure_labels_never_hide_observation_reset_or_discard',
    ],
    'contract-acceptance': [
        'internal_pure_contract_remains_usable_under_broader_public_provider_bounds',
        'dormant_external_observe_obligations_cannot_reuse_an_internal_pure_pair',
    ],
    'sized-proposal': [
        'external_quantum_annotation_needs_are_fixed_by_the_public_contract',
        'provider_cache_order_keeps_external_isometry_bounds_and_actual_raw_separate',
        'host_selected_public_providers_use_public_bounds_even_when_unused',
    ],
}.items():
    PATHS[_path]['tests'].extend(
        {'path': 'tests/public_effects.rs', 'test': name} for name in _tests)


# Closed finite instances, dormant controls and the narrow zero-basis adapter
# bind to existing reviewed routes. Local computed equations use the existing
# native leaf gate; their public provenance views issue no fresh acceptance.
for _path, _extension in {'ordinary-acceptance': {'source_bindings': [{'path': 'src/frontend/check/plans/body_statics.rs',
                                              'markers': ['fn original_body_static',
                                                          'locals.original_table_is(owner, '
                                                          'table)']},
                                             {'path': 'src/frontend/compile/instances.rs',
                                              'markers': ['fn prepare_instance(',
                                                          'pub bodies: [BodyState; 4]',
                                                          'pub finite_transform: bool',
                                                          'conditional_naturals',
                                                          'fn enter_instance(']},
                                             {'path': 'src/frontend/compile/instances/bindings.rs',
                                              'markers': ['fn bind_source_instance_partial(',
                                                          'fn evaluate_source_static(']},
                                             {'path': 'src/frontend/compile/instances/provider.rs',
                                              'markers': ['fn materialize_instance(',
                                                          'fn materialize_finite_transform(',
                                                          'fn instance_body_profile(',
                                                          'self.check_dormant_instance',
                                                          'BodyState::Ready',
                                                          'match &self.instances[record].bodies[profile]',
                                                          'operations::ProviderRoot::of(&body)',
                                                          'cached.comparison_work(&body)',
                                                          '!cached.same_artifact(&body)']},
                                             {'path': 'src/frontend/compile/operations.rs',
                                              'markers': ['ProviderRoot::of(program)',
                                                          'op.comparison_work(program)',
                                                          '!self.providers[&cache].same_artifact(&self.checked[&key])',
                                                          'std::ptr::eq(cached, actual)',
                                                          'cached.chunks_exact(8)',
                                                          'cached.remainder() == actual.remainder()',
                                                          'cached.zip(actual).all']},
                                             {'path': 'src/frontend/compile/lower/operations.rs',
                                              'markers': ['fn call_instance(',
                                                          'check_dormant_instance']},
                                             {'path': 'src/frontend/compile/lower/statics.rs',
                                              'markers': ['fn static_branch(', 'fn static_fold(']},
                                             {'path': 'src/frontend/compile/lower/runtime_transforms.rs',
                                              'markers': ['fn runtime_transform(',
                                                          'ResolvedUse::Local',
                                                          'BodyStaticKind::Operation']}],
                         'tests': [{'path': 'tests/general_static_runtime.rs',
                                    'test': 'original_basis_instances_keep_unit_empty_register_bit_and_word_distinct'},
                                   {'path': 'tests/general_static_runtime.rs',
                                    'test': 'static_fold_initializes_once_and_uses_original_index_in_selected_arm'},
                                   {'path': 'tests/general_static_runtime.rs',
                                    'test': 'direct_symbolic_counts_and_specialized_adjoint_retain_exact_phase'},
                                   {'path': 'tests/general_static_runtime.rs',
                                    'test': 'concrete_fold_index_calls_recheck_bound_ctrl_inside_their_empty_callee_fold'},
                                   {'path': 'tests/general_static_runtime.rs',
                                    'test': 'outer_zero_repetition_does_not_hide_an_invalid_inner_count'},
                                   {'path': 'tests/general_static_runtime.rs',
                                    'test': 'classical_static_headers_keep_their_existing_source_contract'},
                                   {'path': 'tests/dormant_primitive_access.rs',
                                    'test': 'dormant_primitive_x_refuses_at_its_original_action_like_a_direct_call'},
                                   {'path': 'src/frontend/compile/instances/tests.rs',
                                    'test': 'closed_provider_reuses_issued_identity_only_for_the_same_fresh_native_body'},
                                   {'path': 'src/frontend/compile/instances/tests.rs',
                                    'test': 'closed_provider_keeps_distinct_raw_and_typed_root_profiles'},
                                   {'path': 'src/frontend/compile/instances/tests.rs',
                                    'test': 'generic_provider_rechecks_the_requested_body_profile'},
                                   {'path': 'tests/selected_runtime_execution.rs',
                                    'test': 'selected_qmatch_keeps_controlled_permutations_after_evidence_preparation'},
                                   {'path': 'src/frontend/compile/dormant/tests.rs',
                                    'test': 'inactive_carry_checks_bound_ops_with_the_actual_original_nat_owner_type'},
                                   {'path': 'src/frontend/check/plans/body_statics/tests.rs',
                                    'test': 'posttransfer_access_rejects_a_different_checked_collection_with_identical_ids'}]},
 'sized-proposal': {'source_bindings': [{'path': 'src/frontend/specialize/lower/zero_basis.rs',
                                         'markers': ['fn classify(',
                                                     'fn needs_replay(',
                                                     'fn validate_call_event(',
                                                     'fn validate(proposal:']},
                                        {'path': 'src/frontend/specialize/lower/preservation.rs',
                                         'markers': ['fn validate_pure_definition(',
                                                     'fn pure_root(',
                                                     'fn reserve_pure_trace(']}],
                    'tests': [{'path': 'src/frontend/specialize/lower/zero_basis/tests.rs',
                               'test': 'zero_basis_maps_preserve_distinct_empty_atoms_and_native_owner_obligations'},
                              {'path': 'src/frontend/specialize/lower/zero_basis/tests.rs',
                               'test': 'a_native_valid_extra_scalar_cannot_use_an_unchanged_zero_interval_as_source_evidence'},
                              {'path': 'src/frontend/specialize/lower/zero_basis/tests.rs',
                               'test': 'pure_atomic_helpers_bind_their_original_child_root_and_complete_caller_frame'},
                              {'path': 'src/frontend/specialize/lower/zero_basis/tests.rs',
                               'test': 'original_source_obligations_survive_omitted_interval_and_pure_trace_tables'},
                              {'path': 'src/frontend/specialize/lower/zero_basis/tests.rs',
                               'test': 'zero_basis_composition_retains_intervals_and_nonzero_tables_keep_profile_refusal'},
                              {'path': 'src/frontend/specialize/lower/preservation/isometry_tests.rs',
                               'test': 'zero_basis_preparation_keeps_exact_phase_reference_and_physical_initialization'}]},
 'contract-acceptance': {'source_bindings': [{'path': 'src/frontend/compile/lower/dormant_access.rs',
                                              'markers': ['fn check_action(', 'fn refuse(']},
                                             {'path': 'src/frontend/compile/lower/computed_phase.rs',
                                              'markers': ['fn computed_phase_proposal(',
                                                          'fn computed_unitary_leaf(',
                                                          'fn computed_canonical_witness(',
                                                          'finite_leaf::check_with_kernel',
                                                          'SourceUnitaryEquation::bind',
                                                          'fn '
                                                          'computed_canonical_transport_bound(']}],
                         'tests': [{'path': 'tests/dormant_primitive_access.rs',
                                    'test': 'dormant_zero_width_primitive_actions_each_require_a_fresh_native_request'},
                                   {'path': 'tests/computed_derived_source.rs',
                                    'test': 'ordinary_z_t_and_unrelated_wrappers_use_native_normalization'},
                                   {'path': 'tests/computed_derived_source.rs',
                                    'test': 'scalar_on_the_zero_predicate_is_preserved_on_unit_data'},
                                   {'path': 'tests/computed_derived_source.rs',
                                    'test': 'non_diagonal_and_false_meaning_and_outer_reference_are_refused'},
                                   {'path': 'tests/computed_derived_source.rs',
                                    'test': 'expanded_unit_phase_chain_reports_its_source_work_limit'},
                                   {'path': 'src/frontend/compile/lower/computed_phase.rs',
                                    'test': 'native_normalization_rejects_same_relative_phase_with_wrong_global_scalar'},
                                   {'path': 'tests/computed_derived_source.rs',
                                    'test': 'compact_205_unit_phase_actions_bind_complete_body_to_exact_emitted_use'},
                                   {'path': 'tests/computed_derived_source.rs',
                                    'test': 'consecutive_proposal_chunks_compose_in_source_order'},
                                   {'path': 'src/frontend/compile/lower/computed_phase.rs',
                                    'test': 'canonical_transport_bound_covers_all_eight_actions_and_u32_ids'},
                                   {'path': 'src/frontend/compile/lower/computed_phase.rs',
                                    'test': 'native_canonical_witness_refuses_altered_use_and_owner_frame'}]},
 'checked-views': {'source_bindings': [{'path': 'src/interchange/finite_leaf.rs',
                                        'markers': ['pub struct SourceUnitaryEquation',
                                                    'pub fn implementation(&self) -> '
                                                    '&CheckedUnitaryLeaf',
                                                    'pub fn specification(&self) -> '
                                                    '&CheckedUnitaryLeaf',
                                                    'pub fn names(&self)',
                                                    'pub fn sources(&self)']},
                                       {'path': 'src/interchange/native.rs',
                                        'markers': ['pub fn source_computed_normalizations(']}],
                   'tests': []}}.items():
    PATHS[_path]['source_bindings'].extend(_extension['source_bindings'])
    PATHS[_path]['tests'].extend(_extension['tests'])
PATHS['checked-views']['boundaries'].extend(['source', 'finite-leaf'])

# Inert original-source closure and storage accounting; no new native mode or proof claim.
for _path, _extension in {'ordinary-acceptance': {'source_bindings': [{'path': 'src/frontend/compile/sources.rs',
                                              'markers': ['pub(super) fn retained_sources(',
                                                          'fn root(',
                                                          'original_table_is(key, table)',
                                                          'fn operation(',
                                                          'origin.equation.source_view()',
                                                          'fn raw(',
                                                          'expected != source.source']},
                                             {'path': 'src/frontend/compile/operations.rs',
                                              'markers': ['self.retained_sources(module, span, '
                                                          '&roots, bindings, &[program.raw()])?']},
                                             {'path': 'src/frontend/compile/lower/function_contract.rs',
                                              'markers': ['&[implementation, specification, '
                                                          'caller]',
                                                          'RetainedIdentity::interned(']}],
                         'tests': [{'path': 'src/frontend/compile/sources.rs',
                                    'test': 'original_closure_keeps_nat_meaning_and_inactive_edges_but_not_unused_imports'},
                                   {'path': 'src/frontend/compile/sources.rs',
                                    'test': 'local_operation_shadow_does_not_retain_its_global_diagnostic_candidate'},
                                   {'path': 'src/frontend/compile/sources.rs',
                                    'test': 'foreign_equal_shaped_lexical_origin_is_not_a_current_source_root'},
                                   {'path': 'tests/source_snapshots.rs',
                                    'test': 'unrelated_large_sources_do_not_become_ordinary_gate_dependencies'},
                                   {'path': 'tests/function_contracts.rs',
                                    'test': 'observing_contract_receipts_keep_each_original_caller_module'},
                                   {'path': 'tests/repair_diagnostics.rs',
                                    'test': 'snapshot_limit_errors_explain_the_retained_sources'},
                                   {'path': 'tests/cli_sampling.rs',
                                    'test': 'cli_new_default_has_an_explicit_legacy_escape'}]},
 'contract-acceptance': {'source_bindings': [{'path': 'src/frontend/compile/operations/pure.rs',
                                              'markers': ['self.retained_sources(module, span, '
                                                          '&roots, bindings, &[body.raw()])?',
                                                          'let origin = Arc::new(PureOrigin {']},
                                             {'path': 'src/frontend/compile/lower/computed_phase.rs',
                                              'markers': ['let sources = '
                                                          'self.compiler.retained_sources(',
                                                          '&self.bindings,']}],
                         'tests': [{'path': 'tests/source_snapshots.rs',
                                    'test': 'bound_pure_actual_retains_its_original_source_through_a_generic_provider'}]},
 'checked-views': {'source_bindings': [{'path': 'src/contract/function.rs',
                                        'markers': ['pub(crate) enum SourceView',
                                                    'pub(crate) struct SourceSnapshot',
                                                    'RetainedIdentity::Interned',
                                                    'budget.charge_source_row(row)?']},
                                       {'path': 'src/contract/exact.rs',
                                        'markers': ['pub(crate) fn charge_source_row(',
                                                    'Arc::ptr_eq(seen, row)',
                                                    'self.source_rows.push(Arc::clone(row))']},
                                       {'path': 'src/interchange/pure_leaf.rs',
                                        'markers': ['pub fn sources(&self)',
                                                    'self.sources.exposed()']},
                                       {'path': 'src/interchange/mod.rs',
                                        'markers': ['fn evidence_fields(',
                                                    'for (path, text) in snapshot.iter()',
                                                    'pub(crate) fn function_snapshot_key(']},
                                       {'path': 'src/interchange/execution_view/finite.rs',
                                        'markers': ['fn sources(',
                                                    'for (path, text) in sources.iter()',
                                                    'w.sources(identity.2)']}],
                   'tests': [{'path': 'src/contract/function.rs',
                              'test': 'overlapping_interned_closures_charge_shared_rows_once_without_exposing_copies'},
                             {'path': 'src/contract/function.rs',
                              'test': 'interned_source_storage_preserves_native_snapshot_and_proposal_bytes'},
                             {'path': 'src/interchange/execution_view/finite/tests.rs',
                              'test': 'identity_storage_views_preserve_exact_qdv_bytes_and_source_order'},
                             {'path': 'tests/source_snapshots.rs',
                              'test': 'shared_receipts_keep_exact_bindings_and_outlive_source_changes'}]}}.items():
    PATHS[_path]['source_bindings'].extend(_extension['source_bindings'])
    PATHS[_path]['tests'].extend(_extension['tests'])


def boundary_paths(boundary):
    return sorted(name for name, rule in PATHS.items() if boundary in rule['boundaries'])


def boundary_status(boundary):
    categories = {PATHS[name]['classification'] for name in boundary_paths(boundary)}
    statuses = {'native-execution' if category in {'native-acceptance', 'native-hierarchy-check'} else
                'engineering-check' if category == 'engineering-check' else
                'lean-component' if category == 'lean-component' else 'untrusted-host'
                for category in categories}
    return next(iter(statuses)) if len(statuses) == 1 else 'mixed-boundary'


# Reviewed routes; source loading and simulation cannot mint accepted handles.
# Completed zero-width source composites retain explicit source/witness faults.
# These are regression references; presence is not native validation or proof.
PATHS['sized-proposal']['tests'].extend([
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests.rs',
         test='named_zero_basis_transforms_retain_all_original_empty_owner_intervals'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests.rs',
         test='preparation_operation_retains_its_explicit_hierarchy_refusal'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests.rs',
         test='zero_repetitions_bind_the_original_child_and_literal_count'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests.rs',
         test='native_valid_identity_cannot_replace_the_original_zero_repeat_child_root'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests.rs',
         test='native_valid_direction_and_polarity_changes_remain_different_source_actions'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests/composite_tests.rs',
         test='all_original_composite_constructors_retain_structural_table_dependencies'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests/composite_tests.rs',
         test='native_valid_other_constructor_trees_cannot_replace_the_original_source'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests/composite_tests.rs',
         test='native_execution_preserves_composite_full_phase_with_an_untouched_reference'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests/composite_tests.rs',
         test='original_composites_keep_distinct_zero_width_arrow_endpoints'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests/native_source_tests.rs',
         test='checked_finite_overrides_keep_actual_bytes_and_each_original_zero_interval'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests/native_source_tests.rs',
         test='a_zero_repeat_override_cannot_erase_its_original_dormant_source_child'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests/native_source_tests.rs',
         test='reference_meaning_override_retains_both_original_raw_and_actual_receipt_wrapper'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests/native_source_tests.rs',
         test='reference_override_compares_complete_nested_receipt_snapshots_after_native_decode'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests/native_source_tests.rs',
         test='checked_source_witness_cannot_move_to_a_fresh_equal_shaped_source_collection'),
    dict(path='src/frontend/specialize/lower/zero_basis/transform_tests/native_source_tests.rs',
         test='retained_witness_ceiling_rejects_before_extending_the_existing_aggregate'),
])


# Exact final target-word bindings; existence is not native validation.
_terminal_foreign_sources = {'src/interop/profile.rs': ['let mut normalization_barriers = [false; MAX_GATES + 1];',
                            '| RawOp::LiftBasis { .. }',
                            'normalization_barriers[circuit.gates.len()] = true;',
                            'super::export::finish(&mut circuit, &mut expansion, '
                            '&normalization_barriers)?;'],
 'src/interop/export.rs': ['pub(super) fn finish(',
                           'let compaction = expansion.normalizations.terminal(circuit, barriers)?;',
                           'let phase_boundaries = fold_phases(circuit, &compaction.remap(barriers));', '!barriers[*index] && next.wires == op.wires'],
 'src/interop/export/normalization.rs': ['pub(super) fn terminal(',
                                         'if circuit.gates.len() > MAX_GATES || circuit.qubits > '
                                         'MAX_QUBITS {',
                                         '.charge(circuit.gates.len() + 1)',
                                         'if barriers[index + 1] || barriers[index + 2] {',
                                         'terminal_candidate(&circuit.gates[index..index + 3])?',
                                         'self.check(&window, &replacement)?;',
                                         'let mut original = std::mem::take(&mut '
                                         'circuit.gates).into_iter().enumerate();',
                                         'fn terminal_candidate(',
                                         'let mapped = |op: &GateOp| -> Result<CircuitStep, '
                                         'InteropError> {\n'
                                         '        let mut step = op.gate.step();',
                                         '|| word[0].wires != word[1].wires',
                                         '|| word[0].wires != word[2].wires']}
for _source in PATHS['foreign-export']['source_bindings']:
    _source['markers'].extend(_terminal_foreign_sources.get(_source['path'], []))
PATHS['foreign-export']['tests'].extend(
    dict(path=_path, test=_test) for _path, _test in [('src/interop/export/normalization.rs',
  'final_target_windows_retain_axes_order_and_nonpure_barriers'),
 ('src/interop/export/normalization.rs',
  'final_target_equation_failure_retains_the_original_gates'),
 ('src/interop/export/normalization.rs',
  'final_target_native_equations_share_full_receipts_and_preserve_all_columns'),
 ('tests/interop.rs', 'ordinary_inlined_hzh_exports_literal_x_across_pure_raw_steps'),
 ('tests/interop.rs', 'final_target_window_does_not_cross_fresh_preparation')])

# Source preparation replay follows the same original typed hierarchy used by the native request.
_sized_original_preparation = {'path': 'src/frontend/specialize/lower/zero_basis/transform_tests.rs',
 'test': 'preparation_operation_retains_its_explicit_hierarchy_refusal'}
if PATHS['sized-proposal']['tests'].count(_sized_original_preparation) != 1:
    raise ValueError('reviewed old preparation refusal is missing or duplicated')
PATHS['sized-proposal']['tests'][PATHS['sized-proposal']['tests'].index(_sized_original_preparation)] = {'path': 'src/frontend/specialize/lower/zero_basis/transform_tests.rs',
 'test': 'forward_preparation_operation_retains_its_original_source_interval'}
_sized_source_extensions = {
    'src/frontend/specialize/lower.rs': [
        'pub fn source_trace_graph(&self) -> &[u8] {\n        &self.graph',
        'pub fn source_events(&self) -> &[SourceEvent] {\n        &self.events',
        'pub fn initialization_moves(&self) -> &[InitializationMove] {\n        &self.moves',
        'checked.reconstruction().payload() != self.payload()',
        '!checked.is_instrument() || checked.payload() != self.payload()',
        'zero_basis::validate(self)?;\n        preservation::validate(self)',
        'if forward_isometry && !zero_basis::materialized_without_repeat(operation)? {',
    ],
    'src/frontend/specialize/lower/compact.rs': [
        'pub(super) fn compact_export(',
        'premises,\n            )?',
    ],
    'src/frontend/specialize/qpe.rs': ['("fourier_order", numbers([forward]))'],
    'src/frontend/specialize/lower/zero_basis.rs': [
        'pub(super) fn materialized_without_repeat(',
        'pub(super) fn validate_constructor_operation(',
        'operations::validate_bound(proposal, event, operation, defs, adjoint)',
        'if materialized_constructors {',
    ],
    'src/frontend/specialize/lower/zero_basis/operations.rs': [
        'pub(super) fn validate_bound(',
        'matcher.bound(operation, id, &before, &after, adjoint, 0)',
    ],
    'src/frontend/specialize/lower/preservation.rs': [
        'Some((&children[0], true))',
        'materialized zero-basis repetition lacks its original dormant child transport',
    ],
    'src/interchange/hierarchical.rs': ['pub(crate) fn checker(&self) -> &Path {\n        &self.checker'],
}
for _path, _markers in _sized_source_extensions.items():
    _bindings = [row for row in PATHS['sized-proposal']['source_bindings'] if row['path'] == _path]
    if len(_bindings) > 1:
        raise ValueError('duplicate source binding')
    if _bindings:
        _bindings[0]['markers'].extend(_markers)
    else:
        PATHS['sized-proposal']['source_bindings'].append(dict(path=_path, markers=_markers))
PATHS['sized-proposal']['tests'].extend(
    dict(path=_path, test=_test) for _path, _test in [('src/frontend/specialize/lower/zero_basis/transform_tests.rs',
  'public_isometry_repetition_retains_its_effect_refusal'),
 ('src/frontend/specialize/lower/zero_basis/transform_tests.rs',
  'materialized_unitary_repetition_before_preparation_retains_its_profile_refusal'),
 ('tests/sized_source.rs', 'ordinary_fourier_keeps_each_source_and_its_original_graph'),
 ('tests/sized_source.rs', 'reordered_fourier_roots_and_inverses_preserve_native_phase_and_reference'),
 ('tests/derived_gate_source.rs', 'bundled_fixed_fourier_keeps_positive_exact_coefficients_after_gate_migration'),
 ('src/interchange/hierarchical/runtime.rs',
  'all_native_modes_retain_invoked_canonical_paths_after_alias_and_target_moves')])

ROUTES = {'raw': ('tests/native_paths.rs', 'raw_exports_conversions_and_native_reports_share_the_original_byte_gate'), 'contract': ('tests/semantic_contracts.rs', 'primitive_evidence_preserves_exact_phase'), 'function': ('tests/function_evidence.rs', 'checks_two_raw_functions_and_retains_their_full_snapshots'), 'qirf': ('tests/native_paths.rs', 'raw_exports_conversions_and_native_reports_share_the_original_byte_gate'), 'finite-leaf': ('tests/finite_leaf.rs', 'reconstruct_hadamard_in_both_formats_and_bind_complete_bytes'), 'source': ('scripts/test_source_kernel.py', 'test_native_body_rejection_blocks_every_action_that_selects_it'), 'foreign': ('scripts/test_interop_native.py', 'test_all_actions_formats_use_real_native_checker'), 'native-components': ('tests/hierarchical_host.rs', 'native_request_binds_reindexed_shared_powers_and_exact_meaning_bytes'), 'hierarchy-inspect': ('tests/hierarchical_host.rs', 'native_request_binds_reindexed_shared_powers_and_exact_meaning_bytes'), 'execution': ('tests/sampling.rs', 'stochastic_samples_match_independent_bell_and_reset_feedback_contracts'), 'readout-component': ('scripts/test_hierarchical_readout.py', 'test_native_branches'), 'preparation-component': ('scripts/test_hierarchical_preparation.py', 'test_zero_reference'), 'instrument-composition': ('tests/hierarchical_host.rs', 'native_instrument_binds_all_stages_and_reconstructs_finite_obligations'), 'hierarchy-execution': ('tests/hierarchical_execution.rs', 'small_source_clients_match_independent_complex_reference_branches'), 'sized-source-proposal': ('tests/sized_source.rs', 'rust_source_proposals_check_natively_and_preserve_small_system_coefficients'), 'named-qpe-components': ('tests/hierarchical_qpe_host.rs', 'native_qpe_instrument_binds_provider_phase_hadamards_and_all_boundaries'), 'source-edition-configuration': ('tests/review_v021.rs', 'grouped_imports_expand_to_existing_leaves_with_docs_spans_and_resolution'), 'lean-finite-component-v024': ('tests/semantic_contracts.rs', 'primitive_evidence_preserves_exact_phase'), 'qirf-native-v028': ('tests/native_paths.rs', 'native_report_retains_the_exact_artifact_request_and_reconstructed_program'), 'qirf-native-v029': ('tests/native_acceptance.rs', 'native_handles_execute_bell_and_feedback_without_legacy_receipts')}
ROUTES['engineering-pure'] = ('src/interchange/engineering_pure/tests.rs',
                             'native_bound_retains_original_bodies_and_zero_stays_engineering')
ROUTES['engineering-instrument'] = ('src/interchange/engineering_instrument/tests.rs',
                                   'native_nonzero_and_zero_reports_keep_original_bytes_and_engineering_status')
ROUTES['engineering-pure-tensor'] = ('src/interchange/engineering_pure_tensor/tests.rs',
                                    'native_tensor_composes_component_bounds_without_parent_frobenius')

ROUTES['engineering-openqasm'] = ('src/interchange/engineering_openqasm/tests.rs', 'native_checks_actual_backend_target_bytes_against_an_original_ideal_and_zero_stays_engineering')
ROUTES['engineering-openqasm-gate'] = ENGINEERING_OPENQASM_GATE_TEST
ROUTES['source-edition-configuration'] = ('tests/editions.rs', 'qrate_selection_retains_its_exact_manifest_without_reselecting_later_edits')
ROUTES['finite-carrier'] = ('src/interchange/native/carrier/tests.rs',
                            'original_carrier_body_source_and_logical_phase_are_bound')
ROUTES['ordinary-result'] = ('tests/ordinary_nominal_execution.rs',
                            'actual_source_record_enum_and_match_keep_correlated_result_storage')
ROUTES['runtime-result'] = ('tests/selected_runtime_execution.rs',
                            'source_keeps_mixed_inputs_nominal_quantum_types_and_original_input_order')
ROUTES['qmatch-component'] = ('src/interchange/native/qmatch/tests.rs',
                            'fresh_native_mode_checks_independent_views_and_all_original_substitutions')


PATHS['ordinary-acceptance']['source_bindings'].extend([
    dict(path='src/frontend/compile/mod.rs', markers=[
        'impl Project {', 'pub fn check_report_with_kernel(', 'pub fn compile_with_kernel(',
        'kernel.edition() != project.edition()']),
    dict(path='src/interchange/native.rs', markers=[
        'pub fn selected(edition: Edition)', 'pub fn new(executable: impl AsRef<Path>, edition: Edition)',
        'program.edition() != self.edition']),
])
PATHS['source-configuration']['source_bindings'].append(dict(
    path='src/frontend/specialize.rs', markers=[
        'pub fn edition(', 'pub fn module_manifest(', 'SourceFileSelection::select(&path)',
        '"manifest changed during source loading"', '"mixed captured constitutional editions"']))
PATHS['source-configuration']['tests'].append(dict(
    path='tests/editions.rs', test='retained_project_checks_the_captured_manifest_without_later_reselection'))
PATHS['foreign-export']['source_bindings'].extend([
    dict(path='python/qleisli/__init__.py', markers=[
        'def __init__(self, executable=None, *, edition,', 'edition: str',
        'if selected != self.edition:', 'f"--expect-edition={selected}"',
        'f"--edition={selected}"', 'edition=self.edition']),
    dict(path='src/bin/qleisli/interop.rs', markers=[
        '"--expect-edition="', 'project.edition()', 'expected_edition',
        'interop::export_llq(program)', 'super::artifacts::write_new(path, text.as_bytes())']),
])
PATHS['foreign-export']['tests'].extend([
    dict(path='scripts/test_interop_native.py', test='test_source_edition_expectation_never_overrides_the_manifest'),
    dict(path='scripts/test_interop_native.py', test='test_python_source_program_keeps_captured_manifest_context'),
    dict(path='scripts/test_python_host.py', test='test_edition_is_required_concrete_and_never_selected_by_process'),
    dict(path='scripts/test_python_host.py', test='test_source_expectation_and_raw_selection_are_distinct_arguments'),
])

# Reviewed qmatch/recheck source bindings. Frontend preparation is untrusted;
# the small coherent slice uses the existing whole encoded native equation.
# These markers admit no new mode, proof scope or source-preservation claim.
PATHS['ordinary-acceptance']['source_bindings'].extend([
    dict(path='src/interchange/native.rs', markers=[
        'pub fn check_program(',
        '.check_retained_program(program, context.mode(), context.scope())',
        'fn check_program_execution(',
        '.check_retained_program(program, context.mode(), Scope::Execution)',
        'program.native.subject.exact_work_limit,',
        'let graph = match mode', '"--runtime-root-check" => {',
        'program.execution_view_description()?',
        'let retained = AcceptedProgram {',
        '..program.clone()',
    ]),
    dict(path='src/frontend/compile/basis.rs', markers=[
        'fn prepare_classical_tables(',
        'self.deferred_nominal_tables.insert(key)',
        'fn missing_basis_reason(',
        'finite tables require closed built-in basis types',
    ]),
    dict(path='src/frontend/parser.rs', markers=[
        'fn quantum_match(',
        'QuantumLabel::Ordinal(ordinal)',
        'QuantumLabel::Variant(self.variant_value(name, self.pos))',
        'ExprKind::QuantumMatch',
    ]),
    dict(path='src/frontend/ast.rs', markers=['pub enum CoherentArm {', 'Operation(StaticOp),',
        'Block(Box<Block>),', 'pub struct QuantumMatchArm {', 'pub body: CoherentArm,']),
    dict(path='src/frontend/check/body/quantum_matching.rs', markers=[
        'fn qmatch_labels(',
        'fn qmatch(',
        'self.coherent_arm(&arm.body, &selection.target, target_basis, scope)?;',
        'self.qmatch_operation(operation, basis, target.span, scope)?;',
        'access(&checked, Access::Controlled, operation.span)',
        'inline coherent arm body must be unitary',
        'self.obligation(span, ObligationKind::TransformedMeaning, scope)?',
    ]),
    dict(path='src/frontend/check/body/operations.rs', markers=[
        'if let StaticOpKind::Name(name) = &operation.kind {\n            return self.target_operation(name, basis, operand_span, scope);',
        'let checked = self.operation_with(\n            operation,\n            scope,\n            OperationMode {\n'
        '                arrows: true,\n                ..OperationMode::ENDO',
        'let input_matches = normalize::equivalent(\n            &checked.basis,\n            basis,\n'
        '            &scope.context,\n            operation.span,',
        'normalize::expect(\n            checked.output(),\n            basis,\n            &scope.context,\n            operation.span,',
    ]),
    dict(path='src/frontend/specialize/projection.rs', markers=[
        'source::ExprKind::QuantumMatch(_)',
        'qmatch requires independently checked coherent lowering and typed native transport',
    ]),
])
PATHS['ordinary-acceptance']['tests'].extend([
    dict(path='src/interchange/native/recheck_tests.rs',
         test='recheck_retains_original_request_interface_and_graph_allocations'),
    dict(path='src/interchange/native/recheck_tests.rs',
         test='recheck_rejects_divergent_retained_graph_and_metadata'),
    dict(path='src/interchange/native/carrier/tests.rs',
         test='recheck_refuses_private_carrier_handle_without_ordinary_fallback'),
    dict(path='src/frontend/compile/lower/nominal/tests/table_preparation.rs',
         test='measured_tri_survives_actual_classical_table_preparation'),
    dict(path='src/frontend/compile/lower/nominal/tests/table_preparation.rs',
         test='actual_basis_expression_still_refuses_a_deferred_nominal_function'),
    dict(path='src/frontend/compile/lower/nominal/tests/table_preparation.rs',
         test='original_nominal_preparation_and_table_deferral_grant_no_native_handles'),
    dict(path='src/frontend/parser/quantum_match_tests.rs',
         test='quantum_match_preserves_written_labels_operations_and_original_spans'),
    dict(path='src/frontend/parser/quantum_match_tests.rs',
         test='convenience_patterns_and_unbraced_dynamic_arms_are_rejected'),
    dict(path='src/frontend/check/body/quantum_matching/tests.rs',
         test='original_enum_identity_survives_aliases_and_rejects_alias_duplicates'),
    dict(path='src/frontend/check/body/quantum_matching/tests.rs',
         test='later_arms_are_checked_after_a_generic_provider_and_public_effect_annotations'),
    dict(path='src/frontend/check/body/quantum_matching/tests.rs',
         test='successful_common_checking_cannot_open_selected_native_transport'),
])
PATHS['contract-acceptance']['source_bindings'].extend([
    dict(path='lean-kernel/Protocol/NativeContract.lean',
         markers=['def permitsWide ', 'def checkAllowance ', 'QleisliKernel.Qirf.PureLeaf.workLimit domain codomain']),
    dict(path='lean-kernel/QleisliKernel/Qirf/PureLeaf.lean',
         markers=['def workLimit ', 'min work exactWorkLimit', 'reconstruct_execution ']),
    dict(path='lean-kernel/QleisliKernel/Raw/BranchFunction.lean',
         markers=['def reconstructSingleChecked ', 'theorem reconstructSingle_execution ',
                  'Exact.Matrix.compose_identity_left', 'Exact.Matrix.compose_identity_right']),
])
PATHS['contract-acceptance']['tests'].append(
    dict(path='tests/pure_leaf.rs',
         test='eight_bit_dense_pure_leaf_checks_the_complete_matrix_with_forty_million_work'))

PATHS['contract-acceptance']['source_bindings'].extend([
    dict(path='src/interchange/pure_leaf.rs', markers=[
        'pub struct CheckedPureReplacement', 'pub fn check_pure_replacement(',
        'self.rechecking_pure_source(source)?', 'source_boundary.domain() != output_boundary.domain()',
        'check_with_kernel(&kernel, output, output_boundary, meaning, budget)?']),
    dict(path='src/interchange/native/contracts.rs', markers=[
        'leaf.describe(program.execution_view_graph())', 'Self::check_subject_bound(', 'expected.as_deref()',
        'checked.imported.program.retained_request = RetainedRequest::Leaf(Arc::new(leaf))',
        'view::complete(request, graph, None)']),
    dict(path='src/interchange/native.rs', markers=[
        'let RetainedRequest::Leaf(request) = &program.retained_request',
        'request.describe(program.execution_view_graph())?']),
    dict(path='lean-kernel/QleisliKernel/Qirf/PureLeaf.lean', markers=[
        'theorem Postcondition.same_requested_operator', 'sourceCheck.equation.trans outputCheck.equation.symm']),
    dict(path='src/frontend/compile/lower/quantum_match.rs', markers=[
        'fn lift_arm(',
        'fn block_meaning(',
        'fn check_native(',
        'let checked = kernel.check_encoded(circuit, &required)',
        'budget.charge(checked.exact_work())?',
        'selector_bits + target_bits > MAX_SECTOR_BITS',
        'pub(super) fn quantum_match(',
        'Access::Controlled,',
    ]),
])
PATHS['contract-acceptance']['tests'].extend([
    dict(path='src/interchange/native/recheck_tests.rs',
         test='finite_contract_recheck_keeps_unitary_and_rectangular_requests'),
    dict(path='src/interchange/native/recheck_tests.rs',
         test='exact_pure_replacement_rechecks_both_originals_and_preserves_global_phase'),
    dict(path='src/frontend/compile/lower/quantum_match/tests.rs',
         test='native_full_circuit_refuses_phase_polarity_reference_axis_and_arm_faults'),
    dict(path='tests/static_semantics.rs',
         test='qmatch_four_written_order_sectors_preserve_low_axes_and_exact_phase'),
    dict(path='tests/static_semantics.rs',
         test='qmatch_bit_agrees_with_qif_and_preserves_an_arbitrary_reference_axis'),
    dict(path='tests/static_semantics.rs',
         test='qmatch_singleton_selectors_keep_distinct_zero_width_owners_and_scalar_phase'),
    dict(path='tests/static_semantics.rs',
         test='qmatch_conjugation_does_not_require_controlled_basis_change'),
    dict(path='tests/static_semantics.rs',
         test='qmatch_actual_arm_provider_must_satisfy_its_independent_meaning'),
    dict(path='tests/static_semantics.rs',
         test='qmatch_keeps_full_target_tuple_tree_with_zero_width_children'),
])

PATHS['openqasm-placement'] = path_rule(
    'lean-component', 'foreign', '--openqasm-placement-check', [
        ('src/bin/qleisli/interop.rs', ['Some("--resources") if !resources', 'interop::export_openqasm3_classified(program, resources)',
            'interop::OpenQasmExportError::Project(_)', 'failure("project", error.to_string())']),
        ('src/interop/mod.rs', ['pub fn export_openqasm3_with_resources(', 'pub fn export_openqasm3_classified(',
            'openqasm_with_resources(program)',
         'placement::checked_resources(program, text.as_bytes(), &alignment, &intervals)?']),
        ('src/interop/placement.rs', ['fn workspace_intervals(', 'enum Match', 'pub(super) fn encode(',
            'pub(super) fn checked_resources', 'check_openqasm_placement(target, &alignment.encode())',
            'OpenQasmExportError::Project(failure.error)', 'program.workspace_specialization_origin(operation, steps)']),
        ('src/interchange/native/openqasm_placement.rs', ['qmatch_v5::complete_bound(',
            'self.execution_view_graph(),', 'self.artifact(),', 'placement checking requires the original request bytes',
            'Kernel::encode_subject(', 'b"QTP1"', 'Mode::OpenQasmPlacement.argument()', 'Scope::Execution',
            'fn located_rejection(', 'operations - start']),
        ('lean-kernel/Protocol/NativeContext.lean', ['if placement : mode = .openQasmPlacement then',
            'CheckedQmatchV5.PlacementPacket.check bytes', 'value.2.target.circuit.counts',
            '.workspacePlacementRestoration dirty start count',
            'guard (requestedProduct == productVersion) .version\n      let checked ← check .openQasmPlacement bytes']),
        ('lean-kernel/Protocol/NativeContext/Bindings.lean',
            ['theorem run_openqasm_placement_binding ', 'theorem run_openqasm_placement_resources ']),
        ('lean-kernel/Protocol/ExecutionView/CheckedQmatchV5.lean',
            ['let source ← CheckedQmatchV5.runWith .shared parts.source', 'theorem Checked.target_counts ',
             'theorem Checked.covers_workspace_peak ']),
    ], [('tests/interop.rs', 'terminal_export_realizes_source_clean_and_dirty_workspaces'),
        ('tests/interop.rs', 'terminal_workspace_resource_report_replays_named_scopes_with_caller_spectators'),
        ('tests/interop.rs', 'terminal_workspace_resource_report_tracks_bits_register_axes'),
        ('src/interop/placement.rs', 'native_rejects_swapped_workspace_and_spectator_wires'),
        ('src/interop/placement.rs', 'dirty_target_rejection_locates_the_specialized_body'),
        ('src/interop/placement.rs', 'workspace_zero_width_owner_keeps_the_exact_target_word_and_counts'),
        ('src/interchange/native/openqasm_placement.rs',
         'only_a_context_bound_nonempty_raw_interval_locates_a_workspace_rejection')])

ROUTES['coefficient-paradigm'] = (
    'tests/rinf_scalar.rs', 'native_coefficient_admission_uses_the_canonical_phase_level')
ROUTES['hierarchy-coefficient'] = (
    'tests/selected_source_cli.rs', 'selected_hierarchy_admits_the_same_textbook_qft_under_two_domains')

PATHS['coefficient-membership'] = path_rule(
    'lean-component', 'coefficient-paradigm', '--coefficient-check', [
        ('src/interchange/native/coefficient.rs', [
            'pub fn check_coefficient(', 'pub fn check_coefficient_inclusion(']),
        ('lean-kernel/Protocol/ExecutionView/CheckedCoefficient.lean', [
            'input.scope = .inspection', 'checkInclusion source target', 'theorem run_binding ']),
        ('lean-kernel/QleisliKernel/CoefficientParadigm.lean', [
            'decodeBytes wire', 'def checkInclusion ', 'source.scalar.terms = target.scalar.terms']),
    ], [ROUTES['coefficient-paradigm'],
        ('tests/rinf_scalar.rs', 'native_coefficient_inclusion_binds_both_exact_operands')])

# R_infty membership (tag 1) uses the wide reader and retains every valid legacy member.
PATHS['rinf-membership-wide'] = path_rule(
    'lean-component', 'coefficient-paradigm', '--coefficient-check', [
        ('src/interchange/native/coefficient.rs', ['pub fn check_coefficient(']),
        ('lean-kernel/Protocol/ExecutionView/CheckedCoefficient.lean', [
            'return .wideAdmission wire (← (admitRInfinity wire).mapError scalarError)']),
        ('lean-kernel/QleisliKernel/CoefficientParadigm.lean', [
            'def admitRInfinity ', 'match decoded : Wide.decodeWideBytes wire with',
            'theorem admitRInfinity_retained ', 'theorem admitRInfinity_complete ']),
        ('lean-kernel/QleisliKernel/RInfScalar.lean', [
            'def decodeWideBytes ', 'theorem decodeWideBytes_eq_decodeBytes ',
            'theorem decodeBytes_capacity_of_wide ', 'theorem decodeWideBytes_eq_ok_iff ']),
    ], [('tests/rinf_scalar.rs', 'native_rinf_membership_uses_the_wide_profile_directly'),
        ('tests/rinf_scalar.rs', 'native_r3_and_inclusion_keep_the_word_limit_for_wide_keys')])

# Tag 3 is the check-only phase-computation obligation under the existing phase meaning
# (#823 D2, D17). The compiler sends it before executing R_infty phases.
PATHS['phase-computation'] = path_rule(
    'lean-component', 'coefficient-paradigm', '--coefficient-check', [
        ('src/interchange/native/coefficient.rs', ['pub(crate) fn check_phase_computation(']),
        ('src/interchange/hierarchical/execution.rs', [
            'work.paradigm == Some(CoefficientParadigm::RInfinity)', 'fn check_exact_phase(',
            'checker.check_phase_computation(numerator, exponent, inverse, &wire)?']),
        ('lean-kernel/Protocol/ExecutionView/CheckedCoefficient.lean', [
            'def readPhase ', 'if input.original[0]! == 3 then runPhase input.original',
            '"phase-computation"', 'theorem phaseComputation_exact ']),
        ('lean-kernel/QleisliKernel/RInfScalar/PhaseComputation.lean', [
            'def verify ', 'theorem verify_ok ', 'theorem verify_complete ']),
        ('lean-kernel/QleisliKernel/RInfScalar/WidePhase.lean', ['def checkedPhase ']),
    ], [('tests/rinf_scalar.rs', 'native_phase_computation_admits_the_exact_adjoint'),
        ('tests/rinf_scalar.rs', 'native_phase_computation_refuses_wrong_or_oversized_requests')])

PATHS['hierarchy-coefficient-admission'] = path_rule(
    'native-hierarchy-check', 'hierarchy-coefficient', '--hierarchy-coefficient-check', [
        ('src/interchange/hierarchical.rs', [
            'pub fn check_against_native_in_paradigm(', 'pub fn check_r3_inclusion_native(',
            'pub fn check_instrument_native_in_paradigm(',
            'execution: Ok(Arc::clone(execution))',
            'self.check_prepared_hierarchy(prepared, decoded, controls, coefficient)',
            'self.check_prepared_instrument(prepared, decoded, coefficient)']),
        ('lean-kernel/Protocol/ExecutionView/CheckedHierarchyCoefficient.lean', [
            'selection input.original', 'input.scope = .execution',
            'CheckedHierarchy.Modes.checkMode profile.mode',
            'coreAdmitted obligation.input hierarchy.core = true', 'theorem run_binding ']),
    ], [ROUTES['hierarchy-coefficient'],
        ('tests/rinf_scalar.rs', 'hierarchy_r3_inclusion_rechecks_the_live_source_context'),
        ('tests/rinf_scalar.rs', 'native_instrument_checks_exact_circuit_request_and_typed_inclusion'),
        ('src/interchange/hierarchical/equivalence.rs',
         'hierarchy_inclusion_checks_the_retained_pure_and_instrument_views')])

PATHS['hierarchy-equivalence'] = path_rule(
    'native-hierarchy-check', 'hierarchy-coefficient',
    '--hierarchy-equivalence-check --hierarchy-instrument-equivalence-check', [
        ('src/interchange/hierarchical/equivalence.rs', [
            'pub fn check_exact_equivalence_native', 'comparison_side(source)?',
            'comparison_side(output)?', 'instrument_side(source)?', 'instrument_side(output)?',
            'bridge::decode_instrument(checked.payload(), request)?', 'checked.execution()?.view(&[])?',
            'native_context::parse(reply, self.edition, mode, scope)?']),
        ('lean-kernel/Protocol/ExecutionView/CheckedHierarchyEquivalence.lean', [
            'CheckedHierarchy.Modes.checkMode .request input.original input.view true',
            'CheckedHierarchyCoefficient.coreAdmitted paradigm result.core',
            'SparseControlAccess.action HierarchicalFinite.readLeaf packet.artifact',
            'SparseControlAccess.checkEqual source.action output.action',
            'theorem run_binding ']),
        ('lean-kernel/Protocol/ExecutionView/CheckedHierarchyInstrumentEquivalence.lean', [
            'checkMode .instrument input.original input.view true',
            'CheckedHierarchyCoefficient.coreAdmitted paradigm inspected.core',
            'geometry source.packet.request = geometry output.packet.request',
            'Readout.requestedAxes request.readout',
            'SparseControlAccess.checkEqual source.action output.action',
            'theorem run_binding ']),
        ('lean-kernel/Protocol/NativeContext/Bindings.lean', [
            'theorem run_hierarchy_equivalence_binding ',
            'theorem run_hierarchy_instrument_equivalence_binding ']),
        ('lean-kernel/QleisliKernel/Hierarchical/SparseControlAccess.lean', [
            'evaluate evaluation (readLeaf leaf) artifact Limits.maxDepth entry',
            'theorem compose_reference ',
            'source.signature = output.signature', 'chargeComparison output']),
    ], [('src/interchange/hierarchical/equivalence.rs',
         'compared_hierarchies_use_exact_sparse_coefficients_and_original_views'),
        ('src/interchange/hierarchical/equivalence.rs',
         'instrument_comparison_binds_ordered_readout_and_original_views'),
        ('src/frontend/specialize/qpe.rs',
         'standard_fourier_preserves_the_exact_observing_estimation_operator'),
        ('src/frontend/specialize/qpe.rs',
         'ordinary_precision_four_matches_the_named_instrument_exactly')])

PATHS['hierarchy-openqasm-realization'] = path_rule(
    'native-hierarchy-check', 'hierarchy-coefficient', '--hierarchy-openqasm-check', [
        ('src/bin/qleisli/source_plan/options.rs', [
            'result.command == "check"', 'result.openqasm_target = Some(OpenQasmTarget',
            'result.ir_profile = IrProfile::Hierarchy']),
        ('src/bin/qleisli/source_plan.rs', [
            'proposal.validate_pure_source_steps(&checked)?',
            'openqasm_realization(&kernel, &checked, target)?',
            'kernel.check_openqasm_gate_realization_native(source, &bytes, target.limits)?',
            'super::digest::sha256(checked.target())']),
        ('src/interchange/hierarchical/realization.rs', [
            'pub fn check_openqasm_gate_realization_native', 'comparison_side(source)?',
            'pair_frame(&header, &payload, target)?',
            'native_context::parse(reply, self.edition, mode, scope)?']),
        ('lean-kernel/Protocol/ExecutionView/CheckedHierarchyOpenQasm.lean', [
            'checkSide input.source input.paradigm', 'checkBlock input.target input.limits',
            'circuitMatrix [] (circuit target.ports target.instructions)',
            'SparseControlAccess.fromFinite actual',
            'SparseControlAccess.checkEqual source.action action.val', 'theorem run_binding ']),
        ('lean-kernel/Protocol/NativeContext/Bindings.lean', [
            'theorem run_hierarchy_openqasm_resources ',
            'block.counts.within decision.value.input.limits = true']),
    ], [('src/interchange/hierarchical/realization/tests.rs',
         'exact_openqasm_realization_binds_the_actual_gate_word_and_counts'),
        ('tests/selected_source_cli.rs',
         'selected_openqasm_target_checks_exact_action_and_the_actual_target_costs')])

# R_infty membership selects the metered wide arithmetic. C1 and C3 cannot be restated
# outside their module (private readLeaf and compose), so their statement text is bound here.
PATHS['rinf-control-wide'] = path_rule(
    'native-hierarchy-check', 'hierarchy-coefficient', '--hierarchy-coefficient-check', [
        ('lean-kernel/Protocol/ExecutionView/CheckedHierarchyCoefficient.lean', [
            'def Obligation.arithmetic ', '| .membership .rInfinity => .wide',
            'input.graph true obligation.arithmetic']),
        ('lean-kernel/Protocol/ExecutionView/CheckedHierarchy.lean', [
            'native (core.extra sparseCoefficients arithmetic)']),
        ('lean-kernel/QleisliKernel/Hierarchical/SparseControlAccess.lean', [
            'inductive Arithmetic ', 'else RInfScalar.Wide.checkedMul a b',
            'exactWork (Exact.charge (productSurcharge left right))',
            'exactWork (Exact.charge (conjugateSurcharge value.val.terms))',
            'checked (RInfScalar.Wide.checkedConj value.val)',
            'theorem compose_reference ', 'theorem check_bound {arithmetic : Arithmetic}',
            '(evaluate (evaluation arithmetic) (readLeaf leaf) artifact Limits.maxDepth request.root)',
            'referenceEntry left right (index / right.cols) (index % right.cols) arithmetic']),
        ('lean-kernel/QleisliKernel/RInfScalar/WidePhase.lean', [
            'def reflectionWork ', 'def phaseProductWork ']),
    ], [('tests/selected_source_cli.rs',
         'selected_rinf_control_uses_wide_keys_for_membership'),
        ('tests/rinf_scalar.rs', 'native_rinf_control_wide_step_reaches_the_later_view_comparison'),
        ('tests/rinf_scalar.rs', 'native_large_phases_require_the_explicit_sparse_scope')])

PATHS['finite-coefficient-selection'] = path_rule(
    'native-acceptance', 'qirf source sized-source-proposal',
    '--qirf-r3-check --qirf-r-infty-check', [
        ('lean-kernel/Protocol/NativeContext.lean', [
            'checkFinite paradigm', 'finite_admitted paradigm', 'theorem check_finite_binding ']),
        ('lean-kernel/Protocol/VerificationRequest.lean', [
            'let some ⟨obligation, finiteSelection⟩ := readSelector name',
            'supportsFiniteSelection mode = true',
            'check request', 'some request.selector', 'theorem finite_binding ',
            'finiteAdmitted .r3 scalar ∧ finiteAdmitted .rInfinity scalar',
            'request.includesR3 ∧ decision.scope = .inspection',
            'theorem ordinary_caller_inclusion_binding ', 'CheckedCaller.finite_binding _ _ _ _ _ _ _ compared',
            'theorem contract_inclusion_binding ', 'CheckedContract.check_binding _ _ _ _ _',
            'CheckedCaller.contract_binding _ _ _ _ _ _ _']),
        ('src/interchange/native_context.rs', [
            "argument.split_once('+')", 'base.supports_finite_selection()', 'fields[4] != mode.argument()',
            'mode.selection == Some(FiniteChoice::IncludeR3) && scope == Scope::Inspection']),
        ('src/interchange/native.rs', [
            'VerificationMode::new(Mode::parse(mode)?, subject.finite_selection)?',
            '.rechecking(context)?', 'decision.context.finite_paradigm()',
            'pub fn check_r3_inclusion(', 'Some(FiniteChoice::IncludeR3)',
            '(Scope::Caller, Scope::Caller, Some(origin)) => Some(origin)',
            'caller: caller.cloned()']),
        ('src/interchange/native/binding.rs', [
            'caller: caller.map(|origin| origin.parts())',
            '.bind_with_caller(native, caller.cloned())']),
        ('src/bin/qleisli/interop.rs', [
            'kernel.with_coefficient_paradigm(paradigm.unwrap_or(DEFAULT_COEFFICIENT_PARADIGM))',
            'let kernel = selected_kernel(project.edition())?', '.compile_entry_with_related(&kernel)', 'load(format, root, &selected_kernel(edition)?)?',
            'let coefficient = program.coefficient_paradigm()', 'with_coefficient_paradigm(result, coefficient)']),
        ('src/interchange/process.rs', ['sha256(&request)', 'strip_prefix(frame.as_bytes())']),
    ], [('tests/cli_json.rs', 'project_and_raw_commands_report_the_lean_selected_coefficient_domain'),
        ('tests/selected_source_cli.rs', 'selected_raw_uses_the_native_coefficient_selection_through_execution'),
        ('tests/cli_json.rs', 'interop_checks_every_input_under_the_selected_exact_paradigm'),
        ('src/interchange/native/runtime.rs', 'finite_reply_requires_the_same_obligation_and_selected_domain'),
        ('src/interchange/native/runtime.rs', 'process_failures_never_fall_back_or_wait_beyond_the_deadline'),
        ('src/interchange/native/recheck_tests.rs', 'recheck_uses_the_original_coefficient_domain'),
        ('src/interchange/native/recheck_tests.rs', 'finite_inclusion_rechecks_the_live_source_and_keeps_its_exact_view'),
        ('src/interchange/native/recheck_tests.rs', 'finite_inclusion_rechecks_the_original_caller_and_nonempty_aliases'),
        ('src/interchange/native/recheck_tests.rs', 'finite_contract_recheck_keeps_unitary_and_rectangular_requests')])

# Main passes the same VerificationRequest.reply to the one-shot and
# streaming adapters. Each request checks the parsed obligation and packet.
for _rule in PATHS.values():
    if _rule['native_modes']:
        _rule['source_bindings'].extend(
            dict(path=path, markers=list(calls.values())) for path, calls in REQUEST_CALLS.items())
        _rule['source_bindings'].extend([
            dict(path='lean-kernel/Protocol/NativeContext.lean', markers=[
                'def run ', 'guard (requestedProduct == productVersion) .version\n'
                '  let input ← lift (Packet.read bytes)\n'
                '  let value ← check mode bytes\n'
                '  guard (decide (scope mode value = input.scope)) .packet\n'
                '  return ⟨input.edition,input.scope,value⟩',
                'theorem run_binding ', 'theorem run_edition ', 'def Mode.status ',
                '"qleisli.native-result 3",mode.status,toString decision.edition.code,productVersion']),
            dict(path='lean-kernel/Protocol/ExecutionView/Packet.lean', markers=[
                'def header ', 'bytes.extract 0 4 != "QLV3".toUTF8',
                'else if u32 bytes 4 != 2026 then .error .edition', 'theorem read_edition ']),
        ])
        _rule['tests'].extend([
            dict(path='src/interchange/native_context.rs',
                 test='every_mode_requires_its_own_explicit_context_and_claim_class'),
            dict(path='src/interchange/native_context.rs',
                 test='failures_have_no_success_context_and_legacy_frames_never_fall_back'),
        ])
    if any(mode not in {'--readout-check', '--preparation-check'}
           for mode in _rule['native_modes']):
        _rule['source_bindings'].append(dict(path='src/interchange/native_context.rs', markers=[
            'pub(super) struct CheckedContext', 'pub(super) fn parse(',
            'fields[1] != mode.base.status()', 'fields[2] != edition.as_str()',
            'fields[3] != env!("CARGO_PKG_VERSION")', 'fields[4] != mode.argument()',
            'fields[5] != scope.name()', '!mode.base.permits(scope)',
        ]))

for _id, _binding in {
    'qmatch-check': 'run_qmatch_binding',
    'qmatch-v5-check': 'run_qmatch_v5_binding',
    'ordinary-result-check': 'run_typed_ordinary_binding',
    'runtime-result-check': 'run_typed_runtime_binding',
    'carrier-check': 'run_carrier_binding',
    'source-carrier-check': 'run_carrier_binding',
    'ordinary-acceptance': 'run_ordinary_root_safe',
    'contract-acceptance': 'run_contract_binding',
    'hierarchy-inspect': 'run_hierarchy_binding',
    'hierarchy-request': 'run_hierarchy_binding',
    'hierarchy-control': 'run_hierarchy_binding',
    'hierarchy-fourier': 'run_hierarchy_binding',
    'hierarchy-instrument': 'run_hierarchy_binding',
    'hierarchy-qpe': 'run_hierarchy_binding',
    'engineering-pure-check': 'run_engineering_pure_binding',
    'engineering-instrument-check': 'run_engineering_instrument_binding',
    'engineering-pure-tensor-check': 'run_engineering_tensor_binding',
    'engineering-openqasm-check': 'run_engineering_target_binding',
    'engineering-openqasm-gate-check': 'run_engineering_gate_binding',
    'readout-component': 'run_readout_binding',
    'preparation-component': 'run_preparation_binding',
}.items():
    PATHS[_id]['source_bindings'].append(dict(
        path='lean-kernel/Protocol/NativeContext/Bindings.lean', markers=['theorem ' + _binding + ' ']))


ROW_SECTIONS = (('group', 'groups'), ('boundary', 'boundaries'))


def surface_bindings(inventory):
    """The reviewed public structure behind each coverage row, by `group:ID` or `boundary:ID`.

    A group row binds its VM22 group record, its sources, its constructors and
    the capacities whose source it holds. Each source binds its path and Rust
    public surface (named declarations, function signatures and qualifiers,
    explicit trait impl headers, public fields, re-exports, static/constant
    signatures and capacity constants). Sources without inventoried Rust
    function signatures also bind their full digest. A boundary row binds
    its VM22 boundary record.
    """
    groups = {group['id']: dict(group=group, sources=[], constructors=[], capacities=[])
              for group in inventory['groups']}
    if len(groups) != len(inventory['groups']):
        raise ValueError('duplicate VM22 group')

    def member(group):
        if group not in groups:
            raise ValueError(f'unknown VM22 group: {group}')
        return groups[group]

    source_groups = {}
    for row in inventory['sources']:
        source_groups[row['path']] = row['group']
        source = dict(path=row['path'], surface=row['surface'])
        if not row['surface'] or not row['surface']['functions']:
            source['sha256'] = row['sha256']
        member(row['group'])['sources'].append(source)
    for enum in inventory['enums']:
        for tag, constructor in enum['members'].items():
            member(constructor['group'])['constructors'].append(
                dict(path=enum['path'], name=enum['name'], tag=tag, declaration=constructor['declaration']))
    for capacity in inventory['capacities']:
        if capacity['source'] not in source_groups:
            raise ValueError(f'capacity source is not an inventoried source: {capacity["source"]}')
        member(source_groups[capacity['source']])['capacities'].append(capacity)

    def digest(value):
        return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    bindings = {f'group:{key}': digest(value) for key, value in groups.items()}
    boundaries = {f'boundary:{row["id"]}': digest(row) for row in inventory['boundaries']}
    if len(boundaries) != len(inventory['boundaries']):
        raise ValueError('duplicate VM22 boundary')
    return bindings | boundaries


def stale_rows(data, inventory):
    """Coverage rows whose bound public structure differs from the inventory."""
    bindings = surface_bindings(inventory)
    return [f'{kind}:{row["id"]}' for kind, section in ROW_SECTIONS for row in data[section]
            if row.get('surface_sha256') != bindings.get(f'{kind}:{row["id"]}')]


def bind_rows(data, inventory, rows):
    """Bind the named reviewed rows, and only those, to the current inventory."""
    bindings, stale = surface_bindings(inventory), set(stale_rows(data, inventory))
    present = {f'{kind}:{row["id"]}' for kind, section in ROW_SECTIONS for row in data[section]}
    unknown = sorted(set(rows) - present)
    if unknown:
        raise ValueError('not a VM29 coverage row: ' + ', '.join(unknown))
    current = sorted(set(rows) - stale)
    if current:
        raise ValueError('VM29 coverage row is already bound: ' + ', '.join(current))
    for kind, section in ROW_SECTIONS:
        for row in data[section]:
            key = f'{kind}:{row["id"]}'
            if key in rows:
                if key not in bindings:
                    raise ValueError(f'VM29 coverage row has no VM22 entry: {key}')
                row['surface_sha256'] = bindings[key]
    return data


def check(root, data=None, inventory=None):
    data = read_json(root, COVERAGE) if data is None else data
    inventory = read_json(root, INVENTORY) if inventory is None else inventory
    def require(value, message):
        if not value:
            raise ValueError(message)
    require(data['format'] == 'qleisli.vm29-coverage' and data['version'] == 3, 'unknown coverage format')
    require(data['authority'] == 'Lean' and data['external_schemas_enabled'] is False,
            'production acceptance is Lean-only; schemas remain disabled')
    require(data['migration'] == {
        'decision': 'https://github.com/MGYamada/Qleisli/issues/276',
        'target_version': '0.2.9', 'target_authority': 'Lean',
        'status': 'single-lean-acceptance-implemented', 'soundness_target': '0.5.0',
        'cutover_criteria': sorted(CUTOVER),
    }, 'unreviewed migration decision or completion claim')
    publication = json.loads((root/PUBLICATION).read_text())
    require(publication['release'] == '0.2.9' and publication['status'] == 'published and verified'
            and publication['source']['commit'] == PUBLISHED_COMMIT,
            'published baseline no longer matches its immutable release record')
    product_version = tomllib.loads((root/'Cargo.toml').read_text())['package']['version']
    require(data['validation'] == {
        'published_baseline': dict(version='0.2.9', status='published and verified',
                                   record=PUBLICATION, source_commit=PUBLISHED_COMMIT),
        'current_development': dict(version=product_version, status='unpublished',
                                    validation='separate current-tree checks; no inherited release certification'),
        'proof_status': 'S05-C1-C5 open; no constitutional guarantee discharged by this inventory',
    }, 'publication, current development and proof status must remain separate')
    require('surface_sha256' not in data, 'VM29 coverage binds its surface per row')
    groups = {g['id'] for g in inventory['groups']}
    rows = data['groups']
    require(len(rows) == len(groups) and {r['id'] for r in rows} == groups, 'missing, duplicate or extra coverage group')
    boundaries = {b['id']: b for b in inventory['boundaries']}
    entries = data['boundaries']
    require(len(entries) == len(boundaries) and {r['id'] for r in entries} == set(boundaries), 'missing, duplicate or extra public boundary')
    stale = stale_rows(data, inventory)
    require(not stale, 'public surface changed; review VM29 coverage rows ' + ', '.join(stale) +
            ', then bind each with python3 scripts/check_production_coverage.py --rebind ROW')
    for row in rows + entries:
        require(row['status'] in {'untrusted-host', 'lean-component', 'native-execution', 'mixed-boundary',
                                 'engineering-check'}, 'unknown migration status')
        if row['id'] == 'qraii-local-exit':
            require(row['status'] == 'untrusted-host', 'qRAII proposal search cannot authorize execution')
        if row['id'] == 'analysis-observation':
            require(row['status'] == 'untrusted-host', 'draft analyses must keep their untrusted-host status')
        require((row['status'] == 'engineering-check') == (row['id'] in {
            'engineering-pure', 'engineering-instrument', 'engineering-pure-tensor', 'engineering-openqasm',
            'engineering-openqasm-gate'}),
                'engineering-only status must remain separate from exact production acceptance')
        require(isinstance(row['blocker'], str) and row['blocker'].strip(), 'missing explicit migration blocker')
        require(set(row['proof_gates']) == GATES, 'incomplete proof obligations')
        require(set(row['cutover_gates']) == CUTOVER, 'incomplete legacy-removal criteria')
        require(bool(row['evidence']), 'missing coverage evidence')
        for name in row['evidence']:
            path = (root/name).resolve()
            require(path.is_relative_to(root.resolve()) and path.is_file() and 'docs-old' not in path.parts,
                    'missing or retired coverage evidence: ' + name)
    require(set(ROUTES) == set(boundaries), 'unreviewed public boundary route')
    require({boundary for rule in PATHS.values() for boundary in rule['boundaries']} == set(boundaries),
            'public boundary missing detailed route classification')
    # Native routes share many test files. Scan each file once per check,
    # keeping mutated test sources visible on the next call.
    names = cache(test_names)
    paths = data['paths']
    require(len(paths) == len(PATHS) and {row['id'] for row in paths} == set(PATHS),
            'missing, duplicate or extra production path')
    for row in paths:
        rule = PATHS[row['id']]
        require({key: row[key] for key in rule} == rule, 'unreviewed production path classification or binding: ' + row['id'])
        for key in ('entry_path', 'checked_artifact', 'checker', 'proof_scope', 'gaps'):
            require(isinstance(row.get(key), str) and row[key].strip(), 'missing production path scope: ' + row['id'])
        if row['id'] == 'contract-acceptance':
            require({key: row[key] for key in CONTRACT_PROOF} == CONTRACT_PROOF,
                    'unreviewed native-contract proof scope')
        if row['id'] in {'carrier-check', 'source-carrier-check'}:
            require({key: row[key] for key in FINITE_CARRIER_PROOF} == FINITE_CARRIER_PROOF,
                    'unreviewed finite-carrier proof scope')
        if row['id'] == 'ordinary-result-check':
            require({key: row[key] for key in ORDINARY_RESULT_PROOF} == ORDINARY_RESULT_PROOF,
                    'unreviewed ordinary-result proof scope')
        if row['id'] == 'runtime-result-check':
            require({key: row[key] for key in RUNTIME_RESULT_PROOF} == RUNTIME_RESULT_PROOF,
                    'unreviewed runtime-result proof scope')
        if row['id'] == 'qmatch-check':
            require({key: row[key] for key in QMATCH_PROOF} == QMATCH_PROOF,
                    'unreviewed qmatch-component proof scope')
        if row['id'] == 'qmatch-v5-check':
            require({key: row[key] for key in QMATCH_V5_PROOF} == QMATCH_V5_PROOF,
                    'unreviewed qmatch v5 proof scope')
        if row['id'] == 'engineering-pure-check':
            require({key: row[key] for key in ENGINEERING_PURE_PROOF} == ENGINEERING_PURE_PROOF,
                    'unreviewed engineering-pure proof scope')
        if row['id'] == 'engineering-instrument-check':
            require({key: row[key] for key in ENGINEERING_INSTRUMENT_PROOF} == ENGINEERING_INSTRUMENT_PROOF,
                    'unreviewed engineering-instrument proof scope')
        if row['id'] == 'engineering-openqasm-check':
            require({key: row[key] for key in ENGINEERING_OPENQASM_PROOF} == ENGINEERING_OPENQASM_PROOF,
                    'unreviewed engineering-openqasm proof scope')
        if row['id'] == 'engineering-openqasm-gate-check':
            require({key: row[key] for key in ENGINEERING_OPENQASM_GATE_PROOF} == ENGINEERING_OPENQASM_GATE_PROOF,
                    'unreviewed engineering-openqasm-gate proof scope')
        if row['id'] == 'engineering-pure-tensor-check':
            require({key: row[key] for key in ENGINEERING_PURE_TENSOR_PROOF} == ENGINEERING_PURE_TENSOR_PROOF,
                    'unreviewed engineering-pure-tensor proof scope')
        for source in rule['source_bindings']:
            path = root/source['path']
            require(path.is_file(), 'missing production source: ' + source['path'])
            text = path.read_text()
            require(all(marker in text for marker in source['markers']),
                    'production source binding changed: ' + source['path'])
        for test in rule['tests']:
            require((root/test['path']).is_file() and test['test'] in names(root/test['path']),
                    'missing production path regression: ' + test['path'] + ':' + test['test'])
    # Unknown dispatch additions/removals fail even before a public API changes.
    modes = check_native_dispatch(root)
    reviewed_modes = [mode for rule in PATHS.values() for mode in rule['native_modes']]
    require(modes == set(reviewed_modes),
            'unreviewed native mode coverage')
    for row in entries:
        require(row['entry_points'] == boundaries[row['id']]['entry_points'], 'unreviewed public entry point')
        route = ROUTES[row['id']]
        require(row['status'] == boundary_status(row['id']) and row['paths'] == boundary_paths(row['id']),
                'reviewed selected route was omitted or misclassified')
        require(row.get('selection') and row.get('legacy') == 'removed; no Rust acceptance fallback', 'selection/removal scope must be explicit')
        require(row.get('route_test') == dict(path=route[0], test=route[1]), 'unreviewed selected-path regression')
        require(route[1] in names(root/route[0]), 'missing selected-path regression')
    require(not (root/'src/verify.rs').exists() and not (root/'src/interchange/dual.rs').exists(),
            'retired Rust acceptance implementation remains')
    require({g['id'] for g in data['gates']} == GATES and len(data['gates']) == len(GATES), 'missing transfer gate')
    require(all(g['status'] == 'open' and g['acceptance'].strip() for g in data['gates']),
            'gate closure needs proof/specification review, not a metadata edit')
    check_claims(data)
    return dict(groups=len(rows), public_boundaries=len(entries),
                public_source_files=sum(bool(s['surface']) for s in inventory['sources']),
                constructor_variants=sum(len(e['members']) for e in inventory['enums']),
                authority='Lean', migration=data['migration']['status'], target_authority='Lean',
                production_paths=len(paths), native_modes=len(modes),
                published_baseline='0.2.9', development_version=product_version,
                development_status='unpublished',
                open_gates=sorted(GATES))


def main(argv=None):
    import argparse
    parser = argparse.ArgumentParser(description='Check the VM29 production coverage against the VM22 inventory.')
    parser.add_argument('--rebind', action='append', default=[], metavar='ROW',
                        help='after reviewing it, bind the stale coverage row group:ID or boundary:ID')
    args = parser.parse_args(argv)
    try:
        if args.rebind:
            data = read_json(ROOT, COVERAGE)
            check_claims(data)
            write_json(ROOT, COVERAGE, bind_rows(data, read_json(ROOT, INVENTORY), args.rebind))
        print(json.dumps(check(ROOT), indent=2))
        return 0
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
