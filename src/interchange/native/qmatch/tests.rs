//! Retained data comparison and actual fresh-boundary conformance.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::interchange::{execution_view, json};

/// These saved vectors predate required implicit-prelude lookup evidence.
/// Supply the isolated empty module in both the proposal and its independent
/// literal view, retaining the original source bytes, positions and mutations.
fn with_test_prelude(mut row: json::Value) -> json::Value {
    use json::Value::{Array, Object, String as Text};
    let Object(fields) = &mut row else {
        panic!("fixture row")
    };
    let Some(Object(artifact)) = fields.get_mut("artifact") else {
        panic!("fixture artifact")
    };
    let Some(Array(sources)) = artifact.get_mut("sources") else {
        panic!("artifact sources")
    };
    sources.push(json::Value::object([
        ("path", Text("std::prelude".into())),
        ("text", Text(String::new())),
    ]));
    if let Some(Array(view)) = fields.get_mut("view") {
        if let Some(Array(graph)) = view.get_mut(1) {
            if let Some(Array(sources)) = graph.get_mut(3) {
                sources.push(Array(vec![
                    Text("source".into()),
                    Text("std::prelude".into()),
                    Text(String::new()),
                ]));
            }
        }
    }
    row
}

fn cases() -> json::Value {
    let scalar = json::parse(include_bytes!(
        "../../../../tests/fixtures/qmatch_v030/execution-cases.json"
    ))
    .unwrap();
    let nominal = json::parse(include_bytes!(
        "../../../../tests/fixtures/qmatch_v030/nominal-execution-cases.json"
    ))
    .unwrap();
    let body = json::parse(include_bytes!(
        "../../../../tests/fixtures/qmatch_v030/body-execution-cases.json"
    ))
    .unwrap();
    let rows = scalar
        .field("cases")
        .unwrap()
        .array()
        .unwrap()
        .iter()
        .chain(nominal.field("cases").unwrap().array().unwrap())
        .chain(body.field("cases").unwrap().array().unwrap())
        .cloned()
        .map(with_test_prelude)
        .collect();
    json::Value::object([("cases", json::Value::Array(rows))])
}

fn proposal(row: &json::Value) -> (Arc<Subject>, Request) {
    let artifact = json::encode(row.field("artifact").unwrap()).unwrap();
    let request = json::encode(row.field("request").unwrap()).unwrap();
    let decoded = Request::decode(&request).unwrap();
    (
        Arc::new(Subject {
            edition: Edition::E2026,
            artifact: artifact.into(),
            request: Some(request.into()),
            checker: PathBuf::from("comparison-data-only"),
            decisions: None,
            finite_selection: None,
            exact_work_limit: crate::contract::DEFAULT_EXACT_WORK,
        }),
        decoded,
    )
}

fn expected(row: &json::Value) -> Vec<u8> {
    execution_view::encode(&execution_view::tests::vector_value(
        row.field("view").unwrap(),
    ))
    .unwrap()
}

#[test]
fn actual_retained_graph_and_caches_match_both_independent_exact_phase_views() {
    let rows = cases();
    let mut count = 0;
    let mut views = Vec::new();
    for row in rows.field("cases").unwrap().array().unwrap() {
        if !row.field("accepted").unwrap().boolean().unwrap() {
            continue;
        }
        let (subject, request) = proposal(row);
        let prepared = prepare(Arc::clone(&subject), &request).unwrap();
        assert!(Arc::ptr_eq(&subject, &prepared.subject));
        let actual = qmatch::complete(prepared.graph(), &request).unwrap();
        assert_eq!(actual, expected(row));
        let arms: usize = request.sites.iter().map(|site| site.arms.len()).sum();
        assert_eq!(prepared.decoded.evidence.len(), arms);
        assert_eq!(prepared.decoded.programs.len(), 1 + 2 * arms);
        views.push(actual);
        count += 1;
    }
    assert_eq!(count, 9);
    assert_ne!(views[0], views[1]);
    assert_ne!(views[2], views[3]);
}

#[test]
fn typed_request_and_retained_objects_participate_in_the_actual_view() {
    let rows = cases();
    let row = &rows.field("cases").unwrap().array().unwrap()[0];
    let (subject, request) = proposal(row);
    let mut prepared = prepare(subject, &request).unwrap();
    let original = qmatch::complete(prepared.graph(), &request).unwrap();
    let mut changes = Vec::new();
    let mut changed = request.clone();
    changed.positions[0].offset += 1;
    changes.push(changed);
    let mut changed = request.clone();
    changed.positions[0].start += 1;
    changes.push(changed);
    let mut changed = request.clone();
    changed.positions[0].count += 1;
    changes.push(changed);
    let mut changed = request.clone();
    changed.positions.clear();
    changes.push(changed);
    let mut changed = request.clone();
    changed.sites[0].position.offset += 1;
    changes.push(changed);
    let mut changed = request.clone();
    changed.sites[0].position.start += 1;
    changes.push(changed);
    let mut changed = request.clone();
    changed.sites[0].position.count += 1;
    changes.push(changed);
    let mut changed = request.clone();
    changed.sites.push(changed.sites[0].clone());
    changes.push(changed);
    let mut changed = request.clone();
    changed.sites[0].arms[0].controlled = 1;
    changes.push(changed);
    let mut changed = request.clone();
    changed.sites[0].arms[0].evidence = 1;
    changes.push(changed);
    let mut changed = request.clone();
    changed.sites[0].attached.inputs.swap(0, 1);
    changes.push(changed);
    let mut changed = request.clone();
    changed.sites[0].required.outputs[0].basis = vec![crate::interchange::carrier::Atom::Bits(0)];
    changes.push(changed);
    for changed in changes {
        assert_ne!(
            qmatch::complete(prepared.graph(), &changed).unwrap(),
            original
        );
    }
    prepared.derived_effect = crate::ir::Effect::Observe;
    assert_ne!(
        qmatch::complete(prepared.graph(), &request).unwrap(),
        original
    );
    prepared.derived_effect = crate::ir::Effect::Unitary;
    Arc::get_mut(&mut prepared.decoded).unwrap().sources[0]
        .1
        .push(' ');
    assert_ne!(
        qmatch::complete(prepared.graph(), &request).unwrap(),
        original
    );
}

#[test]
fn proposal_roots_do_not_relax_ordinary_reachability_or_hide_unrelated_nodes() {
    let rows = cases();
    for row in rows.field("cases").unwrap().array().unwrap() {
        let name = row.field("name").unwrap().text().unwrap();
        let (subject, request) = proposal(row);
        if name == "original-exact-i" {
            let mut budget =
                crate::contract::exact::Budget::new(crate::contract::DEFAULT_EXACT_WORK);
            assert!(
                crate::interchange::decode_subject(&subject, &mut budget)
                    .unwrap_err()
                    .message
                    .contains("unused")
            );
            assert!(prepare(subject, &request).is_ok());
        } else if matches!(
            name,
            "unrelated-original-program"
                | "wrong-original-arm-evidence"
                | "wrong-original-arm-controlled"
        ) {
            assert!(prepare(subject, &request).is_err(), "{name}");
        } else if name == "unrelated-original-source" {
            // Only the fresh original-source gate decides relevance. The
            // untrusted complete proposal grants no local acceptance handle.
            let prepared = prepare(subject, &request).unwrap();
            assert_eq!(prepared.decoded.sources.len(), 3);
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn fresh_native_mode_checks_independent_views_and_all_original_substitutions() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let rows = cases();
    for row in rows.field("cases").unwrap().array().unwrap() {
        let name = row.field("name").unwrap().text().unwrap();
        let artifact = json::encode(row.field("artifact").unwrap()).unwrap();
        let request_bytes = json::encode(row.field("request").unwrap()).unwrap();
        let request = Request::decode(&request_bytes).unwrap();
        let accepted = row.field("accepted").unwrap().boolean().unwrap();
        let subject = kernel.subject(&artifact, Some(&request_bytes)).unwrap();
        let supplied = expected(row);
        let native = Kernel::submit_subject(
            Arc::clone(&subject),
            "--qmatch-source-check",
            Some(View {
                graph: &supplied,
                caller: None,
            }),
        );
        assert_eq!(native.is_ok(), accepted, "{name}: {native:?}");
        if matches!(
            name,
            "unrelated-original-program"
                | "wrong-original-arm-evidence"
                | "wrong-original-arm-controlled"
        ) {
            let error = native.unwrap_err();
            assert!(
                matches!(error.code, "invalid_ir" | "contract"),
                "{name}: {error}"
            );
        } else if let Ok(native) = native {
            prepare(subject, &request).unwrap().bind(native).unwrap();
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn v5_checks_the_original_context_and_refuses_a_divergent_view() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let artifact =
        include_bytes!("../../../../tests/fixtures/qmatch_v030/general-meaning-artifact.json");
    let request =
        include_bytes!("../../../../tests/fixtures/qmatch_v030/general-meaning-request.json");
    let checked = kernel.check_qmatch_source_v5(artifact, request).unwrap();
    assert_eq!(checked.program().native.mode(), "--qmatch-source-v5-check");
    assert!(checked.program().qmatch_source_checked());
    assert_eq!(checked.request(), Some(request.as_slice()));
    assert!(kernel.check_qmatch_source(artifact, request).is_err());

    let subject = kernel.subject(artifact, Some(request)).unwrap();
    let typed = v5::Request::decode(request).unwrap();
    let mut prepared = prepare_context(subject, &typed).unwrap();
    Arc::get_mut(&mut prepared.decoded).unwrap().sources[0]
        .1
        .push_str("\n// different retained original bytes\n");
    let graph = qmatch_v5::complete_bound(prepared.graph(), &typed, artifact, request).unwrap();
    let error = Kernel::submit_subject(
        prepared.subject,
        "--qmatch-source-v5-check",
        Some(View {
            graph: &graph,
            caller: None,
        }),
    )
    .unwrap_err();
    assert_eq!(error.code, "decoded_view", "{error:?}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn v5_source_evidence_binds_both_encodings_and_ordered_provider_and_meaning_groups() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let artifact =
        include_bytes!("../../../../tests/fixtures/qmatch_v030/general-meaning-artifact.json");
    let request =
        include_bytes!("../../../../tests/fixtures/qmatch_v030/general-meaning-request.json");
    let original = kernel.check_qmatch_source_v5(artifact, request).unwrap();
    let retained = original.program().execution_view_graph();
    let typed = original.program().qmatch_request().unwrap();
    let view = qmatch_v5::complete_bound(retained, typed, artifact, request).unwrap();
    let check = |artifact: &[u8], request: &[u8], graph: &[u8]| {
        Kernel::submit_subject(
            kernel.subject(artifact, Some(request)).unwrap(),
            "--qmatch-source-v5-check",
            Some(View {
                graph,
                caller: None,
            }),
        )
    };
    let mut reencoded_artifact = artifact.to_vec();
    reencoded_artifact.push(b'\n');
    let mut reencoded_request = request.to_vec();
    reencoded_request.push(b'\n');
    for (body, original_request) in [
        (reencoded_artifact.as_slice(), request.as_slice()),
        (artifact.as_slice(), reencoded_request.as_slice()),
    ] {
        kernel
            .check_qmatch_source_v5(body, original_request)
            .unwrap();
        assert_eq!(
            check(body, original_request, &view).unwrap_err().code,
            "decoded_view"
        );
    }
    let mut swapped_providers = typed.clone();
    swapped_providers.context.calls[0].body.bodies.swap(0, 1);
    let mut swapped_meanings = typed.clone();
    swapped_meanings.context.calls[0].body.references.swap(0, 1);
    for changed in [swapped_providers, swapped_meanings] {
        let view = qmatch_v5::complete_bound(retained, &changed, artifact, request).unwrap();
        assert_eq!(
            check(artifact, request, &view).unwrap_err().code,
            "decoded_view"
        );
    }
    // Change only an explicit DAG row. The checked artifact, typed request
    // and ordinary execution view still describe the original program.
    for mutation in 0..3 {
        let subject = kernel.subject(artifact, Some(request)).unwrap();
        let mut prepared = prepare_context(subject, typed).unwrap();
        let dag = Arc::get_mut(&mut prepared.decoded)
            .unwrap()
            .source_evidence_dag
            .as_mut()
            .unwrap();
        match mutation {
            0 => dag.entries.swap(0, 1),
            1 => dag.entries[0].sources.clear(),
            _ => {
                let row = dag
                    .program_dependencies
                    .iter_mut()
                    .find(|row| !row.is_empty())
                    .unwrap();
                row.pop();
            }
        }
        let graph = qmatch_v5::complete_bound(prepared.graph(), typed, artifact, request).unwrap();
        assert_eq!(
            check(artifact, request, &graph).unwrap_err().code,
            "decoded_view"
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn v5_meaning_refusal_keeps_only_a_request_correlated_native_locator() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let artifact =
        include_bytes!("../../../../tests/fixtures/qmatch_v030/general-meaning-artifact.json");
    let request =
        include_bytes!("../../../../tests/fixtures/qmatch_v030/general-meaning-request.json");
    let graph = kernel.qmatch_context_view(artifact, request).unwrap();
    kernel.check_qmatch_source_v5(artifact, request).unwrap();

    // Add a genuine obligation in an unused original declaration. The
    // selected programs and typed request still describe the former source.
    let mut updated = json::parse(artifact).unwrap();
    let json::Value::Object(fields) = &mut updated else {
        panic!("Qmatch fixture artifact");
    };
    let json::Value::Array(sources) = fields.get_mut("sources").unwrap() else {
        panic!("Qmatch fixture sources");
    };
    let [json::Value::Object(source)] = sources.as_mut_slice() else {
        panic!("one original source row");
    };
    let json::Value::String(text) = source.get_mut("text").unwrap() else {
        panic!("original source text");
    };
    text.push_str(
        "unitary fn dormant(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){qmatch(s,q){0=>keep,1=>checked_op(keep,Outer)}}\n",
    );
    let updated = json::encode(&updated).unwrap();
    let subject = kernel.subject(&updated, Some(request)).unwrap();
    let (packet, scope) = Kernel::encode_subject(
        &subject,
        Some(View {
            graph: &graph,
            caller: None,
        }),
    )
    .unwrap();
    let mode = VerificationMode::new(Mode::QmatchSourceV5, subject.finite_selection).unwrap();
    let invoke = |source_subject| {
        runtime::invoke_mode_reply(
            subject.checker(),
            packet.clone(),
            mode,
            runtime::Invocation {
                requested: true,
                scope,
                edition: subject.edition(),
                work: subject.exact_work_limit,
                source_subject,
            },
            crate::interchange::process::TransportLimits::FINITE,
        )
    };
    let reject = |source_subject| match invoke(source_subject).unwrap() {
        Err(rejection) => rejection,
        Ok(_) => panic!("Lean accepted the original source with a missing Meaning obligation"),
    };
    let refusal = reject(Some((&updated, request)));
    assert_eq!(refusal.code, "contract");
    assert!(refusal.locator.is_some());
    for source_subject in [None, Some((artifact.as_slice(), request.as_slice()))] {
        let refusal_without_location = reject(source_subject);
        assert_eq!(refusal_without_location.diagnostic, refusal.diagnostic);
        assert!(refusal_without_location.locator.is_none());
    }
    assert!(matches!(
        invoke(Some((&updated, b"different typed request"))),
        Err(Error { code: "format", .. })
    ));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn component_retains_the_same_fresh_native_mode_and_original_request() {
    let (kernel, log) = Kernel::selected(Edition::E2026).unwrap().recording();
    let rows = cases();
    let row = &rows.field("cases").unwrap().array().unwrap()[0];
    let artifact = json::encode(row.field("artifact").unwrap()).unwrap();
    let request = json::encode(row.field("request").unwrap()).unwrap();
    let checked = kernel.check_qmatch_source(&artifact, &request).unwrap();
    assert_eq!(checked.artifact(), artifact);
    assert_eq!(checked.request_bytes(), request);
    assert_eq!(checked.request(), &Request::decode(&request).unwrap());
    assert_eq!(checked.native().mode(), "--qmatch-source-check");
    let summary = log.summary();
    assert!(summary.complete());
    assert_eq!(summary.decisions(), 1);
    assert_eq!(summary.requests_checked(), 1);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn full_source_frames_require_fresh_native_source_body_control_and_qdv_checks() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let fixture = json::parse(include_bytes!(
        "../../../../tests/fixtures/qmatch_v030/frame-execution-cases.json"
    ))
    .unwrap();
    for row in fixture
        .field("cases")
        .unwrap()
        .array()
        .unwrap()
        .iter()
        .cloned()
        .map(with_test_prelude)
    {
        let name = row.field("name").unwrap().text().unwrap();
        let artifact = json::encode(row.field("artifact").unwrap()).unwrap();
        let request = json::encode(row.field("request").unwrap()).unwrap();
        let expected = row.field("expected").unwrap().boolean().unwrap();
        let actual = kernel.check_qmatch_source(&artifact, &request);
        assert_eq!(actual.is_ok(), expected, "{name}: {actual:?}");
        if let Ok(checked) = actual {
            assert_eq!(checked.artifact(), artifact);
            assert_eq!(checked.request_bytes(), request);
            assert_eq!(checked.request().sites[0].attached.inputs.len(), 2);
            assert_eq!(checked.native().mode(), "--qmatch-source-check");
        }
    }
}
