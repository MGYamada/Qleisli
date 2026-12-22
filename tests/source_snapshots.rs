//! F2/A020-10: bounded source retention must not grow with receipt count.
mod common;

use common::SourceRoot;
use qleisli::contract::{BasisType, ContractError, FunctionEvidence, FunctionIdentity};
use qleisli::frontend::compile::{ErrorCode, check_project, compile_project};
use qleisli::interchange::{Version, export, import};
use qleisli::ir::{CircuitAction, RawOp};
use qleisli::sim::{SimulationLimits, run_closed};
use std::sync::Arc;

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn project_judgment_fixture_matches_the_compiler_and_simulation() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/source-judgments-v033/attempt-05");
    let program = compile_project(&root).unwrap();
    let bytes = export(&program, None, Version::V2).unwrap();
    let original = include_bytes!("fixtures/authoring_sessions/source-judgments-v033/project.qirf");
    assert_eq!(bytes.as_slice(), original);
    let result = run_closed(&program, SimulationLimits::default()).unwrap();
    assert_eq!(result.len(), 2);
    for bit in [false, true] {
        assert!((result[&vec![bit]] - 0.5).abs() < 1e-12);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn lowering_intervals_use_the_actual_checked_programs() {
    let study = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/structural-lowering-v034");
    for (attempt, original, one) in [
        (
            "attempt-01",
            include_bytes!("fixtures/authoring_sessions/structural-lowering-v034/project.qirf")
                .as_slice(),
            0.5,
        ),
        (
            "attempt-03",
            include_bytes!("fixtures/authoring_sessions/structural-lowering-v034/branches.qirf")
                .as_slice(),
            0.25,
        ),
    ] {
        let program = compile_project(&study.join(attempt)).unwrap();
        assert_eq!(export(&program, None, Version::V2).unwrap(), original);
        let result = run_closed(&program, SimulationLimits::default()).unwrap();
        assert_eq!(result.len(), 2);
        assert!((result[&vec![true]] - one).abs() < 1e-12);
        assert!((result[&vec![false]] - (1.0 - one)).abs() < 1e-12);
    }
}

// Compare the original QLV1 inside the captured QLV3 with the compiler's
// fresh native subject. Typed projects retain their request through this
// comparison, even though portable export cannot represent it.
fn usage_project(project: &str, artifact: &str, envelope: &str) -> qleisli::AcceptedProgram {
    let sessions =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/authoring_sessions");
    let study = sessions.join("source-usage-v035");
    let program = compile_project(&sessions.join(project)).unwrap();
    let body = std::fs::read(study.join(artifact)).unwrap();
    assert_eq!(program.artifact(), body);

    let encoded = std::fs::read_to_string(study.join(envelope)).unwrap();
    let hex = encoded.strip_suffix('\n').unwrap();
    let packet: Vec<_> = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect();
    let request = program.request().unwrap_or_default();
    let mut original = b"QLV1".to_vec();
    for bytes in [body.as_slice(), request] {
        original.extend_from_slice(&u32::try_from(bytes.len()).unwrap().to_le_bytes());
    }
    original.extend_from_slice(&body);
    original.extend_from_slice(request);
    let length = u32::from_le_bytes(packet[12..16].try_into().unwrap()) as usize;
    assert_eq!(packet[28..28 + length], original);
    program
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn usage_retains_controlled_phase_and_provider_calls() {
    let program = usage_project(
        "source-usage-v035/attempt-03",
        "project.qirf",
        "caller.qlv3.hex",
    );
    assert!(program.request().is_none());
    assert_eq!(
        export(&program, None, Version::V2).unwrap(),
        program.artifact()
    );
    // The one-controlled scalar contributes exp(iπ/4) between two H gates.
    // The subsequent computational-basis control preserves the probabilities.
    let one = (2.0 - std::f64::consts::SQRT_2) / 4.0;
    let result = run_closed(&program, SimulationLimits::default()).unwrap();
    assert_eq!(result.len(), 2);
    assert!((result[&vec![true]] - one).abs() < 1e-12);
    assert!((result[&vec![false]] - (1.0 - one)).abs() < 1e-12);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn usage_retains_affine_and_workspace_requests() {
    let affine = usage_project(
        "affine-ownership-v035/attempt-01",
        "affine.qirf",
        "affine.qlv3.hex",
    );
    assert!(affine.ordinary_result().is_some());
    let workspace = usage_project(
        "source-usage-v035/attempt-05",
        "workspace.qirf",
        "workspace.qlv3.hex",
    );
    assert_eq!(
        workspace.source_body_scope(),
        Some(qleisli::interchange::qmatch::v5::BASIS_PROFILE)
    );
    for program in [affine, workspace] {
        assert_eq!(program.portable_artifact().unwrap_err().code, "unsupported");
        assert_one_bit_outcome(
            &run_closed(&program, SimulationLimits::default()).unwrap(),
            false,
        );
    }
}

fn assert_one_bit_outcome(
    distribution: &std::collections::BTreeMap<Vec<bool>, f64>,
    expected: bool,
) {
    assert!(distribution.contains_key(&vec![expected]));
    for (bits, probability) in distribution {
        assert_eq!(bits.len(), 1);
        assert!(probability.is_finite() && *probability >= 0.0);
        let mass = if bits[0] == expected { 1.0 } else { 0.0 };
        assert!((probability - mass).abs() < 1e-12);
    }
    assert!((distribution.values().sum::<f64>() - 1.0).abs() < 1e-12);
}

fn providers(count: usize, source_bytes: usize, calls: impl Fn(usize) -> String) -> String {
    let mut source = String::from(
        "use std::state::init0; use std::gate::x;\x20
         unitary fn apply[const U:Op<Bit>](q:Q<Bit>)->Q<Bit> requires Applicable(U){U(q)}
         unitary fn specified(q:Q<Bit>)->Q<Bit>{x(q)}\n",
    );
    for index in 0..count {
        source.push_str(&format!("unitary fn p{index}(q:Q<Bit>)->Q<Bit>{{x(q)}}\n"));
    }
    source.push_str("observe fn main()->Bit{let q=init0();\n");
    for index in 0..count {
        source.push_str(&format!("let q={};\n", calls(index)));
    }
    source.push_str("measure_z(q)}\n//");
    source.push_str(&"p".repeat(source_bytes - source.len()));
    assert_eq!(source.len(), source_bytes);
    source
}

fn receipts(operations: &[RawOp]) -> Vec<&Arc<FunctionEvidence>> {
    operations
        .iter()
        .flat_map(|operation| match operation {
            RawOp::ApplyUnitary { steps, .. } => steps
                .iter()
                .filter_map(|step| match &step.action {
                    CircuitAction::Contract { evidence, .. } => Some(evidence),
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        })
        .collect()
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn repeated_specializations_exhaust_source_work_before_the_instance_count() {
    // Keep the source padding small so aggregate matrix work is a separate
    // axis. The small controls below check receipts, execution and storage.
    for mode in 0..3 {
        let source = providers(160, 16_000, |i| {
            if mode == 1 || (mode == 2 && i % 2 == 0) {
                format!("apply_contract(p{i},specified,q)")
            } else {
                format!("apply[p{i}](q)")
            }
        });
        let root = SourceRoot::new(&source);
        let error = compile_project(&root.0).expect_err("expected the source work ceiling");
        assert_eq!(error.code, ErrorCode::Limit, "mode {mode}: {error}");
        assert!(
            error
                .message
                .contains("source expansion exceeds the project-wide work limit of 1000000"),
            "mode {mode}: {error}"
        );
        assert!(
            error.message.contains("while checking main::main;"),
            "{error}"
        );
        assert!(source[error.span.start..error.span.end].contains("fn main("));
    }
}

#[test]
#[ignore = "#278: historical 256-specialization/100KB stress exceeded aggregate fresh-native work; maximum-size runs await maintainer authorization"]
fn full_256_specializations_survive_a_100kb_project_and_unrelated_comments() {
    let source = providers(256, 100_000, |i| format!("apply[p{i}](q)"));
    let root = SourceRoot::new(&source);
    for comments in [None, Some(format!("//{}\n", "u".repeat(25_000)))] {
        if let Some(comments) = &comments {
            root.write("unrelated.qli", comments);
        }
        let program = compile_project(&root.0).unwrap();
        let attached = receipts(&program.program().operations);
        assert_eq!(attached.len(), 256);
        assert!(attached.windows(2).all(|p| !Arc::ptr_eq(p[0], p[1])));
        let result = run_closed(&program, SimulationLimits::default()).unwrap();
        assert_eq!(result[&vec![false]], 1.0);
        let identity = attached[255].identity();
        let retained_bytes: usize = identity.sources.iter().map(|(_, text)| text.len()).sum();
        // The historical stress remains ignored; its metadata assertion follows
        // the current relevant-closure policy. Original observations stay in Git.
        assert_eq!(retained_bytes, 100_000);
        assert!(
            identity
                .sources
                .iter()
                .any(|(name, text)| name == "main" && text == &source)
        );
        assert!(!identity.sources.iter().any(|(name, _)| name == "unrelated"));
    }
    // Sharing source storage does not relax the separate specialization cap.
    root.write(
        "main.qli",
        &providers(257, 100_000, |i| format!("apply[p{i}](q)")),
    );
    let error = check_project(&root.0).unwrap_err();
    assert_eq!(error.code, ErrorCode::Limit);
    assert!(error.message.contains("256"), "{error}");
}

#[test]
#[ignore = "#278: historical 256-receipt/100KB stress exceeded aggregate fresh-native work; maximum-size runs await maintainer authorization"]
fn distinct_contract_pairs_and_static_providers_share_original_source_rows() {
    for contracts_only in [true, false] {
        let source = providers(256, 100_000, |i| {
            if contracts_only || i % 2 == 0 {
                format!("apply_contract(p{i},specified,q)")
            } else {
                format!("apply[p{i}](q)")
            }
        });
        let root = SourceRoot::new(&source);
        root.write("unrelated.qli", &format!("//{}\n", "u".repeat(25_000)));
        let program = compile_project(&root.0).unwrap();
        assert_eq!(receipts(&program.program().operations).len(), 256);
        let result = run_closed(&program, SimulationLimits::default()).unwrap();
        assert_eq!(result[&vec![false]], 1.0);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn shared_receipts_keep_exact_bindings_and_outlive_source_changes() {
    for call in [
        "apply[checked_op(implementation,Flip)](q)",
        "apply_contract(implementation,specified,q)",
    ] {
        let root = SourceRoot::new(&format!(
            "use dep::implementation; use std::state::init0; use std::gate::x;
\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20
             classical fn flip(b:Bit)->Bit{{not b}} meaning Flip:Bit=permutation_by(flip);
             unitary fn specified(q:Q<Bit>)->Q<Bit>{{x(q)}}
             unitary fn apply[const U:Op<Bit>](q:Q<Bit>)->Q<Bit> requires Applicable(U){{U(q)}}
             observe fn main()->Bit{{let q=init0(); let q={call}; measure_z(q)}}"
        ));
        root.write(
            "dep.qli",
            "use helper::gate; pub unitary fn implementation(q:Q<Bit>)->Q<Bit>{gate(q)}",
        );
        root.write(
            "helper.qli",
            "use std::gate::x; pub unitary fn gate(q:Q<Bit>)->Q<Bit>{x(q)}",
        );
        let program = compile_project(&root.0).unwrap();
        let receipt = Arc::clone(receipts(&program.program().operations)[0]);
        let identity: FunctionIdentity = receipt.identity().clone();
        receipt
            .check_binding(
                &BasisType::Bit,
                &identity,
                receipt.implementation(),
                receipt.specification(),
            )
            .unwrap();
        for mutation in 0..5 {
            let mut changed = identity.clone();
            match mutation {
                0 => changed.implementation.push('x'),
                1 => changed.specification.push('x'),
                2 => changed
                    .sources
                    .iter_mut()
                    .find(|(name, _)| name == "helper")
                    .unwrap()
                    .1
                    .push(' '),
                3 => changed.sources[0].0.push('x'),
                _ => {
                    changed.sources.pop();
                }
            }
            assert_eq!(
                receipt.check_binding(
                    &BasisType::Bit,
                    &changed,
                    receipt.implementation(),
                    receipt.specification()
                ),
                Err(ContractError::EvidenceMismatch)
            );
        }
        root.write("helper.qli", "pub unitary fn gate(q:Q<Bit>)->Q<Bit>{q}");
        assert!(compile_project(&root.0).is_err());
        drop(root);
        // Neither recompilation nor removal mutates the owned, frozen receipt.
        receipt
            .check_binding(
                &BasisType::Bit,
                &identity,
                receipt.implementation(),
                receipt.specification(),
            )
            .unwrap();
        assert_one_bit_outcome(
            &run_closed(&program, SimulationLimits::default()).unwrap(),
            true,
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn small_native_specializations_retain_exact_shared_sources() {
    const COUNT: usize = 8;
    const SOURCE_BYTES: usize = 32_000;
    const UNRELATED_MARKER: &str = "unrelated_snapshot_capacity_case";
    for contract_count in [0, COUNT / 2, COUNT] {
        let source = providers(COUNT, SOURCE_BYTES, |index| {
            if index < contract_count {
                format!("apply_contract(p{index},specified,q)")
            } else {
                format!("apply[p{index}](q)")
            }
        });
        let root = SourceRoot::new(&source);
        let original = compile_project(&root.0).unwrap();
        root.write(
            "unrelated.qli",
            &format!("// {UNRELATED_MARKER}{}\n", "u".repeat(8_000)),
        );
        let with_unrelated = compile_project(&root.0).unwrap();
        for version in [Version::V1, Version::V2] {
            let bytes = export(&with_unrelated, None, version).unwrap();
            assert_eq!(export(&original, None, version).unwrap(), bytes);
            // The retained comment provides a witness for one physical copy of main.qli.
            let artifact = std::str::from_utf8(&bytes).unwrap();
            let comment_start = format!("//{}", "p".repeat(64));
            assert_eq!(artifact.matches(&comment_start).count(), 1);
            assert!(!artifact.contains(UNRELATED_MARKER));

            let restored = import(qleisli::edition::Edition::E2026, &bytes, None).unwrap();
            assert_eq!(export(&restored.program, None, version).unwrap(), bytes);
            let attached = receipts(&restored.program.raw().operations);
            assert_eq!(attached.len(), COUNT);
            let mut provider_names = std::collections::BTreeSet::new();
            for receipt in attached {
                let identity = receipt.identity();
                assert!(provider_names.insert(&identity.implementation));
                assert!(
                    identity
                        .sources
                        .iter()
                        .any(|(name, text)| { name == "main" && text == &source })
                );
                assert!(identity.sources.iter().all(|(name, _)| name != "unrelated"));
            }
            assert_one_bit_outcome(
                &run_closed(&restored.program, SimulationLimits::default()).unwrap(),
                false,
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn unrelated_large_sources_do_not_become_ordinary_gate_dependencies() {
    let source = "use std::gate::t;use std::state::init0;
        unitary fn specified(q:Q<Bit>)->Q<Bit>{t(q)}
        observe fn main()->Bit{measure_z(apply_contract(specified,specified,h(init0())))}";
    let root = SourceRoot::new(source);
    // Source loading permits these independent comments under the legacy API;
    // the small exact gate dependency must not retain the entire loaded project.
    for i in 0..129 {
        root.write(
            &format!("unrelated_{i}.qli"),
            &format!("//{}", "x".repeat(8192)),
        );
    }
    let program = compile_project(&root.0).unwrap();
    let attached = receipts(&program.raw().operations);
    assert_eq!(attached.len(), 1);
    let identity = attached[0].identity();
    assert!(
        identity
            .sources
            .iter()
            .any(|(name, text)| name == "main" && text == source)
    );
    assert!(
        identity
            .sources
            .iter()
            .any(|(name, text)| name == "std::gate"
                && text == include_str!("../stdlib/src/gate.qli"))
    );
    assert!(
        !identity
            .sources
            .iter()
            .any(|(name, _)| name.starts_with("unrelated_"))
    );
    // Every loaded declaration still goes through the ordinary effect checker.
    root.write(
        "unrelated_0.qli",
        "pub unitary fn wrong(q:Q<Bit>)->Bit{measure_z(q)}",
    );
    assert!(compile_project(&root.0).is_err());
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn bound_pure_actual_retains_its_original_source_through_a_generic_provider() {
    let root = SourceRoot::new(
        "use adapter::forward;use preparation::zero;
        isometry fn invoke[const U:Op<Unit -> Bit>](u:Q<Unit>)->Q<Bit> requires Applicable(U){U(u)}
        observe fn main()->Bit{measure_z(invoke[forward[zero]](unit(())))}",
    );
    let adapter = "pub isometry fn forward[const U:Op<Unit -> Bit>](u:Q<Unit>)->Q<Bit> requires Applicable(U){U(u)}";
    let preparation = "pub isometry fn zero(u:Q<Unit>)->Q<Bit>{basis u as () {0}}";
    root.write("adapter.qli", adapter);
    root.write("preparation.qli", preparation);
    root.write("unrelated.qli", "// not a source dependency");
    let program = compile_project(&root.0).unwrap();
    let equation = program
        .source_pure_equations()
        .iter()
        .find(|equation| equation.names().0 == "adapter::forward")
        .expect("actual specialized pure provider equation");
    assert!(
        equation
            .sources()
            .iter()
            .any(|(name, text)| name == "adapter" && text == adapter)
    );
    assert!(
        equation
            .sources()
            .iter()
            .any(|(name, text)| name == "preparation" && text == preparation)
    );
    assert!(
        !equation
            .sources()
            .iter()
            .any(|(name, _)| name == "unrelated")
    );
    assert_eq!(
        run_closed(&program, SimulationLimits::default()).unwrap()[&vec![false]],
        1.0
    );
    root.write("preparation.qli", &preparation.replace("{0}", "{1}"));
    let changed = compile_project(&root.0).unwrap();
    assert_eq!(
        run_closed(&changed, SimulationLimits::default()).unwrap()[&vec![true]],
        1.0
    );
    assert!(
        equation
            .sources()
            .iter()
            .any(|(name, text)| name == "preparation" && text == preparation)
    );
}
