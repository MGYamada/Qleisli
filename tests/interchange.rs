mod common;
use common::SourceRoot;
use common::accept;
use qleisli::AcceptedProgram;
use qleisli::contract::exact::Budget;
use qleisli::contract::meaning::{FiniteMeaning, MeaningEvidence};
use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, FunctionIdentity};
use qleisli::frontend::compile::compile_project;
use qleisli::interchange::{self, RootInterface, Version};
use qleisli::ir::*;
use std::process::Command;

fn identity() -> RawProgram {
    RawProgram {
        quantum_inputs: vec![QuantumPort {
            token: TokenId(0),
            wires: vec![WireId(17)],
            shape: BasisShape { bits: 1 },
        }],
        classical_inputs: vec![],
        operations: vec![],
        quantum_outputs: vec![TokenId(0)],
        classical_outputs: vec![],
        declared_effect: Effect::Unitary,
    }
}
fn request(signature: &str, tag: &str, table: &str) -> Vec<u8> {
    format!(r#"{{"format":"qleisli.request","version":1,"signature":{signature},"meaning":{{"tag":"{tag}","table":{table}}},"source_snapshot":null}}"#).into_bytes()
}
const BIT: &str = r#"{"tag":"bit"}"#;

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn function_evidence_distinguishes_bad_interfaces_from_capacity_failures() {
    use qleisli::interchange::native::Kernel;

    let program = |effect, operations, output| {
        format!(
            r#"{{"quantum_inputs":[{{"token":0,"wires":[0],"shape":{{"bits":1}}}}],"classical_inputs":[],"operations":{operations},"quantum_outputs":[{output}],"classical_outputs":[],"declared_effect":"{effect}"}}"#
        )
    };
    let gate = program(
        "unitary",
        r#"[{"tag":"gate","gate":"x","input":0,"output":1}]"#,
        1,
    );
    let identity = program("unitary", "[]", 0);
    let observing = program(
        "observe",
        r#"[{"tag":"reset","input":0,"output":1,"fresh_wire":1}]"#,
        1,
    );
    let isometry = program(
        "iso",
        r#"[{"tag":"init0","output":1,"wire":1},{"tag":"join","left":0,"right":1,"output":2}]"#,
        2,
    );
    let caller = program(
        "unitary",
        r#"[{"tag":"apply_unitary","input":0,"output":1,"steps":[{"action":{"tag":"contract","evidence":0,"indices":[0],"adjoint":false},"controls":[]}]}]"#,
        1,
    );
    let artifact = |signature, implementation, specification, name| {
        format!(
            r#"{{"format":"qleisli.finite-ir","version":2,"profile":"finite-meaning-v1","programs":[{implementation},{specification},{caller}],"evidence":[{{"tag":"circuit","signature":{signature},"implementation":0,"specification":1,"identity":{{"implementation":"{name}","specification":"spec","sources":[]}}}}],"sources":[],"root":2,"root_interface":null}}"#
        )
    };
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let valid = artifact(BIT, &gate, &gate, "actual");
    kernel.inspect(valid.as_bytes(), None).unwrap();
    kernel.check(valid.as_bytes(), None).unwrap();

    let oversized = "a".repeat(4097);
    for (case, signature, implementation, specification, name, code) in [
        (
            "width",
            r#"{"tag":"bits","width":2}"#,
            &gate,
            &gate,
            "actual",
            "invalid_ir",
        ),
        (
            "observe",
            BIT,
            &observing,
            &identity,
            "actual",
            "invalid_ir",
        ),
        ("iso", BIT, &isometry, &identity, "actual", "invalid_ir"),
        (
            "observe specification",
            BIT,
            &gate,
            &observing,
            "actual",
            "invalid_ir",
        ),
        (
            "iso specification",
            BIT,
            &gate,
            &isometry,
            "actual",
            "invalid_ir",
        ),
        ("empty identity", BIT, &gate, &gate, "", "invalid_ir"),
        (
            "identity size",
            BIT,
            &gate,
            &gate,
            oversized.as_str(),
            "limit",
        ),
    ] {
        let bytes = artifact(signature, implementation, specification, name);
        let inspection = kernel.inspect(bytes.as_bytes(), None).unwrap_err();
        let execution = kernel.check(bytes.as_bytes(), None).unwrap_err();
        assert_eq!(inspection.code, code, "inspection of {case}");
        assert_eq!(execution.code, code, "execution of {case}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_format_rejections_preserve_envelope_locations_without_granting_authority() {
    use qleisli::interchange::native::{Kernel, Proposal};
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    let proposal = Proposal::from_raw(&identity(), None, Version::V2, None).unwrap();
    let original = std::str::from_utf8(proposal.artifact()).unwrap();
    for (replacement, code) in [("null", "format"), ("999999", "invalid_ir")] {
        let malformed = original.replace("\"root\":0", &format!("\"root\":{replacement}"));
        assert_ne!(malformed, original);
        let failure = kernel.check(malformed.as_bytes(), None).unwrap_err();
        assert_eq!(failure.code, code);
        assert_eq!(failure.json_pointer, "/root");
        assert_eq!(
            failure.message,
            "Lean native checker rejected the artifact/request; no fallback"
        );
        // Diagnosing malformed bytes cannot bypass even an absent checker.
        let unavailable = Kernel::new(
            "/missing-explicit-native-kernel",
            qleisli::edition::Edition::E2026,
        )
        .check(malformed.as_bytes(), None)
        .unwrap_err();
        assert_eq!(unavailable.code, "io");
        assert!(unavailable.json_pointer.is_empty());
    }
    // A valid artifact does not acquire a misleading artifact pointer when only
    // its independent request is malformed.
    let failure = kernel.check(proposal.artifact(), Some(b"{}")).unwrap_err();
    assert_eq!(failure.code, "format");
    assert!(failure.json_pointer.is_empty());
}

const UNIT_BIT: &str = r#"{"tag":"pair","left":{"tag":"unit"},"right":{"tag":"bit"}}"#;
const BIT_UNIT: &str = r#"{"tag":"pair","left":{"tag":"bit"},"right":{"tag":"unit"}}"#;
const FLAT_UNIT_BIT_UNIT: &str =
    r#"{"tag":"tuple","fields":[{"tag":"unit"},{"tag":"bit"},{"tag":"unit"}]}"#;
const NESTED_UNIT_BIT_UNIT: &str = r#"{"tag":"pair","left":{"tag":"pair","left":{"tag":"unit"},"right":{"tag":"bit"}},"right":{"tag":"unit"}}"#;
fn interface(ty: BasisType) -> RootInterface {
    RootInterface {
        input: ty.clone(),
        output: ty,
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn nary_external_requests_reject_reassociation_and_noncanonical_arity() {
    let root = SourceRoot::new("observe fn main()->Unit {()} ");
    let path = root.0.join("artifact.json");
    let req = root.0.join("request.json");
    let bytes = interchange::export(
        &accept(identity()).unwrap(),
        Some(&interface(BasisType::Tuple(vec![
            BasisType::Unit,
            BasisType::Bit,
            BasisType::Unit,
        ]))),
        Version::V2,
    )
    .unwrap();
    std::fs::write(&path, &bytes).unwrap();
    for (shape, accepted) in [
        (FLAT_UNIT_BIT_UNIT, true),
        (NESTED_UNIT_BIT_UNIT, false),
        (BIT, false),
        (r#"{"tag":"tuple","fields":[]}"#, false),
        (r#"{"tag":"tuple","fields":[{"tag":"bit"}]}"#, false),
        (
            r#"{"tag":"tuple","fields":[{"tag":"unit"},{"tag":"bit"}]}"#,
            false,
        ),
    ] {
        std::fs::write(&req, request(shape, "permutation", "[0,1]")).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("verify-ir")
            .arg("--edition=2026")
            .arg(&path)
            .arg(format!("--against={}", req.display()))
            .arg("--format=json")
            .output()
            .unwrap();
        assert_eq!(result.status.success(), accepted, "{shape}: {result:?}");
    }
    // Mutating the artifact's own type cannot inherit the original request.
    let changed = interchange::export(
        &accept(identity()).unwrap(),
        Some(&interface(BasisType::pair(
            BasisType::pair(BasisType::Unit, BasisType::Bit),
            BasisType::Unit,
        ))),
        Version::V2,
    )
    .unwrap();
    assert_ne!(bytes, changed);
    assert_eq!(
        interchange::import(
            qleisli::edition::Edition::E2026,
            &changed,
            Some(&request(FLAT_UNIT_BIT_UNIT, "permutation", "[0,1]"))
        )
        .unwrap_err()
        .code,
        "contract"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn matching_types_are_required_independently_of_width_and_operator() {
    let program = accept(identity()).unwrap();
    for version in [Version::V1, Version::V2] {
        for (ty, matching, others) in [
            (BasisType::Bit, BIT, [UNIT_BIT, BIT_UNIT]),
            (
                BasisType::pair(BasisType::Unit, BasisType::Bit),
                UNIT_BIT,
                [BIT, BIT_UNIT],
            ),
            (
                BasisType::Tuple(vec![BasisType::Unit, BasisType::Bit, BasisType::Unit]),
                FLAT_UNIT_BIT_UNIT,
                [NESTED_UNIT_BIT_UNIT, BIT],
            ),
        ] {
            let types = interface(ty);
            let bytes = interchange::export(&program, Some(&types), version).unwrap();
            let result = interchange::import(
                qleisli::edition::Edition::E2026,
                &bytes,
                Some(&request(matching, "permutation", "[0,1]")),
            )
            .unwrap();
            assert!(result.request_checked);
            assert_eq!(result.root_interface, Some(types.clone()));
            for wrong in others {
                assert_eq!(
                    interchange::import(
                        qleisli::edition::Edition::E2026,
                        &bytes,
                        Some(&request(wrong, "permutation", "[0,1]"))
                    )
                    .unwrap_err()
                    .code,
                    "contract"
                );
            }
            assert_eq!(
                interchange::import(
                    qleisli::edition::Edition::E2026,
                    &bytes,
                    Some(&request(matching, "phase8", "[0,1]"))
                )
                .unwrap_err()
                .code,
                "contract"
            );
            let converted = interchange::convert(
                qleisli::edition::Edition::E2026,
                &bytes,
                if version == Version::V1 {
                    Version::V2
                } else {
                    Version::V1
                },
            )
            .unwrap();
            assert_eq!(
                interchange::import(qleisli::edition::Edition::E2026, &converted, None)
                    .unwrap()
                    .root_interface,
                Some(types)
            );
        }
        let bytes = interchange::export(&program, None, version).unwrap();
        assert!(
            !interchange::import(qleisli::edition::Edition::E2026, &bytes, None)
                .unwrap()
                .request_checked
        );
        assert_eq!(
            interchange::import(
                qleisli::edition::Edition::E2026,
                &bytes,
                Some(&request(BIT, "permutation", "[0,1]"))
            )
            .unwrap_err()
            .code,
            "contract"
        );
    }
}

fn shared_meaning() -> (AcceptedProgram, MeaningEvidence) {
    let target = FiniteMeaning::phase(BasisType::Bit, vec![0, 1]).unwrap();
    let evidence = MeaningEvidence::check(
        qleisli::edition::Edition::E2026,
        target.target_ir().unwrap(),
        target,
        FunctionIdentity {
            implementation: "impl".into(),
            specification: "pi/4 phase".into(),
            sources: vec![(
                "/not/a/file/../input.qli".into(),
                "not executable source 🦀".into(),
            )],
        },
        &mut Budget::new(DEFAULT_EXACT_WORK),
    )
    .unwrap();
    let mut raw = identity();
    raw.operations = vec![RawOp::ApplyUnitary {
        input: TokenId(0),
        output: TokenId(1),
        steps: vec![
            CircuitStep {
                controls: vec![],
                action: CircuitAction::Contract {
                    indices: vec![0],
                    evidence: evidence.receipt(),
                    adjoint: false,
                },
            },
            CircuitStep {
                controls: vec![],
                action: CircuitAction::Contract {
                    indices: vec![0],
                    evidence: evidence.receipt(),
                    adjoint: true,
                },
            },
        ],
    }];
    raw.quantum_outputs = vec![TokenId(1)];
    (accept(raw).unwrap(), evidence)
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn shared_receipts_are_rebuilt_once_and_meaning_tags_have_checked_migration() {
    let (program, evidence) = shared_meaning();
    let types = interface(BasisType::Bit);
    let bytes = interchange::export_with_meanings(&program, Some(&types), &[evidence]).unwrap();
    let text = std::str::from_utf8(&bytes).unwrap();
    assert_eq!(text.matches(r#""tag":"meaning""#).count(), 1);
    let imported = interchange::import(
        qleisli::edition::Edition::E2026,
        &bytes,
        Some(&request(BIT, "permutation", "[0,1]")),
    )
    .unwrap();
    let RawOp::ApplyUnitary { steps, .. } = &imported.program.raw().operations[0] else {
        panic!()
    };
    let CircuitAction::Contract { evidence: a, .. } = &steps[0].action else {
        panic!()
    };
    let CircuitAction::Contract { evidence: b, .. } = &steps[1].action else {
        panic!()
    };
    assert!(std::sync::Arc::ptr_eq(a, b));
    assert_eq!(
        interchange::convert(qleisli::edition::Edition::E2026, &bytes, Version::V1)
            .unwrap_err()
            .code,
        "unsupported"
    );
    let tampered = text.replacen(r#""table":[0,1]"#, r#""table":[0,2]"#, 1);
    assert_eq!(
        interchange::import(qleisli::edition::Edition::E2026, tampered.as_bytes(), None)
            .unwrap_err()
            .code,
        "contract"
    );
    let snapshot = request(BIT, "permutation", "[0,1]");
    let snapshot=String::from_utf8(snapshot).unwrap().replace("\"source_snapshot\":null",r#""source_snapshot":[{"path":"/not/a/file/../input.qli","text":"not executable source 🦀"}]"#);
    interchange::import(
        qleisli::edition::Edition::E2026,
        &bytes,
        Some(snapshot.as_bytes()),
    )
    .unwrap();
    let changed = text.replace("not executable source 🦀", "changed source");
    assert_eq!(
        interchange::import(
            qleisli::edition::Edition::E2026,
            changed.as_bytes(),
            Some(snapshot.as_bytes())
        )
        .unwrap_err()
        .code,
        "contract"
    );
    // Metadata is not a claim that Rust lowering preserves the source meaning.
    interchange::import(qleisli::edition::Edition::E2026, changed.as_bytes(), None).unwrap();
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn portable_artifacts_run_in_fresh_processes_after_source_removal() {
    let root = SourceRoot::new("observe fn main() -> Bit { 1 }");
    let path = root.0.join("artifact 日本語.json");
    let emit = || {
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("emit-ir")
            .arg(&root.0)
            .arg(format!("--output={}", path.display()))
            .arg("--format=json")
            .output()
            .unwrap()
    };
    let first = emit();
    assert!(first.status.success(), "{first:?}");
    assert!(first.stderr.is_empty());
    let bytes = std::fs::read(&path).unwrap();
    let again = emit();
    assert_eq!(again.status.code(), Some(1));
    assert_eq!(std::fs::read(&path).unwrap(), bytes);
    assert!(std::fs::read_dir(&root.0).unwrap().all(|e| {
        !e.unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".qleisli-ir-")
    }));
    std::fs::remove_file(root.0.join("main.qli")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("verify-ir")
        .arg("--edition=2026")
        .arg(&path)
        .arg("--format=json")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    assert!(
        String::from_utf8(output.stdout)
            .unwrap()
            .contains(r#""request_checked":false"#)
    );
    let typed = interchange::export(
        &accept(identity()).unwrap(),
        Some(&interface(BasisType::Bit)),
        Version::V1,
    )
    .unwrap();
    std::fs::write(&path, typed).unwrap();
    let req = root.0.join("request.json");
    for (ty, status) in [(BIT, 0), (UNIT_BIT, 1), (BIT_UNIT, 1)] {
        std::fs::write(&req, request(ty, "permutation", "[0,1]")).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("verify-ir")
            .arg("--edition=2026")
            .arg(&path)
            .arg(format!("--against={}", req.display()))
            .arg("--format=json")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(status), "{output:?}");
        assert!(output.stderr.is_empty());
        if status == 1 {
            assert!(
                String::from_utf8(output.stdout)
                    .unwrap()
                    .contains("json_pointer:")
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn fixed_size_algorithm_and_feedback_artifacts_preserve_distributions() {
    use qleisli::sim::{SimulationLimits, run_closed};
    for example in [
        "bell",
        "feedback",
        "function_contracts",
        "operation_contracts",
        "phase_oracle",
        "phase_estimation",
        "iterative_phase_estimation",
        "grover",
        "order_finding",
        "bit_flip_code",
        "semantic_contracts",
    ] {
        let program = compile_project(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("examples")
                .join(example),
        )
        .unwrap();
        let expected = run_closed(&program, SimulationLimits::default()).unwrap();
        for version in [Version::V1, Version::V2] {
            let bytes = interchange::export(&program, None, version)
                .unwrap_or_else(|e| panic!("{example}: {e}"));
            let imported =
                interchange::import(qleisli::edition::Edition::E2026, &bytes, None).unwrap();
            let actual = run_closed(&imported.program, SimulationLimits::default()).unwrap();
            assert_eq!(actual, expected, "{example}");
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn malformed_transport_and_declared_root_bindings_are_rejected() {
    let bytes = interchange::export(
        &accept(identity()).unwrap(),
        Some(&interface(BasisType::Bit)),
        Version::V1,
    )
    .unwrap();
    let text = std::str::from_utf8(&bytes).unwrap();
    for (from, to) in [
        (r#""version":1"#, r#""version":3"#),
        (r#""root":0"#, r#""root":1"#),
        (r#""root":0"#, r#""root":0,"root":0"#),
        (r#""root":0"#, r#""root":0.0"#),
        (r#""root":0"#, r#""root":0e0"#),
        (r#""root":0"#, r#""root":-1"#),
        (r#""root":0"#, r#""root":4294967296"#),
        (r#""root":0"#, r#""root":0,"verified":true"#),
        (r#""quantum_outputs":[0]"#, r#""quantum_outputs":[1]"#),
    ] {
        assert!(text.contains(from));
        assert!(
            interchange::import(
                qleisli::edition::Edition::E2026,
                text.replacen(from, to, 1).as_bytes(),
                None
            )
            .is_err(),
            "{to}"
        );
    }
    let wrong = RootInterface {
        input: BasisType::Bit,
        output: BasisType::pair(BasisType::Bit, BasisType::Bit),
    };
    assert_eq!(
        interchange::export(&accept(identity()).unwrap(), Some(&wrong), Version::V2)
            .unwrap_err()
            .code,
        "invalid_ir"
    );
    assert_eq!(
        interchange::import(
            qleisli::edition::Edition::E2026,
            &vec![b' '; (16 << 20) + 1],
            None
        )
        .unwrap_err()
        .code,
        "limit"
    );
    assert_eq!(
        interchange::import(
            qleisli::edition::Edition::E2026,
            "[".repeat(10_000).as_bytes(),
            None
        )
        .unwrap_err()
        .code,
        "format"
    );
    assert!(interchange::import(qleisli::edition::Edition::E2026, &[0xff], None).is_err());
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_bits_wire_atoms_keep_exact_tags_and_reject_malformed_widths() {
    use qleisli::interchange::native::{Kernel, Proposal};
    let kernel = Kernel::selected(qleisli::edition::Edition::E2026).unwrap();
    for width in 0..=2 {
        let mut raw = identity();
        raw.quantum_inputs[0].wires = (0..width).map(WireId).collect();
        raw.quantum_inputs[0].shape = BasisShape { bits: width as u8 };
        let types = interface(BasisType::Bits(width));
        let proposal = Proposal::from_raw(&raw, Some(&types), Version::V2, None).unwrap();
        let signature = format!(r#"{{"tag":"bits","width":{width}}}"#);
        let table = format!(
            "[{}]",
            (0..(1 << width))
                .map(|n| n.to_string())
                .collect::<Vec<_>>()
                .join(",")
        );
        let required = request(&signature, "permutation", &table);
        // Inspect invokes the actual native decoder and checker before any
        // Rust execution view is derived from the very same accepted bytes.
        kernel
            .inspect(proposal.artifact(), Some(&required))
            .unwrap();
        let checked = kernel.check(proposal.artifact(), Some(&required)).unwrap();
        assert_eq!(checked.imported().root_interface.as_ref(), Some(&types));
        let same_width = match width {
            0 => r#"{"tag":"unit"}"#,
            1 => BIT,
            _ => r#"{"tag":"pair","left":{"tag":"bit"},"right":{"tag":"bit"}}"#,
        };
        assert!(
            kernel
                .inspect(
                    proposal.artifact(),
                    Some(&request(same_width, "permutation", &table))
                )
                .is_err()
        );
    }
    let types = interface(BasisType::Bits(1));
    let proposal = Proposal::from_raw(&identity(), Some(&types), Version::V2, None).unwrap();
    let original = std::str::from_utf8(proposal.artifact()).unwrap();
    let atom = r#"{"tag":"bits","width":1}"#;
    assert!(original.contains(atom));
    for malformed in [
        r#"{"tag":"bits"}"#,
        r#"{"tag":"bits","width":-1}"#,
        r#"{"tag":"bits","width":4294967296}"#,
        r#"{"tag":"bits","width":"1"}"#,
        r#"{"tag":"bits","width":1,"extra":0}"#,
        r#"{"tag":"bits","width":1,"width":1}"#,
        r#"{"tag":"Bits","width":1}"#,
    ] {
        let bad_artifact = original.replace(atom, malformed);
        assert!(
            kernel.inspect(bad_artifact.as_bytes(), None).is_err(),
            "{malformed}"
        );
        let bad_request = request(malformed, "permutation", "[0,1]");
        assert!(
            kernel
                .inspect(proposal.artifact(), Some(&bad_request))
                .is_err(),
            "{malformed}"
        );
    }
}
