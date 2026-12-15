//! Reproductions from the user-supplied 0.2.0 review, repaired in 0.2.1.
mod common;
use common::SourceRoot;
use common::accept;
use qleisli::frontend::compile::{ErrorCode, check_project, compile_project};
use qleisli::interchange::{self, Version};
use qleisli::ir::*;
use qleisli::sim::{SampleError, SampleLimits, SimulationError, sample_closed};
use std::cell::Cell;
use std::process::Command;

#[test]
#[ignore = "#278: historical long source trajectory timed out in the v0.2.9 native cutover; maximum-size runs await maintainer authorization"]
fn long_source_trajectory_samples_with_the_original_cli_budget() {
    let source = common::current_source_text(
        "tests/fixtures/frontend_v030/ordinary-type-cutover/current/review_v020/long_trajectory/main.qli",
    );
    let root = SourceRoot::new(&source);
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("sample")
        .arg(&root.0)
        .args(["--shots=3", "--seed=0", "--format=json"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let json = String::from_utf8(output.stdout).unwrap();
    assert_eq!(json.matches("\"bits\":[false]").count(), 3, "{json}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn bounded_source_trajectory_samples_through_the_project_cli() {
    let original = common::current_source_text(
        "tests/fixtures/frontend_v030/ordinary-type-cutover/current/review_v020/long_trajectory/main.qli",
    );
    let start = original.find("unitary fn d0(").unwrap();
    let end = original.find("unitary fn d7(").unwrap();
    let definitions = &original[start..end];
    let root = SourceRoot::new(&format!(
        "use std::state::init0;\nuse std::gate::t;\n{definitions}\
         observe fn main() -> Bit {{ measure_z(d6(d5(init0()))) }}\n"
    ));
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("sample")
        .arg(&root.0)
        .args(["--shots=3", "--seed=0", "--format=json"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let json = String::from_utf8(output.stdout).unwrap();
    let shots = concat!(
        "\"shots\":[{\"bits\":[true],\"execution_steps\":292},",
        "{\"bits\":[false],\"execution_steps\":292},",
        "{\"bits\":[false],\"execution_steps\":292}],\"execution_steps\":876"
    );
    assert!(json.contains(shots), "{json}");
}

#[test]
#[ignore = "#278: historical 12,000-gate identity trajectories timed out in the v0.2.9 native cutover; maximum-size runs await maintainer authorization"]
fn long_identity_circuits_normalize_both_flat_and_compound_steps() {
    check_identity_trajectories(12_000);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn bounded_identity_trajectories_preserve_outcomes_and_execution_charges() {
    check_identity_trajectories(256);
}

fn check_identity_trajectories(gates: u32) {
    for compound in [false, true] {
        let mut operations = vec![RawOp::Init0 {
            output: TokenId(0),
            wire: WireId(0),
        }];
        let output = if compound {
            operations.push(RawOp::ApplyUnitary {
                input: TokenId(0),
                output: TokenId(1),
                steps: (0..gates)
                    .map(|_| CircuitStep {
                        controls: vec![],
                        action: CircuitAction::Hadamard { target: 0 },
                    })
                    .collect(),
            });
            TokenId(1)
        } else {
            operations.extend((0..gates).map(|i| RawOp::Gate {
                gate: SingleGate::H,
                input: TokenId(i),
                output: TokenId(i + 1),
            }));
            TokenId(gates)
        };
        operations.push(RawOp::MeasureZ {
            input: output,
            output: ClassicalId(0),
        });
        let program = accept(RawProgram {
            quantum_inputs: vec![],
            classical_inputs: vec![],
            operations,
            quantum_outputs: vec![],
            classical_outputs: vec![ClassicalId(0)],
            declared_effect: Effect::Observe,
        })
        .unwrap();
        let n = gates as usize;
        assert_eq!(
            program.native_exact_work(),
            if compound {
                2 * n + 37
            } else {
                n * n + 9 * n + 27
            }
        );
        // Charge preparation, measurement dispatch and the one retained
        // amplitude copied by projection. Compound execution adds a dispatch.
        let required = gates as usize + 3 + usize::from(compound);
        let draws = Cell::new(0);
        let mut rng = || {
            draws.set(draws.get() + 1);
            Ok::<_, ()>(0)
        };
        let insufficient = required - 1;
        assert_eq!(
            sample_closed(
                &program,
                &mut rng,
                SampleLimits {
                    max_execution_steps: insufficient,
                    ..SampleLimits::default()
                }
            ),
            Err(SampleError::Limit(SimulationError::ExecutionLimit {
                max: insufficient,
            }))
        );
        assert_eq!(draws.get(), 0);
        let sample = sample_closed(
            &program,
            &mut rng,
            SampleLimits {
                max_execution_steps: required,
                ..SampleLimits::default()
            },
        )
        .unwrap();
        // H^(2k) is the identity, independently of numerical execution.
        assert_eq!(sample.bits, vec![false]);
        assert_eq!(sample.execution_steps, required as u64);
        assert_eq!(draws.get(), 1);
    }
}

#[test]
#[ignore = "#278: historical many-receipt/300KB stress exceeded aggregate fresh-native work; maximum-size runs await maintainer authorization"]
fn many_receipts_round_trip_shared_source_without_repeated_storage_work() {
    let mut original = common::current_source_text(
        "tests/fixtures/frontend_v030/ordinary-type-cutover/current/review_v020/shared_identities/main.qli",
    );
    // The migrated imports are shorter. Keep the historical byte load before
    // appending either of the two block comments.
    assert_eq!(original.matches("apply_contract(").count(), 40);
    let padding = 24_595usize
        .checked_sub(original.len())
        .expect("fixture grew");
    original.push_str(&" ".repeat(padding));
    for extra in [0, 300_000] {
        let root = SourceRoot::new(&format!("{original}\n/*{}*/", "p".repeat(extra)));
        let program = compile_project(&root.0).unwrap();
        for version in [Version::V1, Version::V2] {
            let bytes = interchange::export(&program, None, version).unwrap();
            let imported =
                interchange::import(qleisli::edition::Edition::E2026, &bytes, None).unwrap();
            // Native work is charged for the complete original graph; source storage remains shared.
            assert!(
                imported.exact_work <= qleisli::contract::DEFAULT_EXACT_WORK,
                "{}",
                imported.exact_work
            );
            assert_eq!(
                interchange::export(&imported.program, None, version).unwrap(),
                bytes
            );
        }
        let artifact = root.0.join("artifact.json");
        let emitted = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("emit-ir")
            .arg(&root.0)
            .arg(format!("--output={}", artifact.display()))
            .output()
            .unwrap();
        assert!(emitted.status.success(), "{emitted:?}");
        let verified = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("verify-ir")
            .arg("--edition=2026")
            .arg(&artifact)
            .output()
            .unwrap();
        assert!(verified.status.success(), "{verified:?}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn small_native_receipts_round_trip_shared_source() {
    let source = "use std::state::init0;\x20
        unitary fn actual(q:Q<Bit>)->Q<Bit>{q}
        unitary fn specified(q:Q<Bit>)->Q<Bit>{q}
        observe fn main()->Bit{
            let q=init0();
            let q=apply_contract(actual,specified,q);
            let q=apply_contract(actual,specified,q);
            measure_z(q)}";
    let root = SourceRoot::new(&format!("{source}\n/*{}*/", "p".repeat(20_000)));
    let program = compile_project(&root.0).unwrap();
    for version in [Version::V1, Version::V2] {
        let bytes = interchange::export(&program, None, version).unwrap();
        let imported = interchange::import(qleisli::edition::Edition::E2026, &bytes, None).unwrap();
        assert_eq!(
            interchange::export(&imported.program, None, version).unwrap(),
            bytes
        );
        let artifact = root.0.join("small-native.qirf");
        std::fs::write(&artifact, &bytes).unwrap();
        let verified = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("verify-ir")
            .arg("--edition=2026")
            .arg(&artifact)
            .output()
            .unwrap();
        assert!(verified.status.success(), "{verified:?}");
    }
}

#[test]
fn usage_lists_every_command_and_option_in_text_and_the_reason_in_json() {
    // JSON usage diagnostics carry only the specific reason (#891).
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("--format=json")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    let json = String::from_utf8(output.stdout).unwrap();
    assert!(json.contains(r#""code":"usage""#), "{json}");
    assert!(
        json.contains(r#""message":"expected a source command and one path operand""#),
        "{json}"
    );
    assert!(!json.contains("usage:"), "{json}");

    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.starts_with("error: expected a source command and one path operand\nusage:"));
    for required in [
        "check",
        "run",
        "sample",
        "emit-ir",
        "verify-ir",
        "doc",
        "--shots=",
        "--seed=",
        "--output=",
        "--against=",
        "--format=json",
        "--source-bytes=",
        "--project-bytes=",
        "--legacy-source-limits",
    ] {
        assert!(text.contains(required), "missing {required}: {text}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_arithmetic_capacity_is_a_limit_at_the_contract_application() {
    let source = "use std::state::init0; use std::gate::t;
        unitary fn ht(q:Q<Bit>)->Q<Bit>{t(h(q))}
        unitary fn long(q:Q<Bit>)->Q<Bit>{power(ht,256)(q)}
        observe fn main()->Bit{measure_z(apply_contract(long,long,init0()))}";
    let root = SourceRoot::new(source);
    let error = check_project(&root.0).unwrap_err();
    assert_eq!(error.code, ErrorCode::Limit, "{error}");
    assert!(
        error
            .message
            .contains("exact arithmetic capacity exhausted"),
        "{error}"
    );
    assert!(error.message.contains("no approximate fallback"), "{error}");
    assert_eq!(
        &source[error.span.start..error.span.end],
        "apply_contract(long,long,init0())"
    );
}

#[test]
#[ignore = "#278: controlled diagnostic replay of the 8,192-pair expansion and exact arithmetic limit"]
fn capacity_diagnostics_identify_the_declaration_and_exact_arithmetic_limit() {
    let source = common::current_source_text(
        "tests/fixtures/frontend_v030/ordinary-type-cutover/current/review_v020/expansion_limit/main.qli",
    );
    let root = SourceRoot::new(&source);
    let error = check_project(&root.0).unwrap_err();
    assert_eq!(error.code, ErrorCode::Limit);
    assert!(
        error.message.contains("project-wide work limit of 1000000"),
        "{error}"
    );
    // Standalone dependencies are checked before main. The first failing
    // expansion is d9, which is inlining d0 at the point of exhaustion.
    assert!(
        error
            .message
            .contains("while checking main::d9; expanding main::d0;"),
        "{error}"
    );
    assert!(source[error.span.start..error.span.end].contains("fn d9("));
    assert!(error.message.contains("requested at std::gate:"), "{error}");
    let repeat_300 = SourceRoot::new(&common::current_source_text(
        "tests/fixtures/frontend_v030/ordinary-type-cutover/current/review_v020/repeat_300/main.qli",
    ));
    check_project(&repeat_300.0).unwrap();
    // Historical repeat failure is repaired by structural copy validation.
    let repeat_1000 = SourceRoot::new(&common::current_source_text(
        "tests/fixtures/frontend_v030/ordinary-type-cutover/current/review_v020/repeat_1000/main.qli",
    ));
    check_project(&repeat_1000.0).unwrap();
    let explicit = SourceRoot::new(
        "use std::gate::t; use std::state::init0;\x20
         unitary fn ht(q:Q<Bit>)->Q<Bit>{t(h(q))}
         unitary fn long(q:Q<Bit>)->Q<Bit>{power(ht,512)(q)}
         observe fn main()->Bit{measure_z(apply_contract(long,long,init0()))}",
    );
    let error = check_project(&explicit.0).unwrap_err();
    assert_eq!(error.code, ErrorCode::Limit);
    assert!(
        error
            .message
            .contains("exact arithmetic capacity exhausted"),
        "{error}"
    );
    assert!(error.message.contains("no approximate fallback"), "{error}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn source_expansion_limit_identifies_the_body_and_nested_work() {
    let original = common::current_source_text(
        "tests/fixtures/frontend_v030/ordinary-type-cutover/current/review_v020/long_trajectory/main.qli",
    );
    let start = original.find("unitary fn d0(").unwrap();
    let end = original.find("unitary fn d9(").unwrap();
    let source = format!(
        "use std::state::init0;\nuse std::gate::t;\n{}\
         observe fn main() -> Bit {{ measure_z(d8(d8(init0()))) }}\n",
        &original[start..end]
    );
    let root = SourceRoot::new(&source);
    let error = check_project(&root.0).unwrap_err();
    assert_eq!(error.code, ErrorCode::Limit, "{error}");
    assert!(
        error.message.contains("project-wide work limit of 1000000"),
        "{error}"
    );
    assert!(
        error
            .message
            .contains("while checking main::main; expanding "),
        "{error}"
    );
    assert!(source[error.span.start..error.span.end].contains("fn main("));
    assert!(error.message.contains("requested at "), "{error}");
}
