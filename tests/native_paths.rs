use qleisli::interchange::native::Kernel;

#[test]
fn raw_transport_rejects_excessive_nesting_before_serialization() {
    use qleisli::contract::BasisType;
    use qleisli::interchange::{RootInterface, Version};
    use qleisli::ir::{ClassicalId, Effect, RawOp, RawProgram};
    let kernel = Kernel::new(
        "/missing-explicit-native-kernel",
        qleisli::edition::Edition::E2026,
    );
    let mut program = RawProgram {
        quantum_inputs: vec![],
        classical_inputs: vec![],
        operations: vec![],
        quantum_outputs: vec![],
        classical_outputs: vec![],
        declared_effect: Effect::Unitary,
    };
    for _ in 0..65 {
        program.operations = vec![RawOp::ClassicalBranch {
            condition: ClassicalId(0),
            then_ops: std::mem::take(&mut program.operations),
            else_ops: vec![],
            quantum_phis: vec![],
            classical_phis: vec![],
        }];
    }
    assert_eq!(kernel.verify(&program).unwrap_err().code, "limit");
    program.operations.clear();
    let mut input = BasisType::Unit;
    for _ in 0..33 {
        input = BasisType::pair(input, BasisType::Unit);
    }
    let interface = RootInterface {
        input,
        output: BasisType::Unit,
    };
    assert_eq!(
        kernel
            .check_raw(&program, Some(&interface), Version::V2, None)
            .unwrap_err()
            .code,
        "limit"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_report_retains_the_exact_artifact_request_and_reconstructed_program() {
    let kernel = Kernel::new(
        std::env::var_os("QLEISLI_KERNEL").expect("explicit native checker"),
        qleisli::edition::Edition::E2026,
    );
    let mut bytes = include_bytes!("fixtures/verification_v022/finite/t.v2.qirf").to_vec();
    let mut request = br#"{"format":"qleisli.request","version":1,"signature":{"tag":"bit"},"meaning":{"tag":"phase8","table":[0,1]},"source_snapshot":null}"#.to_vec();
    let checked = kernel.check(&bytes, Some(&request)).unwrap();
    let before = checked.program().raw().clone();
    bytes.fill(0);
    request.fill(0);
    assert!(checked.artifact().starts_with(b"{\"evidence\""));
    assert!(checked.request().unwrap().starts_with(b"{\"format\""));
    assert!(checked.imported().request_checked);
    assert!(checked.native_exact_work() > 0);
    assert_eq!(checked.program().raw(), &before);
    assert!(kernel.check(&bytes, Some(&request)).is_err());
    assert!(kernel.check(checked.artifact(), Some(b"")).is_err());
    assert_eq!(checked.into_program().raw(), &before);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn raw_exports_conversions_and_native_reports_share_the_original_byte_gate() {
    use qleisli::contract::BasisType;
    use qleisli::interchange::{self, RootInterface, Version};
    use qleisli::ir::{RawOp, TokenId};
    let kernel = Kernel::new(
        std::env::var_os("QLEISLI_KERNEL").unwrap(),
        qleisli::edition::Edition::E2026,
    );
    let bytes = include_bytes!("fixtures/verification_v022/finite/t.v2.qirf");
    let program = interchange::import(qleisli::edition::Edition::E2026, bytes, None)
        .unwrap()
        .program;
    let request = br#"{"format":"qleisli.request","version":1,"signature":{"tag":"bit"},"meaning":{"tag":"phase8","table":[0,1]},"source_snapshot":null}"#;
    let interface = RootInterface {
        input: BasisType::Bit,
        output: BasisType::Bit,
    };
    let checked = kernel
        .check_raw(program.raw(), Some(&interface), Version::V2, Some(request))
        .unwrap();
    let native = kernel
        .inspect(checked.artifact(), checked.request())
        .unwrap();
    assert_eq!(native.artifact(), checked.artifact());
    assert_eq!(native.request(), checked.request());
    // The original decision is identical; literal-caller comparison adds
    // separately accounted work before authorizing the execution view.
    assert!(native.exact_work() < checked.native_exact_work());
    for version in [Version::V1, Version::V2] {
        let converted = kernel
            .convert(checked.artifact(), version, Some(request))
            .unwrap();
        assert_eq!(converted.program().raw(), program.raw());
    }
    assert_eq!(
        kernel.verify(program.raw()).unwrap().program().raw(),
        program.raw()
    );
    assert_eq!(
        kernel.check_program(&program).unwrap().program().raw(),
        program.raw()
    );
    assert_eq!(
        kernel
            .check_with_meanings(&program, Some(&interface), &[], Some(request))
            .unwrap()
            .program()
            .raw(),
        program.raw()
    );
    let mut invalid = program.raw().clone();
    invalid
        .operations
        .push(RawOp::Discard { input: TokenId(0) });
    assert!(kernel.verify(&invalid).is_err());
    let mut wrong = request.to_vec();
    let offset = wrong.windows(3).position(|w| w == b"0,1").unwrap();
    wrong[offset] = b'4';
    assert!(
        kernel
            .check_raw(program.raw(), Some(&interface), Version::V2, Some(&wrong))
            .is_err()
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn finite_admission_retains_coefficient_and_independent_request() {
    use qleisli::edition::Edition;
    use qleisli::interchange::native::CoefficientParadigm;

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let artifact = include_bytes!("fixtures/verification_v022/finite/t.v2.qirf");
    let request = br#"{"format":"qleisli.request","version":1,"signature":{"tag":"bit"},"meaning":{"tag":"phase8","table":[0,1]},"source_snapshot":null}"#;
    let wrong = br#"{"format":"qleisli.request","version":1,"signature":{"tag":"bit"},"meaning":{"tag":"phase8","table":[0,0]},"source_snapshot":null}"#;
    for paradigm in [CoefficientParadigm::R3, CoefficientParadigm::RInfinity] {
        let first = kernel
            .check_finite_in_paradigm(artifact, Some(request), paradigm)
            .unwrap();
        assert_eq!(first.program().coefficient_paradigm(), Some(paradigm));
        assert_eq!(first.request(), Some(request.as_slice()));
        let rechecked = kernel.check_program(first.program()).unwrap();
        assert_eq!(rechecked.program().coefficient_paradigm(), Some(paradigm));
        assert_eq!(rechecked.artifact(), artifact);
        assert_eq!(rechecked.request(), first.request());
        assert_eq!(
            kernel
                .check_finite_in_paradigm(artifact, Some(wrong), paradigm)
                .unwrap_err()
                .code,
            "contract"
        );
        let report = std::process::Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .args([
                "verify-ir",
                concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/tests/fixtures/verification_v022/finite/t.v2.qirf"
                ),
                "--edition=2026",
                "--format=json",
            ])
            .arg(format!("--paradigm={}", paradigm.as_str()))
            .output()
            .unwrap();
        assert!(report.status.success(), "{:?}", report);
        assert!(String::from_utf8(report.stdout).unwrap().contains(&format!(
            "\"coefficient_paradigm\":\"{}\"",
            paradigm.as_str()
        )));
    }
}
