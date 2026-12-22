//! Closed ordinary nominal source execution, with fresh native typed results.
//! Numerical correlations are regressions, not source-preservation proofs.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
mod common;
use common::SourceRoot;
use qleisli::frontend::compile::{check_project, compile_project};
use qleisli::interchange::ordinary_root::Storage;
use qleisli::sim::{SimulationLimits, run_closed};

const FIRST: &str = r#"
enum Tri { Zero, One, Other }
struct Empty {}
struct Result { choice: Tri, flag: Bit, empty: Empty }

pub observe fn main() -> Result {
    let q = basis unit(()) as _ { 0 };
    let bit = measure_z(h(q));
    let tag = if bit { Tri::One } else { Tri::Zero };
    let (tag, flag) = match tag {
        Tri::Zero => (Tri::Zero, 0),
        Tri::One => (Tri::One, 1),
        Tri::Other => (Tri::Other, 0)
    };
    Result { empty: Empty {}, flag: flag, choice: tag }
}
"#;

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn affine_captures_follow_the_specialized_trip_count() {
    let root = SourceRoot::new(
        "struct Ticket { valid: Bit }
        fn empty[const n:Nat](t:Ticket)->Ticket {
            let _=for static i in n..n carry b=0 {let _=t; yield b;};
            t
        }
        fn count[const n:Nat](t:Ticket)->Bit requires n<=1 {
            for static i in 0..n carry b=0 {let u=t; yield u.valid;}
        }
        pub observe fn main()->(Bit,Bit) {
            (count[0](Ticket{valid:1}),count[1](empty[2](Ticket{valid:1})))
        }",
    );
    let program = compile_project(&root.0).unwrap();
    assert_eq!(
        run_closed(&program, SimulationLimits::default()).unwrap(),
        std::collections::BTreeMap::from([(vec![false, true], 1.0)])
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn classical_nominal_intermediates_execute_without_an_untyped_finite_table() {
    let cases: [(&str, &[(bool, f64)]); 4] = [
        (
            "enum Tri { A, B, C }\nclassical fn flag() -> Bit {\n    match Tri::C { Tri::A => 0, Tri::B => 0, Tri::C => 1 }\n}\nfn main() -> Bit { flag() }\n",
            &[(true, 1.0)],
        ),
        (
            "enum Tri { A, B, C }\nclassical fn leaf() -> Bit {\n    match Tri::C { Tri::A => 0, Tri::B => 0, Tri::C => 1 }\n}\nclassical fn middle() -> Bit { leaf() }\nclassical fn outer() -> Bit { not middle() }\nfn main() -> Bit { outer() }\n",
            &[(false, 1.0)],
        ),
        (
            "struct Empty {}\nstruct Packet { bit: Bit, empty: Empty }\nclassical fn bit() -> Bit { Packet { empty: Empty {}, bit: 1 }.bit }\nfn main() -> Bit { bit() }\n",
            &[(true, 1.0)],
        ),
        (
            "enum Tri { A, B, C }\nclassical fn choose(bit: Bit) -> Bit {\n    match Tri::C { Tri::A => bit, Tri::B => not bit, Tri::C => bit }\n}\nobserve fn main() -> Bit { choose(measure_z(h(init0()))) }\n",
            &[(false, 0.5), (true, 0.5)],
        ),
    ];
    for (source, expected) in cases {
        let root = SourceRoot::new(source);
        check_project(&root.0).unwrap();
        let program = compile_project(&root.0).unwrap();
        assert!(program.ordinary_result().is_some());
        let actual = run_closed(&program, SimulationLimits::default()).unwrap();
        assert_eq!(actual.len(), expected.len());
        for (bit, probability) in expected {
            assert!((actual[&vec![*bit]] - probability).abs() < 1e-12);
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn nominal_table_deferral_preserves_actual_consumers_and_unused_body_checks() {
    use qleisli::frontend::compile::ErrorCode;
    let root = SourceRoot::new(
        "enum Tri { A, B, C } classical fn unused() -> Bit { match Tri::C { Tri::A => 0, Tri::B => 0, Tri::C => 1 } } fn main() -> Bit { 0 }",
    );
    let program = compile_project(&root.0).unwrap();
    assert_eq!(
        run_closed(&program, SimulationLimits::default()).unwrap(),
        std::collections::BTreeMap::from([(vec![false], 1.0)])
    );
    let root = SourceRoot::new(
        "enum Tri { A, B, C } classical fn unused() -> Bit { match Tri::A { Tri::A => 0 } } fn main() -> Bit { 0 }",
    );
    let error = compile_project(&root.0).unwrap_err();
    assert_eq!(error.code, ErrorCode::TypeMismatch);
    assert!(error.message.contains("non-exhaustive match"));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn named_nominal_permutation_keeps_the_sibling_prelude_lookup() {
    let study = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/named-coin-v033/attempt-01");
    for case in ["named", "inline", "embedded"] {
        let root = study.join(case);
        check_project(&root).unwrap_or_else(|err| panic!("{case}: {err}"));
        let program = compile_project(&root).unwrap_or_else(|err| panic!("{case}: {err}"));
        assert_eq!(
            run_closed(&program, SimulationLimits::default()).unwrap(),
            std::collections::BTreeMap::from([(vec![true], 1.0)]),
            "{case}"
        );
    }
    check_project(&study.join("uninvoked")).unwrap();
    for (case, expected) in [("fixed", "not injective"), ("enc", "Isometry")] {
        let message = check_project(&study.join(case)).unwrap_err().to_string();
        assert!(message.contains(expected), "{case}: {message}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn project_runs_standalone_nominal_basis_with_the_original_body_scope() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/standalone-nominal-basis-v030/attempt-01/project");
    let program = compile_project(&root).unwrap();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-basis-context-v5")
    );
    assert!(!program.qmatch_source_checked());
    assert_eq!(
        run_closed(&program, SimulationLimits::default()).unwrap(),
        std::collections::BTreeMap::from([(vec![true], 1.0)])
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn project_checks_each_original_invocation_of_a_nominal_meaning() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "tests/fixtures/authoring_sessions/standalone-nominal-meaning-v030/attempt-01/project",
    );
    check_project(&root).unwrap();
    let program = compile_project(&root).unwrap();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-meaning-context-v5")
    );
    let probabilities = run_closed(&program, SimulationLimits::default()).unwrap();
    let expected = (1.0 + std::f64::consts::FRAC_1_SQRT_2) / 2.0;
    assert_eq!(probabilities.len(), 2);
    assert!((probabilities[&vec![false]] - expected).abs() < 1e-12);
    assert!((probabilities[&vec![true]] - (1.0 - expected)).abs() < 1e-12);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn called_and_unused_private_nominal_helpers_are_checked_without_exporting_them() {
    for (source, expected) in [
        (
            "enum E { A } fn helper()->E{E::A} observe fn main()->E{helper()}",
            vec![],
        ),
        (
            "enum E { A } fn helper()->E{E::A} observe fn main()->Bit{0}",
            vec![false],
        ),
        (
            "struct Empty {} fn helper()->Empty{Empty{}} observe fn main()->Empty{helper()}",
            vec![],
        ),
    ] {
        let root = SourceRoot::new(source);
        check_project(&root.0).unwrap();
        let program = compile_project(&root.0).unwrap();
        let actual = run_closed(&program, SimulationLimits::default()).unwrap();
        assert_eq!(actual, std::collections::BTreeMap::from([(expected, 1.0)]));
        let parsed = qleisli::frontend::compile::ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            std::collections::BTreeMap::from([("main".into(), source.into())]),
        )
        .unwrap();
        assert_eq!(
            parsed
                .instantiate("main::helper", Default::default(), Default::default())
                .unwrap_err()
                .code(),
            "visibility",
            "internal checking must not export the private source declaration"
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn actual_source_record_enum_and_match_keep_correlated_result_storage() {
    let root = SourceRoot::new(FIRST);
    check_project(&root.0).unwrap();
    let program = compile_project(&root.0).unwrap();
    let request = program
        .ordinary_result()
        .expect("actual typed result retained");
    let Storage::Record(origin, fields) = &request.storage else {
        panic!("record lost")
    };
    assert_eq!(origin.source, FIRST);
    assert_eq!(
        fields
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["choice", "flag", "empty"]
    );
    assert!(matches!(&fields[0].1, Storage::Enum(_, ids) if ids.len() == 2));
    assert!(matches!(&fields[2].1, Storage::Record(_, fields) if fields.is_empty()));
    let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
    let expected = [
        (vec![false, false, false], 0.5),
        (vec![true, false, true], 0.5),
    ];
    assert_eq!(distribution.len(), expected.len());
    for (bits, weight) in expected {
        assert!((distribution[&bits] - weight).abs() < 1e-12);
    }
    assert!((distribution.values().sum::<f64>() - 1.0).abs() < 1e-12);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn zero_width_nominal_result_and_public_observe_bound_survive_execution() {
    let root = SourceRoot::new("struct Empty {} pub observe fn main() -> Empty { Empty {} }");
    let program = compile_project(&root.0).unwrap();
    let request = program.ordinary_result().unwrap();
    assert_eq!(request.public_effect, qleisli::ir::Effect::Observe);
    assert!(matches!(&request.storage, Storage::Record(_, fields) if fields.is_empty()));
    let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
    assert_eq!(distribution.len(), 1);
    assert_eq!(distribution[&Vec::<bool>::new()], 1.0);
    assert!(program.portable_artifact().is_err());
    assert!(
        qleisli::interchange::export(&program, None, qleisli::interchange::Version::V2).is_err()
    );
    assert!(qleisli::interop::export_openqasm3(&program).is_err());
    assert!(qleisli::interop::export_qir_base(&program).is_err());
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn hidden_observation_refuses_and_quantum_nominal_helpers_are_checked() {
    let root = SourceRoot::new(&FIRST.replace("pub observe fn", "pub unitary fn"));
    assert_eq!(
        compile_project(&root.0).unwrap_err().code,
        qleisli::frontend::compile::ErrorCode::Effect
    );
    let root = SourceRoot::new(
        "enum Tri { A,B,C } pub unitary fn f(q:Q<Tri>)->Q<Tri>{q} observe fn main()->Bit{0}",
    );
    let actual = compile_project(&root.0).unwrap();
    assert_eq!(
        run_closed(&actual, SimulationLimits::default()).unwrap(),
        std::collections::BTreeMap::from([(vec![false], 1.0)])
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn checked_cli_reports_actual_result_scope_and_refuses_incomplete_export_before_writing() {
    use std::process::Command;
    let root = SourceRoot::new("struct Empty {} pub observe fn main() -> Empty { Empty {} }");
    let checked = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .args(["check", root.0.to_str().unwrap(), "--format=json"])
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stdout)
    );
    let text = String::from_utf8(checked.stdout).unwrap();
    assert!(text.contains("\"ordinary_result_checked\":true"));
    assert!(text.contains("\"source_preservation_verified\":false"));
    let output = root.0.join("unportable.qirf");
    let emitted = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .args(["emit-ir", root.0.to_str().unwrap(), "--format=json"])
        .arg(format!("--output={}", output.display()))
        .output()
        .unwrap();
    assert!(!emitted.status.success());
    assert!(!output.exists());
    assert!(
        String::from_utf8(emitted.stdout)
            .unwrap()
            .contains("typed artifact/request transport")
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn foreign_nominal_outputs_and_intermediates_use_typed_native_execution() {
    let labels = "pub enum Tri { A,B,C }";
    let root = SourceRoot::new("use labels::Tri; pub observe fn main()->Tri{Tri::C}");
    root.write("labels.qli", labels);
    let program = compile_project(&root.0).unwrap();
    let request = program.ordinary_result().unwrap();
    assert!(
        matches!(&request.storage,Storage::Enum(origin,_) if origin.module=="labels" && origin.source==labels)
    );
    let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
    assert_eq!(distribution.len(), 1);
    assert_eq!(distribution[&vec![false, true]], 1.0);
    let root = SourceRoot::new(
        "use labels::Tri; pub observe fn main()->Bit{let t=Tri::C;match t{Tri::A=>0,Tri::B=>0,Tri::C=>1}}",
    );
    root.write("labels.qli", labels);
    let program = compile_project(&root.0).unwrap();
    assert!(program.ordinary_result().is_some());
    let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
    assert_eq!(distribution, [(vec![true], 1.0)].into_iter().collect());
    let root = SourceRoot::new(
        "enum Tri{A,B,C} pub observe fn main()->Bit{let t=Tri::C;match t{Tri::A=>0,Tri::B=>0,Tri::C=>1}}",
    );
    let program = compile_project(&root.0).unwrap();
    assert!(
        program.ordinary_result().is_some(),
        "same-source intermediates use the typed gate"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn ordinary_helper_body_binds_foreign_nominal_reexports() {
    use qleisli::edition::Edition;
    use qleisli::interchange::native::Kernel;

    let root = SourceRoot::new(include_str!(
        "fixtures/authoring_sessions/ordinary-body-provenance-v030/attempt-01/main.qli"
    ));
    root.write(
        "facade.qli",
        include_str!(
            "fixtures/authoring_sessions/ordinary-body-provenance-v030/attempt-01/facade.qli"
        ),
    );
    root.write(
        "labels.qli",
        include_str!(
            "fixtures/authoring_sessions/ordinary-body-provenance-v030/attempt-01/labels.qli"
        ),
    );
    let program = compile_project(&root.0).unwrap();
    assert!(program.ordinary_result().is_some());
    let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
    assert_eq!(distribution, [(vec![true], 1.0)].into_iter().collect());

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let request = program.request().unwrap();
    kernel
        .check_ordinary_root(program.artifact(), request)
        .unwrap();
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    assert_eq!(artifact.matches("pub use labels::Tri").count(), 1);
    let private = artifact.replacen("pub use labels::Tri", "use labels::Tri", 1);
    let error = kernel
        .check_ordinary_root(private.as_bytes(), request)
        .unwrap_err();
    assert!(
        error.message.contains("Lean native checker rejected"),
        "{error}"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn general_ordinary_parameters_use_all_input_native_checks_and_actual_closed_callers() {
    type Expected = &'static [(&'static [bool], f64)];
    type Case = (&'static str, &'static str, Expected);
    let cases: &[Case] = &[
        (
            "enum-function",
            r###"enum Tri { A, B, C }
pub observe fn cycle(value: Tri) -> Tri {
    match value { Tri::A => Tri::B, Tri::B => Tri::C, Tri::C => Tri::A }
}
pub observe fn main() -> Tri { cycle(Tri::C) }
"###,
            &[(&[false, false], 1.0)],
        ),
        (
            "measured-enum-call",
            r###"enum Tri { A, B, C }
pub observe fn cycle(value: Tri) -> Tri {
    match value { Tri::A => Tri::B, Tri::B => Tri::C, Tri::C => Tri::A }
}
pub observe fn main() -> Tri {
    let q = basis unit(()) as _ { 0 };
    let bit = measure_z(h(q));
    let value = if bit { Tri::B } else { Tri::A };
    cycle(value)
}
"###,
            &[(&[true, false], 0.5), (&[false, true], 0.5)],
        ),
        (
            "record-function",
            r###"enum Tri { A, B, C }
struct Empty {}
struct Row { tag: Tri, flag: Bit, empty: Empty }
pub observe fn flip(row: Row) -> Row {
    Row { empty: Empty {}, flag: not row.flag, tag: row.tag }
}
pub observe fn main() -> Row {
    flip(Row { empty: Empty {}, flag: 0, tag: Tri::C })
}
"###,
            &[(&[false, true, true], 1.0)],
        ),
        (
            "zero-width-arguments",
            r###"enum Tri { A, B, C }
struct Empty {}
pub fn select(empty: Empty, tag: Tri, unit_value: Unit, word: Bits<0>) -> Tri { tag }
pub observe fn main() -> Tri { select(Empty {}, Tri::C, (), empty_bits()) }
"###,
            &[(&[false, true], 1.0)],
        ),
        (
            "tuple-parameter",
            r###"enum Tri { A, B, C }
pub fn flag((tag, bit): (Tri, Bit)) -> Bit {
    match tag { Tri::A => bit, Tri::B => not bit, Tri::C => bit }
}
pub observe fn main() -> Bit { flag((Tri::B, 0)) }
"###,
            &[(&[true], 1.0)],
        ),
        (
            "private-parameter-helper",
            r###"enum Tri { A, B, C }
fn helper(value: Tri) -> Tri { value }
pub observe fn main() -> Tri { helper(Tri::C) }
"###,
            &[(&[false, true], 1.0)],
        ),
    ];
    for (name, source, expected) in cases {
        let root = SourceRoot::new(source);
        check_project(&root.0).unwrap_or_else(|error| panic!("{name}: {error}"));
        let program = compile_project(&root.0).unwrap_or_else(|error| panic!("{name}: {error}"));
        let actual = run_closed(&program, SimulationLimits::default()).unwrap();
        assert_eq!(actual.len(), expected.len(), "{name}: {actual:?}");
        for (bits, weight) in *expected {
            assert!(
                (actual.get(*bits).unwrap_or(&-1.0) - weight).abs() < 1e-12,
                "{name}: {bits:?} {actual:?}"
            );
        }
        assert!(
            program.ordinary_result().is_some(),
            "{name}: typed caller disappeared"
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn original_type_imports_and_reexports_reach_closed_ordinary_execution() {
    use qleisli::interchange::carrier::Atom;
    type Dependency = (&'static str, &'static str);
    type Case = (
        &'static str,
        &'static str,
        &'static [Dependency],
        &'static [bool],
    );
    let labels = "pub enum Tri { A, B, C }\n";
    let cases: &[Case] = &[
        (
            "direct-control",
            "use labels::Tri; pub observe fn main() -> Tri { Tri::C }\n",
            &[],
            &[false, true],
        ),
        (
            "public-reexport",
            "use facade::Tri; pub observe fn main() -> Tri { Tri::C }\n",
            &[("facade.qli", "pub use labels::Tri;\n")],
            &[false, true],
        ),
        (
            "two-reexports",
            "use facade::Tri; pub observe fn main() -> Tri { Tri::C }\n",
            &[
                ("facade.qli", "pub use bridge::Tri;\n"),
                ("bridge.qli", "pub use labels::Tri;\n"),
            ],
            &[false, true],
        ),
        (
            "parameter-reexport",
            "use facade::Tri; pub observe fn cycle(value: Tri) -> Tri { match value { Tri::A => Tri::B, Tri::B => Tri::C, Tri::C => Tri::A } } pub observe fn main() -> Tri { cycle(Tri::C) }\n",
            &[("facade.qli", "pub use labels::Tri;\n")],
            &[false, false],
        ),
    ];
    for (name, source, dependencies, expected) in cases {
        let root = SourceRoot::new(source);
        root.write("labels.qli", labels);
        for (path, text) in *dependencies {
            root.write(path, text);
        }
        check_project(&root.0).unwrap_or_else(|error| panic!("{name}: {error}"));
        let program = compile_project(&root.0).unwrap_or_else(|error| panic!("{name}: {error}"));
        let request = program.ordinary_result().expect("typed root retained");
        assert!(request.parameters.is_empty());
        assert_eq!(request.input_rows, vec![Vec::<bool>::new()]);
        assert_eq!(request.public_effect, qleisli::ir::Effect::Observe);
        let [Atom::Enum(origin, variants)] = request.basis.as_slice() else {
            panic!("{name}: original enum basis lost")
        };
        assert_eq!(origin.module, "labels");
        assert_eq!(origin.source, labels);
        assert_eq!(variants, &["A", "B", "C"]);
        assert!(matches!(&request.storage, Storage::Enum(stored, ids)
            if stored == origin && ids == &program.raw().classical_outputs && ids.len() == 2));
        assert_eq!(
            program.request(),
            Some(request.encode().unwrap().as_slice())
        );
        assert_eq!(
            run_closed(&program, SimulationLimits::default()).unwrap(),
            std::collections::BTreeMap::from([(expected.to_vec(), 1.0)]),
            "{name}"
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn recursive_public_field_imports_and_zero_width_reexports_keep_nominal_storage() {
    let labels = "pub enum Tri { A, B, C }\n";
    let packet = "use facade::Tri; pub struct Packet { pub tag: Tri, pub flag: Bit }\n";
    let root = SourceRoot::new(
        "use packet::Packet; use facade::Tri; pub observe fn main() -> Packet { Packet { tag: Tri::C, flag: 1 } }\n",
    );
    root.write("labels.qli", labels);
    root.write("facade.qli", "pub use labels::Tri;\n");
    root.write("packet.qli", packet);
    check_project(&root.0).unwrap();
    let program = compile_project(&root.0).unwrap();
    let Storage::Record(origin, fields) = &program.ordinary_result().unwrap().storage else {
        panic!("record storage lost")
    };
    assert_eq!(origin.module, "packet");
    assert_eq!(origin.source, packet);
    assert_eq!(
        fields
            .iter()
            .map(|field| field.0.as_str())
            .collect::<Vec<_>>(),
        ["tag", "flag"]
    );
    assert!(matches!(&fields[0].1, Storage::Enum(origin, ids)
        if origin.module == "labels" && origin.source == labels && ids.len() == 2));
    assert!(matches!(&fields[1].1, Storage::Bit(_)));
    assert_eq!(
        run_closed(&program, SimulationLimits::default()).unwrap(),
        std::collections::BTreeMap::from([(vec![false, true, true], 1.0)])
    );

    let labels = "pub struct Empty {}\n";
    let root = SourceRoot::new("use facade::Empty; pub observe fn main() -> Empty { Empty {} }\n");
    root.write("labels.qli", labels);
    root.write("facade.qli", "pub use labels::Empty;\n");
    check_project(&root.0).unwrap();
    let program = compile_project(&root.0).unwrap();
    assert!(matches!(&program.ordinary_result().unwrap().storage,
        Storage::Record(origin, fields)
        if origin.module == "labels" && origin.source == labels && fields.is_empty()));
    assert!(program.raw().classical_outputs.is_empty());
    assert_eq!(
        run_closed(&program, SimulationLimits::default()).unwrap(),
        std::collections::BTreeMap::from([(vec![], 1.0)])
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn import_closure_does_not_bypass_privacy_category_or_unused_body_checks() {
    for (name, labels, facade) in [
        ("private", "pub enum Tri { A, B, C }", "use labels::Tri;"),
        (
            "category",
            "pub fn Tri() -> Bit { 0 }",
            "pub use labels::Tri;",
        ),
        (
            "unused-body",
            "pub enum Tri { A, B, C }",
            "pub use labels::Tri; fn broken() -> Bit { () }",
        ),
    ] {
        let root = SourceRoot::new("use facade::Tri; pub observe fn main() -> Tri { Tri::C }");
        root.write("labels.qli", labels);
        root.write("facade.qli", facade);
        assert!(check_project(&root.0).is_err(), "{name}");
        assert!(compile_project(&root.0).is_err(), "{name}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn named_coin_variants_keep_any_exact_work_refusal_in_local_source() {
    // #1335. A future implementation can accept these equivalent variants.
    // Until then, a refusal must identify the project work and its callers.
    let coin =
        include_str!("fixtures/authoring_sessions/named-coin-v033/attempt-01/named/main.qli");
    for text in [
        format!("// {}\n{coin}", "a".repeat(48)),
        coin.replace("Coin", "CoinFace"),
        format!("{coin}\nclassical fn unused(c: Coin) -> Bit {{ code(c) }}\n"),
    ] {
        let root = SourceRoot::new(&text);
        if let Err(error) = qleisli::frontend::compile::check_project_diagnostic(&root.0) {
            assert_eq!(error.code, "limit", "{error:?}");
            let primary = error.primary.unwrap();
            assert!(primary.path.ends_with("main.qli"), "{primary:?}");
            assert!(
                error.message.contains("main::flip at main:"),
                "{}",
                error.message
            );
            assert!(error.message.contains("exact matrix work budget exhausted"));
            if error.message.contains("Showing the largest local check") {
                assert!(error.message.contains("reached in std::"));
            }
        }
    }
}
