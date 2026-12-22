//! Full runtime interfaces reach fresh native checking from original source.
//! These small regressions do not prove source or numerical preservation.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod common;
use common::SourceRoot;
use qleisli::edition::Edition;
use qleisli::frontend::compile::{ParsedProgram, compile_project};
use qleisli::interchange::carrier::Atom as Basis;
use qleisli::interchange::native::Kernel;
use qleisli::interchange::runtime_root::{Atom, Storage};
use qleisli::sim::{SimulationLimits, run_closed};
use std::collections::BTreeMap;

fn kernel() -> Kernel {
    Kernel::new(
        std::env::var_os("QLEISLI_KERNEL").expect("explicit native test gate"),
        Edition::E2026,
    )
}

fn selected(source: &str) -> qleisli::frontend::compile::SelectedRuntimeProgram {
    selected_at(source, "main::keep")
}

fn selected_at(source: &str, entry: &str) -> qleisli::frontend::compile::SelectedRuntimeProgram {
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    compile_selected(&parsed, entry, Some(source))
}

fn compile_selected(
    parsed: &ParsedProgram,
    entry: &str,
    source: Option<&str>,
) -> qleisli::frontend::compile::SelectedRuntimeProgram {
    parsed
        .instantiate_runtime_with_types(
            entry,
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel())
        .unwrap_or_else(|error| {
            if let Some(source) = source {
                panic!("{error:?}\nOriginal test source:\n{source}");
            }
            panic!("{error:?}");
        })
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_entry_producer_work_names_the_limit_crossed_by_a_wrapper() {
    // #1204. The same phase-estimation body runs directly under either name.
    // One extra call adds declaration and expansion work to the typed producer.
    let regs = "use std::state::init0;
        use std::structure::{empty, consume_empty};
        pub isometry fn zeros3() -> Q<Bits<3>> {
            put_bit[3, 2](init0(), put_bit[2, 1](init0(), put_bit[1, 0](init0(), empty())))
        }
        pub unitary fn spread3(q: Q<Bits<3>>) -> Q<Bits<3>> {
            qfor static k in 0..3 carry register = q {
                let (b, rest) = take_bit[3, k](register);
                yield put_bit[3, k](h(b), rest);
            }
        }
        pub observe fn read3(q: Q<Bits<3>>) -> ((Bit, Bit), Bit) {
            let (a, rest) = take_bit[3, 0](q);
            let (b, rest) = take_bit[2, 0](rest);
            let (c, rest) = take_bit[1, 0](rest);
            consume_empty(rest);
            ((measure_z(a), measure_z(b)), measure_z(c))
        }";
    let phase = "use regs::{zeros3, spread3, read3};
        use std::gate::{s, t, x, z};
        use std::state::init0;
        use std::transform::qft;
        pub observe fn estimate_t() -> ((Bit, Bit), Bit) {
            let counting = spread3(zeros3());
            let target = x(init0());
            let (c, rest) = take_bit[3, 0](counting);
            let (c, target) = controlled(t)(c, target);
            let counting = put_bit[3, 0](c, rest);
            let (c, rest) = take_bit[3, 1](counting);
            let (c, target) = controlled(s)(c, target);
            let counting = put_bit[3, 1](c, rest);
            let (c, rest) = take_bit[3, 2](counting);
            let (c, target) = controlled(z)(c, target);
            let counting = put_bit[3, 2](c, rest);
            discard(target);
            read3(adjoint(qft[3])(counting))
        }";
    for (module, name) in [("pe", "run"), ("phase", "estimate_t")] {
        let parsed = ParsedProgram::parse(
            Edition::E2026,
            BTreeMap::from([
                ("regs".into(), regs.into()),
                (module.into(), phase.replace("estimate_t", name)),
            ]),
        )
        .unwrap();
        let direct = compile_selected(&parsed, &format!("{module}::{name}"), None);
        let values = run_closed(direct.program(), SimulationLimits::default()).unwrap();
        assert!((values[&vec![true, false, false]] - 1.0).abs() < 1e-12);
    }

    let wrapper = "use phase::estimate_t;
        pub observe fn run() -> ((Bit, Bit), Bit) { estimate_t() }";
    let error = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([
            ("regs".into(), regs.into()),
            ("phase".into(), phase.into()),
            ("pe".into(), wrapper.into()),
        ]),
    )
    .unwrap()
    .instantiate_runtime_with_types(
        "pe::run",
        Default::default(),
        Default::default(),
        Default::default(),
    )
    .unwrap()
    .compile_runtime_with_kernel(&kernel())
    .unwrap_err();
    assert_eq!(error.code, "limit", "{error:?}");
    assert!(
        error
            .message
            .contains("selected-entry producer work limit of 100000 while checking "),
        "{error:?}"
    );
    assert!(!error.message.contains("project-wide"), "{error:?}");
    // #1288. The caller adds the category and the location once.
    assert!(
        error.message.starts_with("source expansion exceeds "),
        "{error:?}"
    );
    assert_eq!(
        error.message.matches(" while checking ").count(),
        1,
        "{error:?}"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn producer_work_refusal_at_a_declaration_names_it_once() {
    // #1288. The shipped lesson crosses the selected producer limit while a
    // bundled declaration is charged. Each reporting layer adds its own context.
    let lesson = include_str!("../examples/shor15_lesson/main.qli");
    let exported = lesson.replace("\nobserve fn main()", "\npub observe fn main()");
    assert_ne!(exported, lesson);
    let parsed =
        ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), exported)])).unwrap();
    let error = parsed
        .instantiate_ordinary_with_types(
            "main::main",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_ordinary_with_kernel(&kernel())
        .err()
        .unwrap();
    assert_eq!(error.code, "limit", "{error:?}");
    assert!(
        error.message.starts_with(
            "source expansion exceeds the selected-entry producer work limit of 100000 \
             while checking std::transform::phase_gradient; "
        ),
        "{error:?}"
    );
    assert_eq!(
        error.message.matches(" while checking ").count(),
        1,
        "{error:?}"
    );
    assert!(!error.message.contains("imit: "), "{error:?}");
}

fn recorded_inline_arm(project: &str, first_diagnostic: &str) -> ParsedProgram {
    assert!(first_diagnostic.contains(r#""outcome":"error""#));
    assert!(first_diagnostic.contains(r#""code":"invalid_ir""#));
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(project)
        .join("main.qli");
    ParsedProgram::load(BTreeMap::from([("main".into(), path)])).unwrap()
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn mixed_access_requires_the_actual_original_body_and_marked_ports() {
    use qleisli::interchange::qmatch::v5::{ACCESS_PROFILE, Request};

    let source = "#![no_implicit_prelude]
        unitary fn turn(marker: Unit, q: Q<Bit>) -> Q<Bit> { h(q) }
        pub unitary fn probe(q: Q<Bit>) -> Q<Bit> { turn((),excl q); q }
        pub unitary fn nested(q: Q<Bit>) -> Q<Bit> { probe(q) }";
    let explicit = source.replace("turn((),excl q); q", "turn((),q)");
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    assert!(
        !parsed
            .requires_typed_runtime_transport("main::turn")
            .unwrap()
    );
    for entry in ["main::probe", "main::nested"] {
        assert!(parsed.requires_typed_runtime_transport(entry).unwrap());
        let accepted = compile_selected(&parsed, entry, Some(source));
        let expected = selected_at(&explicit, entry);
        let program = accepted.program();
        assert_eq!(program.source_body_scope(), Some(ACCESS_PROFILE));
        assert_eq!(program.raw(), expected.program().raw());
        let request = program.request().expect("independent access request");
        assert!(Request::decode(request).unwrap().standalone_access);
        kernel().check_program(program).unwrap();

        // H is permitted for the written excl, while the same emitted H
        // cannot preserve the sectors of the replacement ctrl argument.
        let original = std::str::from_utf8(program.artifact()).unwrap();
        assert_eq!(original.matches("turn((),excl q)").count(), 1);
        let changed = original.replacen("turn((),excl q)", "turn((),ctrl q)", 1);
        let failure = kernel()
            .check_qmatch_source_v5(changed.as_bytes(), request)
            .unwrap_err();
        assert_eq!(failure.code, "contract", "{failure}");
    }

    let basis_only = "#![no_implicit_prelude]
        pub enum Flag { A, B, C }
        pub unitary fn probe(q: Q<Flag>) -> Q<Flag> { basis q as value {value} }";
    let accepted = selected_at(basis_only, "main::probe");
    let program = accepted.program();
    let mut missing_access = Request::decode(program.request().unwrap()).unwrap();
    missing_access.standalone_access = true;
    let failure = kernel()
        .check_qmatch_source_v5(program.artifact(), &missing_access.encode().unwrap())
        .unwrap_err();
    assert_eq!(failure.code, "contract", "{failure}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn declared_access_requires_the_original_role_and_raw_action() {
    use qleisli::interchange::qmatch::v5::ACCESS_PROFILE;
    use qleisli::ir::{RawOp, SingleGate};

    let source = "#![no_implicit_prelude]
        pub unitary fn flip(target: excl Q<Bit>) -> Unit {
            h(excl target);
            ()
        }
        pub unitary fn probe(target: Q<Bit>) -> Q<Bit> {
            flip(excl target);
            target
        }";
    let accepted = selected_at(source, "main::probe");
    let program = accepted.program();
    assert_eq!(program.source_body_scope(), Some(ACCESS_PROFILE));
    let explicit = selected_at(
        "#![no_implicit_prelude]\npub unitary fn probe(target: Q<Bit>) -> Q<Bit> { h(target) }",
        "main::probe",
    );
    assert_eq!(program.raw(), explicit.program().raw());
    kernel().check_program(program).unwrap();

    // A Unit parameter remains symbolic when the native checker reads the
    // callee. Returning it must thread exactly the same updated owner as ().
    let unit_parameter = "#![no_implicit_prelude]
        unitary fn turn(tag: Unit, q: excl Q<Bit>) -> Unit { h(excl q); tag }
        pub unitary fn probe(q: Q<Bit>) -> Q<Bit> { turn((), excl q); q }";
    let symbolic = selected_at(unit_parameter, "main::probe");
    assert_eq!(symbolic.program().source_body_scope(), Some(ACCESS_PROFILE));
    assert_eq!(symbolic.program().raw(), explicit.program().raw());
    kernel().check_program(symbolic.program()).unwrap();

    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let request = program.request().unwrap();
    let marker = "target: excl Q<Bit>";
    assert_eq!(artifact.matches(marker).count(), 1);
    let changed = artifact.replacen(marker, "target: ctrl Q<Bit>", 1);
    let refusal = kernel()
        .check_qmatch_source_v5(changed.as_bytes(), request)
        .unwrap_err();
    assert_eq!(refusal.code, "contract", "{refusal}");

    let mut different = program.raw().clone();
    let [RawOp::Gate { gate, .. }] = different.operations.as_mut_slice() else {
        panic!("the declared body must retain its written Hadamard");
    };
    assert_eq!(*gate, SingleGate::H);
    *gate = SingleGate::X;
    kernel().verify(&different).unwrap();
    assert_eq!(artifact.matches(r#""gate":"h""#).count(), 1);
    let changed = artifact.replacen(r#""gate":"h""#, r#""gate":"x""#, 1);
    let refusal = kernel()
        .check_qmatch_source_v5(changed.as_bytes(), request)
        .unwrap_err();
    assert_eq!(refusal.code, "contract", "{refusal}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn declared_control_reaches_the_original_raw_sectors() {
    use qleisli::interchange::qmatch::v5::ACCESS_PROFILE;

    let source = "#![no_implicit_prelude]
        pub unitary fn turn(target: ctrl Q<Bit>) -> Unit {
            phase[1,1](ctrl target);
            ()
        }
        pub unitary fn probe(target: Q<Bit>) -> Q<Bit> {
            turn(ctrl target);
            target
        }";
    let accepted = selected_at(source, "main::probe");
    let program = accepted.program();
    assert_eq!(program.source_body_scope(), Some(ACCESS_PROFILE));
    kernel().check_program(program).unwrap();

    let changed = source.replace("phase[1,1](ctrl target)", "h(excl target)");
    let parsed =
        ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), changed)])).unwrap();
    let error = parsed
        .instantiate_runtime_with_types(
            "main::probe",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel())
        .expect_err("Hadamard changes the declared control sector");
    assert_eq!(error.code, "contract");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn specialized_declared_access_requires_the_original_basis_actual() {
    use qleisli::interchange::qmatch::v5::ACCESS_PROFILE;

    let source = "#![no_implicit_prelude]
        pub unitary fn mark[const A:Basis](target: excl Q<A>) -> Unit {
            global_phase_eighth(excl target);
            ()
        }
        pub unitary fn probe(target: Q<Bit>) -> Q<Bit> {
            mark[type(Bit)](excl target);
            target
        }";
    let accepted = selected_at(source, "main::probe");
    let program = accepted.program();
    assert_eq!(program.source_body_scope(), Some(ACCESS_PROFILE));
    let explicit = selected_at(
        "#![no_implicit_prelude]
         pub unitary fn probe(target: Q<Bit>) -> Q<Bit> { global_phase_eighth(target) }",
        "main::probe",
    );
    assert_eq!(program.raw(), explicit.program().raw());
    kernel().check_program(program).unwrap();

    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let original = "mark[type(Bit)](excl target)";
    assert_eq!(artifact.matches(original).count(), 1);
    let wrong = artifact.replacen(original, "mark[type(Bits<1>)](excl target)", 1);
    let failure = kernel()
        .check_qmatch_source_v5(wrong.as_bytes(), program.request().unwrap())
        .unwrap_err();
    assert_eq!(failure.code, "contract", "{failure}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn mixed_ctrl_dormant_check_requires_the_same_original_occurrence() {
    use qleisli::interchange::qmatch::v5::ACCESS_PROFILE;

    let source = "#![no_implicit_prelude]
        unitary fn turn(tag: Unit, q: Q<Bit>) -> Q<Bit> { phase[1,1](q) }
        pub unitary fn probe(tag: Unit, q: Q<Bit>) -> Q<Bit> {
            turn(tag,ctrl q); q
        }";
    let expected = source.replace("turn(tag,ctrl q); q", "turn(tag,q)");
    let accepted = selected_at(source, "main::probe");
    let explicit = selected_at(&expected, "main::probe");
    assert_eq!(accepted.program().source_body_scope(), Some(ACCESS_PROFILE));
    assert_eq!(accepted.program().raw(), explicit.program().raw());
    kernel().check_program(accepted.program()).unwrap();

    let with_uncovered_call = format!(
        "{source}
        unitary fn elsewhere(q: Q<Bit>) -> Q<Bit> {{ turn((),ctrl q); q }}"
    );
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), with_uncovered_call)]),
    )
    .unwrap();
    let failure = parsed
        .instantiate_runtime_with_types(
            "main::probe",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel())
        .expect_err("a different original occurrence needs its own replay");
    assert_eq!(failure.code, "unsupported", "{failure:?}");
    assert!(
        failure
            .message
            .contains("independent replay of this original call"),
        "{failure:?}"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn nested_mixed_ctrl_replays_the_original_module_and_call() {
    use qleisli::interchange::qmatch::v5::{ACCESS_PROFILE, Request};

    let source = "#![no_implicit_prelude]
        pub unitary fn outer(q: Q<Bit>) -> Q<Bit> { helpers::inner(q) }";
    let helpers = "#![no_implicit_prelude]
        unitary fn turn(tag: Unit, q: Q<Bit>) -> Q<Bit> { phase[1,1](q) }
        pub unitary fn inner(q: Q<Bit>) -> Q<Bit> { turn((),ctrl q); q }";
    let modules = BTreeMap::from([
        ("main".into(), source.into()),
        ("helpers".into(), helpers.into()),
    ]);
    let parsed = ParsedProgram::parse(Edition::E2026, modules.clone()).unwrap();
    let checked = compile_selected(&parsed, "main::outer", Some(source));
    let program = checked.program();
    assert_eq!(program.source_body_scope(), Some(ACCESS_PROFILE));
    let request = Request::decode(program.request().unwrap()).unwrap();
    let [inner] = request.context.calls.as_slice() else {
        panic!("expected the original outer call");
    };
    let [turn] = inner.body.calls.as_slice() else {
        panic!("expected the original control call");
    };
    assert_eq!(
        turn.position.offset as usize,
        helpers.find("turn((),ctrl q)").unwrap()
    );
    kernel().check_program(program).unwrap();

    let mut with_uncovered = modules;
    with_uncovered.insert("uncovered".into(), helpers.into());
    let parsed = ParsedProgram::parse(Edition::E2026, with_uncovered).unwrap();
    let failure = parsed
        .instantiate_runtime_with_types(
            "main::outer",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel())
        .expect_err("the same byte offset in another module needs its own replay");
    assert_eq!(failure.code, "unsupported", "{failure:?}");
    assert!(
        failure
            .message
            .contains("independent replay of this original call"),
        "{failure:?}"
    );
}

#[test]
#[doc = include_str!("fixtures/authoring_sessions/inline-coherent-adjoint-v030/README.md")]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn coherent_block_arms_use_the_original_native_gate() {
    let binary = r#"#![no_implicit_prelude]
pub unitary fn route(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
    qif(s,q){0=>h,1=>{let r=h(q);phase[1,1](r)}}
}"#;
    let nominal = r#"#![no_implicit_prelude]
pub enum Tag { A, B }
pub unitary fn route(s:Q<Tag>,q:Q<(Unit,Bit)>)->(Q<Tag>,Q<(Unit,Bit)>){
    qmatch(s,q){Tag::B=>{let (u,b)=split(q);join(u,h(b))},Tag::A=>{q}}
}"#;
    let nested = recorded_inline_arm(
        "fixtures/authoring_sessions/inline-coherent-adjoint-v030/attempt-01",
        include_str!(
            "fixtures/authoring_sessions/inline-coherent-adjoint-v030/attempt-01.before.json"
        ),
    );
    let basic = [binary, nominal].map(|source| {
        let parsed = ParsedProgram::parse(
            Edition::E2026,
            BTreeMap::from([("main".into(), source.into())]),
        )
        .unwrap();
        (parsed, Some(source))
    });
    for (parsed, source) in basic.into_iter().chain([(nested, None)]) {
        assert!(
            parsed
                .requires_typed_runtime_transport("main::route")
                .unwrap()
        );
        let accepted = compile_selected(&parsed, "main::route", source);
        let program = accepted.program();
        assert!(program.qmatch_source_checked());
        let raw = program.raw();
        assert_eq!(raw.quantum_inputs.len(), 2);
        assert_eq!(raw.quantum_outputs.len(), 2);
        assert_eq!(raw.declared_effect, qleisli::ir::Effect::Unitary);
        kernel().check_program(program).unwrap();
        let mut request =
            qleisli::interchange::qmatch::v5::Request::decode(program.request().unwrap()).unwrap();
        let position = request
            .context
            .inline_bodies
            .iter_mut()
            .find_map(|arm| arm.body.positions.first_mut())
            .expect("original primitive position within an inline arm");
        position.offset += 1;
        let error = kernel()
            .check_qmatch_source_v5(program.artifact(), &request.encode().unwrap())
            .unwrap_err();
        assert_eq!(error.code, "contract", "{error}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn project_coherent_block_arm_preserves_relative_phase() {
    let source = r#"#![no_implicit_prelude]
unitary fn idle(q:Q<Bit>)->Q<Bit>{q}
unitary fn route(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
    qif(s,q){0=>idle,1=>{phase[1,1](q)}}
}
observe fn main()->Bit{
    let s=h(basis unit(()) as _ {0});
    let q=basis unit(()) as _ {1};
    let (s,q)=route(s,q);
    discard(q);
    measure_z(h(s))
}"#;
    let program = compile_project(&SourceRoot::new(source).0).unwrap();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-qmatch-context-v5")
    );
    let values = run_closed(&program, SimulationLimits::default()).unwrap();
    assert!((values[&vec![true]] - 1.0).abs() < 1e-12);
    assert!(values.get(&vec![false]).copied().unwrap_or(0.0) < 1e-12);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn coherent_block_arm_replays_excl_and_returns_the_original_binding() {
    let binary = r#"#![no_implicit_prelude]
pub unitary fn route(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
    qif(s,q){0=>{h(excl q);h(excl q);},1=>{h(excl q);}}
}
"#;
    let nominal = r#"#![no_implicit_prelude]
pub enum Tag { A, B }
unitary fn sign(q:Q<Bit>)->Q<Bit>{phase[1,1](q)}
pub unitary fn route(s:Q<Tag>,q:Q<Bit>)->(Q<Tag>,Q<Bit>){
    qmatch(s,q){Tag::B=>{sign(excl q);},Tag::A=>{sign(excl q);q}}
}
"#;
    let pair = r#"#![no_implicit_prelude]
unitary fn turn(a:Q<Bit>,b:Q<Bit>)->(Q<Bit>,Q<Bit>){(h(a),phase[1,1](b))}
pub unitary fn route(s:Q<Bit>,q:Q<(Bit,Bit)>)->(Q<Bit>,Q<(Bit,Bit)>){
    qif(s,q){0=>{q},1=>{let (a,b)=split(q);turn(excl a,excl b);join(a,b)}}
}
"#;
    for (source, original, changed) in [
        (binary, "excl q", "excl s"),
        (nominal, "excl q", "excl s"),
        (pair, "excl b", "excl a"),
    ] {
        let checked = selected_at(source, "main::route");
        let program = checked.program();
        assert!(program.qmatch_source_checked());
        kernel().check_program(program).unwrap();
        let request = program.request().unwrap();
        let artifact = std::str::from_utf8(program.artifact()).unwrap();
        let wrong = artifact.replacen(original, changed, 1);
        assert_ne!(artifact, wrong);
        let error = kernel()
            .check_qmatch_source_v5(wrong.as_bytes(), request)
            .unwrap_err();
        assert_eq!(error.code, "contract", "{error}");
    }

    let closed = format!(
        "{binary}
        observe fn main()->(Bit,Bit){{
            let s=basis unit(()) as _ {{0}};
            let q=basis unit(()) as _ {{1}};
            let (s,q)=route(s,q);
            (measure_z(s),measure_z(q))
        }}"
    );
    let program = compile_project(&SourceRoot::new(&closed).0).unwrap();
    assert!(program.qmatch_source_checked());
    let values = run_closed(&program, SimulationLimits::default()).unwrap();
    assert!((values[&vec![false, true]] - 1.0).abs() < 1e-12);

    let consumed = binary.replacen("h(excl q);h(excl q);", "let q=h(q);h(excl q);", 1);
    let error = ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), consumed)]))
        .expect_err("a shadowing owner cannot supply the implicit return");
    assert_eq!(error.code(), "ownership", "{error:?}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn coherent_block_arm_binds_indexed_excl_to_the_original_axis() {
    use qleisli::contract::exact::Budget;
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, FunctionEvidence, FunctionIdentity};

    let source = r#"#![no_implicit_prelude]
pub unitary fn probe(s: Q<Bit>, q: Q<Bits<2>>) -> (Q<Bit>, Q<Bits<2>>) {
    qif(s,q) { 0 => { q }, 1 => { h(excl q[1]); q } }
}
"#;
    let checked = selected_at(source, "main::probe");
    let program = checked.program();
    assert!(program.qmatch_source_checked());
    kernel().check_program(program).unwrap();

    let packed = format!(
        "{source}pub unitary fn packed(pair:Q<(Bit,Bits<2>)>)->Q<(Bit,Bits<2>)>{{
            let (s,q)=split(pair); let (s,q)=probe(s,q); join(s,q)
        }}"
    );
    let implementation = selected_at(&packed, "main::packed");
    let explicit = packed.replace(
        "h(excl q[1]); q",
        "let (axis,rest)=take_bit[2,1](q); put_bit[2,1](h(axis),rest)",
    );
    let specification = selected_at(&explicit, "main::packed");
    FunctionEvidence::check(
        Edition::E2026,
        BasisType::pair(BasisType::Bit, BasisType::Bits(2)),
        implementation.program().raw().clone(),
        specification.program().raw().clone(),
        FunctionIdentity {
            implementation: "main::packed".into(),
            specification: "explicit extraction and reinsertion at the second axis".into(),
            sources: vec![("main".into(), packed)],
        },
        &mut Budget::new(DEFAULT_EXACT_WORK),
    )
    .unwrap();

    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    assert_eq!(artifact.matches("excl q[1]").count(), 1);
    let changed = artifact.replacen("excl q[1]", "excl q[0]", 1);
    let error = kernel()
        .check_qmatch_source_v5(changed.as_bytes(), program.request().unwrap())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");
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
fn coherent_static_arm_checks_exclusive_routes_and_inner_positions() {
    use qleisli::contract::exact::Budget;
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, FunctionEvidence, FunctionIdentity};
    use qleisli::interchange::qmatch::v5::Request;

    let source = r#"#![no_implicit_prelude]
unitary fn turn(q: Q<Bit>) -> Q<Bit> { phase[1,1](q) }
pub unitary fn probe(s: Q<Bit>, q: Q<Bits<2>>) -> (Q<Bit>, Q<Bits<2>>) {
    qif(s,q) {
        0 => { if static 0==0 { h(excl q[1]); q } else { q } },
        1 => { if static 0==0 { h(excl q[0]); turn(excl q[1]); q } else { q } }
    }
}
"#;
    let checked = selected_at(source, "main::probe");
    let program = checked.program();
    assert!(program.qmatch_source_checked());
    let kernel = kernel();
    kernel.check_program(program).unwrap();

    let mut request = Request::decode(program.request().unwrap()).unwrap();
    let compound = request
        .context
        .inline_bodies
        .iter_mut()
        .find(|arm| !arm.body.static_intervals.is_empty())
        .expect("the original compound arm has a child partition");
    let [interval] = compound.body.static_intervals.as_mut_slice() else {
        panic!("expected one static compound interval");
    };
    let [first, second] = interval.children.as_mut_slice() else {
        panic!("expected the primitive and named occurrences");
    };
    // Each single selected bit uses three Raw routing operations at each end.
    assert_eq!(first.start, interval.parent.start + 3);
    assert_eq!(second.start, first.start + first.count + 6);
    assert_eq!(
        second.start + second.count + 3,
        interval.parent.start + interval.parent.count
    );
    first.start += 1;
    let shifted = request.encode().unwrap();
    let failure = kernel
        .check_qmatch_source_v5(program.artifact(), &shifted)
        .unwrap_err();
    assert_eq!(failure.code, "contract", "{failure}");

    let wrapper = r#"
pub unitary fn packed(pair: Q<(Bit,Bits<2>)>) -> Q<(Bit,Bits<2>)> {
    let (s,q)=split(pair); let (s,q)=probe(s,q); join(s,q)
}
"#;
    let indexed = format!("{source}{wrapper}");
    let explicit = indexed
        .replace(
            "if static 0==0 { h(excl q[1]); q } else { q }",
            "let (b,r)=take_bit[2,1](q); put_bit[2,1](h(b),r)",
        )
        .replace(
            "if static 0==0 { h(excl q[0]); turn(excl q[1]); q } else { q }",
            "let (b,r)=take_bit[2,0](q); let q=put_bit[2,0](h(b),r);
             let (b,r)=take_bit[2,1](q); put_bit[2,1](turn(b),r)",
        );
    let implementation = selected_at(&indexed, "main::packed");
    let specification = selected_at(&explicit, "main::packed");
    FunctionEvidence::check(
        Edition::E2026,
        BasisType::pair(BasisType::Bit, BasisType::Bits(2)),
        implementation.program().raw().clone(),
        specification.program().raw().clone(),
        FunctionIdentity {
            implementation: "main::packed".into(),
            specification: "explicit access on the selected axes".into(),
            sources: vec![("main".into(), indexed)],
        },
        &mut Budget::new(DEFAULT_EXACT_WORK),
    )
    .unwrap();
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn coherent_block_arms_bind_ctrl_to_the_original_ordered_ports() {
    let mixed = r#"#![no_implicit_prelude]
unitary fn turn(c: Q<Bit>, t: Q<Bit>) -> (Q<Bit>, Q<Bit>) {
    (phase[1,1](c),h(t))
}
pub unitary fn probe(s: Q<Bit>, q: Q<Bits<2>>) -> (Q<Bit>, Q<Bits<2>>) {
    qif(s,q) { 0 => { turn(ctrl q[0],excl q[1]); q }, 1 => { q } }
}
"#;
    let whole = r#"#![no_implicit_prelude]
pub unitary fn probe(s: Q<Bit>, q: Q<Bit>) -> (Q<Bit>, Q<Bit>) {
    qif(s,q) { 0 => { phase[1,1](ctrl q); q }, 1 => { q } }
}
"#;
    let kernel = kernel();
    let whole = selected_at(whole, "main::probe");
    assert!(whole.program().qmatch_source_checked());
    kernel.check_program(whole.program()).unwrap();

    let mixed = selected_at(mixed, "main::probe");
    let program = mixed.program();
    assert!(program.qmatch_source_checked());
    kernel.check_program(program).unwrap();

    // Keep the exact executable and request, including the original byte
    // offsets. H remains on the second port, now marked as a control.
    let original = std::str::from_utf8(program.artifact()).unwrap();
    assert_eq!(original.matches("ctrl q[0],excl q[1]").count(), 1);
    let changed = original.replacen("ctrl q[0],excl q[1]", "excl q[0],ctrl q[1]", 1);
    let error = kernel
        .check_qmatch_source_v5(changed.as_bytes(), program.request().unwrap())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn original_static_fold_binds_routed_control_occurrences_in_order() {
    use qleisli::contract::exact::Budget;
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK, FunctionEvidence, FunctionIdentity};
    use qleisli::interchange::qmatch::v5::Request;

    let original = r#"#![no_implicit_prelude]
pub unitary fn probe(s: Q<Bit>, q: Q<Bits<2>>) -> (Q<Bit>, Q<Bits<2>>) {
    let q = qfor static i in 0..2 carry r=q {
        phase[1,1](ctrl r[i]);
        yield r;
    };
    qif(s,q) { 0=>{q}, 1=>{q} }
}
"#;
    let explicit = r#"#![no_implicit_prelude]
pub unitary fn probe(s: Q<Bit>, q: Q<Bits<2>>) -> (Q<Bit>, Q<Bits<2>>) {
    let (b,r) = take_bit[2,0](q);
    let q = put_bit[2,0](phase[1,1](b),r);
    let (b,r) = take_bit[2,1](q);
    let q = put_bit[2,1](phase[1,1](b),r);
    qif(s,q) { 0=>{q}, 1=>{q} }
}
"#;
    let original_run = selected_at(original, "main::probe");
    let program = original_run.program();
    assert!(program.qmatch_source_checked());
    let kernel = kernel();
    kernel.check_program(program).unwrap();
    let mut request = Request::decode(program.request().unwrap()).unwrap();
    let [interval] = request.context.static_intervals.as_mut_slice() else {
        panic!("expected the original static fold");
    };
    let [first, second] = interval.children.as_slice() else {
        panic!("expected two routed iterations");
    };
    assert_eq!(first.offset, second.offset);
    assert_eq!(first.start, interval.parent.start + 3);
    assert_eq!(second.start, first.start + first.count + 6);
    assert_eq!(
        second.start + second.count + 3,
        interval.parent.start + interval.parent.count
    );
    interval.children.swap(0, 1);
    let changed = request.encode().unwrap();
    let error = kernel
        .check_qmatch_source_v5(program.artifact(), &changed)
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");

    // Reversing the two selected axes leaves the total diagonal operator
    // unchanged. The retained original call of each iteration must match.
    let with_expression = original.replace("ctrl r[i]", "ctrl r[0+i]");
    let checked = selected_at(&with_expression, "main::probe");
    let artifact = std::str::from_utf8(checked.program().artifact()).unwrap();
    assert_eq!(artifact.matches("ctrl r[0+i]").count(), 1);
    let reversed = artifact.replacen("ctrl r[0+i]", "ctrl r[1-i]", 1);
    let error = kernel
        .check_qmatch_source_v5(reversed.as_bytes(), checked.program().request().unwrap())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");

    let wrapper = r#"
pub unitary fn packed(pair: Q<(Bit,Bits<2>)>) -> Q<(Bit,Bits<2>)> {
    let (s,q)=split(pair); let (s,q)=probe(s,q); join(s,q)
}
"#;
    let indexed = format!("{original}{wrapper}");
    let explicit = format!("{explicit}{wrapper}");
    let implementation = selected_at(&indexed, "main::packed");
    let specification = selected_at(&explicit, "main::packed");
    FunctionEvidence::check(
        Edition::E2026,
        BasisType::pair(BasisType::Bit, BasisType::Bits(2)),
        implementation.program().raw().clone(),
        specification.program().raw().clone(),
        FunctionIdentity {
            implementation: "main::packed".into(),
            specification: "explicit phase on both ordered axes".into(),
            sources: vec![("main".into(), indexed)],
        },
        &mut Budget::new(DEFAULT_EXACT_WORK),
    )
    .unwrap();
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn mixed_bit_access_rechecks_the_written_condition_and_restores_parked_owners() {
    use qleisli::interchange::qmatch::v5::ACCESS_PROFILE;
    use qleisli::ir::{ClassicalId, RawOp};

    for (basis, place, parked_width) in [
        ("Bit", "q", None),
        ("Bits<1>", "q[0]", Some(0)),
        ("Bits<2>", "q[1]", Some(1)),
    ] {
        let source = format!(
            "#![no_implicit_prelude]
            unitary fn turn(tag: Unit, flag: Bit, data: Q<Bit>, bias: Bit) -> Q<Bit> {{
                if flag {{ h(data) }} else {{ data }}
            }}
            pub unitary fn probe(flag: Bit, bias: Bit, q: Q<{basis}>) -> Q<{basis}> {{
                turn((), flag, excl {place}, bias); q
            }}"
        );
        let accepted = selected_at(&source, "main::probe");
        let program = accepted.program();
        assert_eq!(program.source_body_scope(), Some(ACCESS_PROFILE));
        kernel().check_program(program).unwrap();

        let mut changed_raw = program.raw().clone();
        assert_eq!(
            changed_raw.classical_inputs,
            [ClassicalId(0), ClassicalId(1)]
        );
        let (condition, phis) = changed_raw
            .operations
            .iter_mut()
            .find_map(|operation| match operation {
                RawOp::ClassicalBranch {
                    condition,
                    quantum_phis,
                    ..
                } => Some((condition, quantum_phis)),
                _ => None,
            })
            .expect("the actual callee reads its first ordinary Bit");
        assert_eq!(*condition, ClassicalId(0));
        let parked: Vec<_> = phis
            .iter()
            .filter(|phi| phi.then_token == phi.else_token)
            .map(|phi| phi.output_wires.len())
            .collect();
        assert_eq!(parked, parked_width.into_iter().collect::<Vec<_>>());
        *condition = ClassicalId(1);
        kernel().verify(&changed_raw).unwrap();

        let original = std::str::from_utf8(program.artifact()).unwrap();
        let request = program.request().unwrap();
        let written = format!("turn((), flag, excl {place}, bias)");
        let swapped = format!("turn((), bias, excl {place}, flag)");
        assert_eq!(original.matches(&written).count(), 1);
        let changed_source = original.replacen(&written, &swapped, 1);
        let wrong_condition = r#""condition":0,"else_ops""#;
        assert_eq!(original.matches(wrong_condition).count(), 1);
        let changed_condition =
            original.replacen(wrong_condition, r#""condition":1,"else_ops""#, 1);
        for artifact in [changed_source, changed_condition] {
            let error = kernel()
                .check_qmatch_source_v5(artifact.as_bytes(), request)
                .unwrap_err();
            assert_eq!(error.code, "contract", "{error}");
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn mixed_named_indexed_access_keeps_an_earlier_measurement() {
    let source = r#"#![no_implicit_prelude]
unitary fn turn(q: Q<Bit>) -> Q<Bit> { h(q) }

pub observe fn probe() -> (Bit, Bit, Bit) {
    let measured = measure_z(h(basis unit(()) as _ { 0 }));
    let empty = basis unit(()) as _ { empty_bits() };
    let word = put_bit[1,0](basis unit(()) as _ { 1 }, empty);
    let word = put_bit[2,1](basis unit(()) as _ { 0 }, word);
    turn(excl word[1]);
    let control = basis unit(()) as _ { 0 };
    let (control, word) = qif(control, word) { 0 => { word }, 1 => { word } };
    discard(control);
    let (high, word) = take_bit[2,1](word);
    let (low, empty) = take_bit[1,0](word);
    discard(empty);
    let high = if measured { high } else { h(high) };
    (measured, measure_z(low), measure_z(high))
}
"#;
    let checked = selected_at(source, "main::probe");
    let program = checked.program();
    assert!(program.qmatch_source_checked());
    kernel().check_program(program).unwrap();

    let outcomes = run_closed(program, SimulationLimits::default()).unwrap();
    assert_eq!(outcomes.len(), 3);
    for (bits, probability) in [
        (vec![false, true, false], 0.5),
        (vec![true, true, false], 0.25),
        (vec![true, true, true], 0.25),
    ] {
        assert!((outcomes[&bits] - probability).abs() < 1e-12);
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn coherent_block_arm_checks_the_original_static_continuation() {
    let primitive = recorded_inline_arm(
        "fixtures/authoring_sessions/inline-coherent-adjoint-v030/attempt-02",
        include_str!(
            "fixtures/authoring_sessions/inline-coherent-adjoint-v030/attempt-02.before.json"
        ),
    );
    let basis = r#"#![no_implicit_prelude]
pub unitary fn route[const n:Nat](s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
    qif(s,q){0=>{if static n==0 {basis q as b {not b}} else {q}},1=>h}
}
"#;
    let basis = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), basis.into())]),
    )
    .unwrap();
    let kernel = kernel();
    for parsed in [primitive, basis] {
        let checked = [0, 1].map(|n| {
            parsed
                .instantiate_runtime_with_types(
                    "main::route",
                    Default::default(),
                    BTreeMap::from([("n".into(), n)]),
                    Default::default(),
                )
                .unwrap()
                .compile_runtime_with_kernel(&kernel)
                .unwrap()
        });
        let [zero, one] = checked.each_ref().map(|checked| checked.program());
        assert!(zero.qmatch_source_checked() && one.qmatch_source_checked());
        assert_ne!(zero.raw(), one.raw());
        let error = kernel
            .check_qmatch_source_v5(zero.artifact(), one.request().unwrap())
            .unwrap_err();
        assert_eq!(error.code, "contract", "{error}");
    }
}

#[test]
#[doc = include_str!("fixtures/authoring_sessions/inline-coherent-basis-v030/README.md")]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn coherent_block_arm_checks_the_original_basis_table() {
    let parsed = recorded_inline_arm(
        "fixtures/authoring_sessions/inline-coherent-basis-v030/attempt-01",
        include_str!(
            "fixtures/authoring_sessions/inline-coherent-basis-v030/attempt-01.before.json"
        ),
    );
    let accepted = compile_selected(&parsed, "main::route", None);
    let program = accepted.program();
    assert!(program.qmatch_source_checked());
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let lift = r#""table":[1,0]"#;
    let permutation = r#""permutation":[1,0]"#;
    assert_eq!(artifact.matches(lift).count(), 1);
    assert_eq!(artifact.matches(permutation).count(), 2);
    // Replace the forward, controlled and enclosing actions consistently.
    // The written Boolean negation still distinguishes this valid identity proposal.
    let forged = artifact
        .replace(lift, r#""table":[0,1]"#)
        .replace(permutation, r#""permutation":[0,1]"#);
    let error = kernel()
        .check_qmatch_source_v5(forged.as_bytes(), program.request().unwrap())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn coherent_block_arm_checks_the_original_computed_predicate() {
    let source = r#"#![no_implicit_prelude]
classical fn mark(b:Bit)->Bit{b}
pub unitary fn route(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
    qif(s,q){0=>{q},1=>{with_computed(q,mark){|flag|phase[1,1](flag)}}}
}
"#;
    let accepted = selected_at(source, "main::route");
    let program = accepted.program();
    assert!(program.qmatch_source_checked());
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let scratch_flip = concat!(
        r#""permutation":[1,0],"phases":[0,0],"tag":"monomial"},"#,
        r#""controls":[{"index":0,"when_one":true}]"#
    );
    assert_eq!(artifact.matches(scratch_flip).count(), 2);
    assert_eq!(artifact.matches(r#""phases":[0,4]"#).count(), 2);
    // Invert the predicate in both scratch passes and update both proposed
    // sector actions. The scratch still returns to zero.
    let different_flip = scratch_flip.replace(r#""when_one":true"#, r#""when_one":false"#);
    let forged = artifact
        .replace(scratch_flip, &different_flip)
        .replace(r#""phases":[0,4]"#, r#""phases":[4,0]"#);
    let error = kernel()
        .check_qmatch_source_v5(forged.as_bytes(), program.request().unwrap())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn coherent_block_arm_checks_workspace_restoration() {
    let clean = r#"#![no_implicit_prelude]
pub unitary fn route(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
    qif(s,q){0=>{q},1=>{clean(q,h){|data,scratch|(h(data),scratch)}}}
}
"#;
    let dirty = r#"#![no_implicit_prelude]
pub unitary fn route(s:Q<Bit>,q:Q<(Bit,Bit)>)->(Q<Bit>,Q<(Bit,Bit)>){
    qif(s,q){0=>{q},1=>{let (d,r)=split(q);let (d,r)=dirty(d,r,h){|data,scratch|(h(data),scratch)};join(d,r)}}
}
"#;
    for (source, replacement, obligation) in [
        (clean, "(h(data),h(scratch))", "clean workspace restoration"),
        (
            dirty,
            "(h(data),phase[1,1](scratch))",
            "dirty workspace restoration",
        ),
    ] {
        let accepted = selected_at(source, "main::route");
        assert!(accepted.program().qmatch_source_checked());
        let wrong = source.replace("(h(data),scratch)", replacement);
        let result = ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), wrong)]))
            .unwrap()
            .instantiate_runtime_with_types(
                "main::route",
                Default::default(),
                Default::default(),
                Default::default(),
            )
            .unwrap()
            .compile_runtime_with_kernel(&kernel());
        let Err(error) = result else {
            panic!("{obligation} must be checked");
        };
        assert_eq!(error.code, "invalid_ir", "{error:?}");
        assert!(error.message.contains(obligation), "{error:?}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn width_parameterized_predicate_has_one_original_circuit_and_ordinary_definition() {
    use qleisli::ir::RawOp;

    let source = r#"#![no_implicit_prelude]
        classical fn mark[const width: Nat](word: Bits<width>) -> Bit requires width>=3 {
            word[0] and not word[1] and word[2]
        }
        pub unitary fn oracle[const n: Nat](q: Q<Bits<n>>) -> Q<Bits<n>> requires n>=3 {
            with_computed(q, mark[n]) { |flag| phase[1,1](flag) }
        }
        pub observe fn measured() -> Bit {
            let a = measure_z(basis unit(()) as _ {1});
            let b = measure_z(basis unit(()) as _ {0});
            let c = measure_z(basis unit(()) as _ {1});
            let word = prepend_bit[2](a, prepend_bit[1](b, prepend_bit[0](c, empty_bits())));
            mark[3](word)
        }
    "#;
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    let kernel = kernel();
    for n in [3, 4] {
        let checked = parsed
            .instantiate_runtime_with_types(
                "main::oracle",
                Default::default(),
                BTreeMap::from([("n".into(), n)]),
                Default::default(),
            )
            .unwrap()
            .compile_runtime_with_kernel(&kernel)
            .unwrap();
        let program = checked.program();
        let [
            RawOp::StructuralCompute {
                forward, inverse, ..
            },
        ] = program.raw().operations.as_slice()
        else {
            panic!("expected the literal circuit for width {n}");
        };
        assert_eq!(forward, inverse);
        assert_eq!(
            forward
                .iter()
                .map(|step| step.controls.len())
                .collect::<Vec<_>>(),
            [2, 3]
        );
        assert_eq!(program.output_ports()[0].wires.len(), n as usize);
        let artifact = std::str::from_utf8(program.artifact()).unwrap();
        let wrong = artifact.replacen("mark[n]", "mark[n+1]", 1);
        assert_ne!(artifact, wrong);
        let error = kernel
            .check_qmatch_source_v5(wrong.as_bytes(), program.request().unwrap())
            .unwrap_err();
        assert_eq!(error.code, "contract", "{error}");
    }
    assert!(
        parsed
            .requires_typed_runtime_transport("main::measured")
            .unwrap()
    );
    let checked = parsed
        .instantiate_runtime_with_types(
            "main::measured",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel)
        .unwrap();
    let values = run_closed(checked.program(), SimulationLimits::default()).unwrap();
    assert_eq!(values.get(&vec![true]), Some(&1.0));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn grover_iteration_checks_both_structural_predicates_in_one_original_root() {
    use qleisli::ir::RawOp;

    // First projects: "tests/fixtures/authoring_sessions/grover-predicate-meter-v030/width-2"
    // and "tests/fixtures/authoring_sessions/grover-predicate-meter-v030/width-3".
    // Scope and expected distributions: "tests/fixtures/authoring_sessions/grover-predicate-meter-v030/README.md".
    for (source, before, expected) in [
        (
            include_str!(
                "fixtures/authoring_sessions/grover-predicate-meter-v030/width-2/main.qli"
            ),
            include_str!(
                "fixtures/authoring_sessions/grover-predicate-meter-v030/width-2.before.stdout"
            ),
            vec![(vec![true, false], 1.0)],
        ),
        (
            include_str!(
                "fixtures/authoring_sessions/grover-predicate-meter-v030/width-3/main.qli"
            ),
            include_str!(
                "fixtures/authoring_sessions/grover-predicate-meter-v030/width-3.before.stdout"
            ),
            vec![
                (vec![true, false, false], 0.5),
                (vec![true, false, true], 0.5),
            ],
        ),
    ] {
        assert!(before.contains(r#""code":"limit""#));
        let program = compile_project(&SourceRoot::new(source).0).unwrap();
        assert_eq!(
            program.source_body_scope(),
            Some("finite-source-basis-context-v5")
        );
        let mut scope_count = 0;
        for operation in &program.raw().operations {
            match operation {
                RawOp::StructuralCompute {
                    forward, inverse, ..
                } => {
                    assert!(!forward.is_empty());
                    assert_eq!(forward, inverse);
                    scope_count += 1;
                }
                RawOp::LiftBasis { table, .. } => assert_eq!(table.len(), 1),
                RawOp::ComputeUseUncompute { .. } => panic!("expected structural synthesis"),
                _ => {}
            }
        }
        assert_eq!(scope_count, 2);
        let actual = run_closed(&program, SimulationLimits::default()).unwrap();
        assert_eq!(actual.len(), expected.len());
        for (output, probability) in expected {
            assert!((actual[&output] - probability).abs() < 1e-12);
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_computed_predicate_checks_the_literal_xor_scope() {
    use qleisli::ir::RawOp;

    let source = "#![no_implicit_prelude]\n\
        classical fn both(a:Bit,b:Bit)->Bit{a and b}\n\
        classical fn predicate((a,(_,b)):(Bit,(Bits<2>,Bit)))->Bit{not both(b,a)}\n\
        pub unitary fn keep(q:Q<(Bit,(Bits<2>,Bit))>)->Q<(Bit,(Bits<2>,Bit))>{\
            with_computed(q,predicate){|flag|phase[1,1](flag)}}";
    let checked = selected(source);
    let program = checked.program();
    let [
        RawOp::StructuralCompute {
            forward,
            inverse,
            scratch,
            ..
        },
    ] = program.raw().operations.as_slice()
    else {
        panic!("expected the original circuit-backed scope");
    };
    assert_eq!(forward, inverse);
    assert_eq!(forward.len(), 2);
    assert!(forward[0].controls.is_empty());
    assert_eq!(
        forward[1]
            .controls
            .iter()
            .map(|control| control.index)
            .collect::<Vec<_>>(),
        [3, 0]
    );
    assert!(!program.output_ports()[0].wires.contains(scratch));
    assert_eq!(
        program.raw().quantum_inputs[0].wires,
        program.output_ports()[0].wires
    );
    kernel().check_program(program).unwrap();
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let request = program.request().unwrap();
    for (original, changed) in [
        ("not both(b,a)", "not both(a,a)"),
        ("phase[1,1](flag)", "phase[1,2](flag)"),
    ] {
        assert_eq!(artifact.matches(original).count(), 1, "{original}");
        let changed = artifact.replacen(original, changed, 1);
        let error = kernel()
            .check_qmatch_source_v5(changed.as_bytes(), request)
            .unwrap_err();
        assert_eq!(error.code, "contract", "{error}");
    }

    // Change both passes together so the circuit still satisfies the Raw
    // restoration rule. The original source must refuse the changed polarity.
    let mut wrong_raw = program.raw().clone();
    let [
        RawOp::StructuralCompute {
            forward, inverse, ..
        },
    ] = wrong_raw.operations.as_mut_slice()
    else {
        panic!("expected the original circuit-backed scope");
    };
    forward[1].controls[0].when_one = false;
    inverse[1].controls[0].when_one = false;
    kernel()
        .check_raw(&wrong_raw, None, qleisli::interchange::Version::V1, None)
        .expect("alternate reversible XOR should pass standalone Raw");
    let positive = r#"{"index":3,"when_one":true}"#;
    let negative = r#"{"index":3,"when_one":false}"#;
    assert_eq!(artifact.matches(positive).count(), 2);
    let wrong_circuit = artifact.replace(positive, negative);
    let error = kernel()
        .check_qmatch_source_v5(wrong_circuit.as_bytes(), request)
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn source_word_predicate_is_shared_by_a_coherent_oracle_and_ordinary_readout() {
    use qleisli::ir::RawOp;

    let source = include_str!(
        "fixtures/authoring_sessions/classical-synthesis-v030/word-coordinate-first/first.qli"
    );
    let checked = selected_at(source, "main::oracle");
    let program = checked.program();
    let [
        RawOp::StructuralCompute {
            forward, inverse, ..
        },
    ] = program.raw().operations.as_slice()
    else {
        panic!("expected a literal circuit and private scratch");
    };
    assert_eq!(forward, inverse);
    assert_eq!(forward.len(), 2);
    assert_eq!(
        forward
            .iter()
            .map(|step| step
                .controls
                .iter()
                .map(|control| control.index)
                .collect::<Vec<_>>())
            .collect::<Vec<_>>(),
        [vec![0, 2], vec![0, 1, 2]],
    );
    kernel().check_program(program).unwrap();
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let changed = artifact.replacen("word[2]", "word[0]", 1);
    assert_ne!(artifact, changed);
    let failure = kernel()
        .check_qmatch_source_v5(changed.as_bytes(), program.request().unwrap())
        .unwrap_err();
    assert_eq!(failure.code, "contract", "{failure}");

    let closed = format!(
        "{source}\n\
        observe fn main()->(Bit,Bit){{\n\
            let a=measure_z(h(basis unit(()) as _{{0}}));\n\
            let b=measure_z(basis unit(()) as _{{0}});\n\
            let c=measure_z(basis unit(()) as _{{1}});\n\
            let word=prepend_bit[2](a,prepend_bit[1](b,prepend_bit[0](c,empty_bits())));\n\
            (a,marked(word))\n\
        }}\n"
    );
    let program = compile_project(&SourceRoot::new(&closed).0).unwrap();
    let result = run_closed(&program, SimulationLimits::default()).unwrap();
    for expected in [vec![false, false], vec![true, true]] {
        assert!((result.get(&expected).copied().unwrap_or(0.0) - 0.5).abs() < 1e-12);
    }

    let closed_oracle = format!(
        "{source}\n\
        observe fn main()->Bit{{\n\
            let empty=basis unit(()) as _{{empty_bits()}};\n\
            let c=put_bit[1,0](basis unit(()) as _{{1}},empty);\n\
            let bc=put_bit[2,0](basis unit(()) as _{{0}},c);\n\
            let abc=put_bit[3,0](h(basis unit(()) as _{{0}}),bc);\n\
            let (a,bc)=take_bit[3,0](oracle(abc));\n\
            discard(bc); measure_z(h(a))\n\
        }}"
    );
    let program = compile_project(&SourceRoot::new(&closed_oracle).0).unwrap();
    assert!(
        program
            .raw()
            .operations
            .iter()
            .any(|op| matches!(op, RawOp::StructuralCompute { .. }))
    );
    assert!(
        !program
            .raw()
            .operations
            .iter()
            .any(|op| matches!(op, RawOp::LiftBasis { table, .. } if table.len() > 1))
    );
    let result = run_closed(&program, SimulationLimits::default()).unwrap();
    assert!((result.get(&vec![true]).copied().unwrap_or(0.0) - 1.0).abs() < 1e-12);
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    for (original, modified) in [
        ("put_bit[3,0]", "put_bit[3,1]"),
        ("take_bit[3,0]", "take_bit[3,1]"),
    ] {
        let changed = artifact.replacen(original, modified, 1);
        assert_ne!(artifact, changed);
        let failure = kernel()
            .check_qmatch_source_v5(changed.as_bytes(), program.request().unwrap())
            .unwrap_err();
        assert_eq!(failure.code, "contract", "{failure}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn coherent_two_bit_increment_uses_a_synthesized_carry() {
    use qleisli::ir::RawOp;

    // Reversible addition by one modulo four, with the low bit at index zero.
    // The carry predicate becomes controlled-Z on the original two-bit word;
    // Hadamard conjugation flips the high bit when the original low bit is one.
    let source = r#"#![no_implicit_prelude]
        classical fn carry(word: Bits<2>) -> Bit { word[0] and word[1] }

        unitary fn increment(word: Q<Bits<2>>) -> Q<Bits<2>> {
            let (hi,lo)=take_bit[2,1](word);
            let before=put_bit[2,1](h(hi),lo);
            let after=with_computed(before,carry) { |flag| phase[1,1](flag) };
            let (hi,lo)=take_bit[2,1](after);
            let (lo,empty)=take_bit[1,0](lo);
            let next_lo=h(phase[1,1](h(lo)));
            put_bit[2,1](h(hi),put_bit[1,0](next_lo,empty))
        }

        pub observe fn main() -> (Bit,Bit) {
            let empty=basis unit(()) as _{empty_bits()};
            let lo=put_bit[1,0](h(basis unit(()) as _{0}),empty);
            let word=put_bit[2,1](basis unit(()) as _{1},lo);
            let (hi,lo)=take_bit[2,1](increment(word));
            let (lo,empty)=take_bit[1,0](lo);
            discard(empty);
            (measure_z(lo),measure_z(hi))
        }
    "#;
    let program = compile_project(&SourceRoot::new(source).0).unwrap();
    let mut carries = program.raw().operations.iter().filter_map(|operation| {
        if let RawOp::StructuralCompute {
            forward, inverse, ..
        } = operation
        {
            Some((forward, inverse))
        } else {
            None
        }
    });
    let (forward, inverse) = carries.next().expect("synthesized reversible carry");
    assert!(carries.next().is_none());
    assert_eq!(forward, inverse);
    assert_eq!(forward.len(), 1);
    assert_eq!(
        forward[0]
            .controls
            .iter()
            .map(|control| (control.index, control.when_one))
            .collect::<Vec<_>>(),
        [(0, true), (1, true)],
    );
    assert!(
        !program.raw().operations.iter().any(
            |operation| matches!(operation, RawOp::LiftBasis { table, .. } if table.len() > 1)
        )
    );

    // (2 + 1) mod 4 = 3 and (3 + 1) mod 4 = 0.
    let distribution = run_closed(&program, SimulationLimits::default()).unwrap();
    for (output, expected) in [
        (vec![false, false], 0.5),
        (vec![true, false], 0.0),
        (vec![false, true], 0.0),
        (vec![true, true], 0.5),
    ] {
        assert!((distribution.get(&output).copied().unwrap_or(0.0) - expected).abs() < 1e-12);
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_finite_transforms_preserve_a_computed_predicate() {
    use qleisli::ir::RawOp;

    let source = r#"#![no_implicit_prelude]
        classical fn marked(bit: Bit) -> Bit { bit }
        unitary fn oracle[const N: Nat](q: Q<Bit>) -> Q<Bit> {
            with_computed(q, marked) { |flag| phase[1,1](flag) }
        }
        pub unitary fn inverse(q: Q<Bit>) -> Q<Bit> { adjoint(oracle[1])(q) }
        pub unitary fn control(c: Q<Bit>, q: Q<Bit>) -> (Q<Bit>,Q<Bit>) {
            controlled(oracle[1])(c,q)
        }
        pub unitary fn twice(q: Q<Bit>) -> Q<Bit> { power(oracle[1],2)(q) }
        pub observe fn main() -> Bit {
            measure_z(h(inverse(h(basis unit(()) as _{0}))))
        }
    "#;

    let inverse = selected_at(source, "main::inverse");
    assert!(matches!(
        inverse.program().raw().operations.as_slice(),
        [RawOp::ApplyUnitary { .. }]
    ));
    for entry in ["main::control", "main::twice"] {
        kernel()
            .check_program(selected_at(source, entry).program())
            .unwrap();
    }
    let closed = selected_at(source, "main::main");
    let distribution = run_closed(closed.program(), SimulationLimits::default()).unwrap();
    assert!((distribution.get(&vec![true]).copied().unwrap_or(0.0) - 1.0).abs() < 1e-12);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn project_checks_structural_computed_predicates_inside_a_source_checked_body() {
    use qleisli::ir::RawOp;

    let source = "#![no_implicit_prelude]\n\
        enum Toggle{Off,On}\n\
        classical fn marked(t:Toggle)->Bit{match t{Toggle::Off=>0,Toggle::On=>1}}\n\
        classical fn p(a:Bit)->Bit{a}\n\
        unitary fn oracle(q:Q<Bit>)->Q<Bit>{with_computed(q,p){|flag|phase[1,1](flag)}}\n\
        observe fn main()->Bit{\n\
          let t=basis unit(()) as _{Toggle::On};\n\
          discard(with_computed(t,marked){|flag|phase[1,1](flag)});\n\
          let q=basis unit(()) as _{0};\n\
          measure_z(h(oracle(h(q))))}";
    let program = compile_project(&SourceRoot::new(source).0).unwrap();
    assert!(program.raw().operations.iter().any(|operation| matches!(
        operation,
        RawOp::StructuralCompute { forward, .. } if forward.len() == 1
    )));
    kernel().check_program(&program).unwrap();
    let results = run_closed(&program, SimulationLimits::default()).unwrap();
    assert!((results.get(&vec![true]).copied().unwrap_or(0.0) - 1.0).abs() < 1e-12);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn structural_computed_carry_preserves_modulo_four_increment_and_phase() {
    use qleisli::ir::RawOp;

    let definitions = "#![no_implicit_prelude]\n\
        enum Toggle{Off,On}\n\
        classical fn marked(t:Toggle)->Bit{match t{Toggle::Off=>0,Toggle::On=>1}}\n\
        classical fn carry((lo,hi):(Bit,Bit))->Bit{lo and hi}\n\
        unitary fn flip_high(q:Q<(Bit,Bit)>)->Q<(Bit,Bit)>{\n\
          let (lo,hi)=split(q);\n\
          let q=with_computed(join(lo,h(hi)),carry){|flag|phase[1,1](flag)};\n\
          let (lo,hi)=split(q); join(lo,h(hi))}\n\
        unitary fn increment(q:Q<(Bit,Bit)>)->Q<(Bit,Bit)>{\n\
          let (lo,hi)=split(flip_high(q)); join(h(phase[1,1](h(lo))),hi)}\n";
    let check = |body: &str, expected: Vec<bool>| {
        let source = format!(
            "{definitions}pub observe fn main()->(Bit,Bit){{\n\
              let t=basis unit(()) as _{{Toggle::On}};\n\
              discard(with_computed(t,marked){{|flag|phase[1,1](flag)}});\n\
              {body}}}"
        );
        let program = compile_project(&SourceRoot::new(&source).0).unwrap();
        assert!(program.raw().operations.iter().any(|operation| matches!(
            operation,
            RawOp::StructuralCompute { forward, .. }
                if forward.len() == 1 && forward[0].controls.len() == 2
        )));
        assert!(!program.raw().operations.iter().any(|operation| matches!(
            operation,
            RawOp::LiftBasis { table, .. } if table.len() > 1
        )));
        kernel().check_program(&program).unwrap();
        let results = run_closed(&program, SimulationLimits::default()).unwrap();
        assert!((results.get(&expected).copied().unwrap_or(0.0) - 1.0).abs() < 1e-12);
    };

    for input in 0..4 {
        let lo = input & 1;
        let hi = input >> 1;
        let body = format!(
            "let lo=basis unit(()) as _{{{lo}}}; let hi=basis unit(()) as _{{{hi}}};\n\
             let (lo,hi)=split(increment(join(lo,hi))); (measure_z(lo),measure_z(hi))"
        );
        let expected = (input + 1) % 4;
        check(&body, vec![expected & 1 != 0, expected & 2 != 0]);
    }
    check(
        "let lo=basis unit(()) as _{0}; let hi=basis unit(()) as _{0};\n\
         let (lo,hi)=split(flip_high(increment(join(h(lo),hi))));\n\
         (measure_z(h(lo)),measure_z(hi))",
        vec![false, true],
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn source_workspace_scopes_require_exact_native_restoration() {
    let clean = "#![no_implicit_prelude]\n\
        unitary fn gate(q:Q<Bit>)->Q<Bit>{h(q)}\n\
        pub unitary fn main(q:Q<Bit>)->Q<Bit>{clean(q,h){|data,scratch|\
            let (data,scratch)=controlled(gate)(data,scratch);\
            let (data,scratch)=controlled(gate)(data,scratch);(h(data),scratch)}}";
    let dirty = "#![no_implicit_prelude]\n\
        pub unitary fn main(q:Q<Bit>,d:Q<Bit>)->(Q<Bit>,Q<Bit>){dirty(q,d,h){|data,scratch|(h(data),scratch)}}";
    for (source, outputs) in [(clean, 1), (dirty, 2)] {
        let accepted = selected_at(source, "main::main");
        let program = accepted.program();
        assert_eq!(
            program.source_body_scope(),
            Some("finite-source-basis-context-v5")
        );
        assert_eq!(program.output_ports().len(), outputs);
        for (entry, exit) in program
            .raw()
            .quantum_inputs
            .iter()
            .zip(program.output_ports())
        {
            assert_eq!(entry.wires, exit.wires);
        }
        kernel().check_program(program).unwrap();
    }
    let clean_leaks = clean.replacen("let (data,scratch)=controlled(gate)(data,scratch);", "", 1);
    let dirty_phase = dirty.replace("(h(data),scratch)", "(h(data),phase[1,1](scratch))");
    for (source, obligation) in [
        (clean_leaks, "clean workspace restoration failed"),
        (dirty_phase, "dirty workspace restoration failed"),
    ] {
        let result = ParsedProgram::parse(
            Edition::E2026,
            BTreeMap::from([("main".into(), source.clone())]),
        )
        .unwrap()
        .instantiate_runtime_with_types(
            "main::main",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel());
        let Err(error) = result else {
            panic!("restoration must fail for {source}");
        };
        assert_eq!(error.code, "invalid_ir", "{error:?}\n{source}");
        assert!(error.message.contains(obligation), "{error:?}");
    }

    let closed = "#![no_implicit_prelude]\n\
        unitary fn gate(q:Q<Bit>)->Q<Bit>{h(phase[1,1](h(q)))}\n\
        isometry fn zero()->Q<Bit>{basis unit(()) as _ {0}}\n\
        observe fn main()->(Bit,Bit,Bit){\
            let (d,r)=controlled(gate)(h(zero()),zero());\
            let q=clean(zero(),gate){|data,scratch|(gate(data),scratch)};\
            let (q,d)=dirty(q,d,gate){|data,scratch|(gate(data),scratch)};\
            let (d,r)=controlled(gate)(d,r);\
            (measure_z(q),measure_z(h(d)),measure_z(r))}";
    let program = compile_project(&SourceRoot::new(closed).0).unwrap();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-basis-context-v5")
    );
    let outcomes = run_closed(&program, SimulationLimits::default()).unwrap();
    assert_eq!(outcomes.len(), 1);
    assert!((outcomes[&vec![false, false, false]] - 1.0).abs() < 1e-12);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn native_workspace_rejects_observation_in_an_observing_export() {
    let imports = "use std::state::{init0,reset};";
    let clean =
        "pub observe fn main(q:Q<Bit>)->Q<Bit>{clean(q,h){|data,scratch|(h(data),scratch)}}";
    let dirty = "pub observe fn main(q:Q<Bit>,d:Q<Bit>)->(Q<Bit>,Q<Bit>){dirty(q,d,h){|data,scratch|(h(data),scratch)}}";
    let kernel = kernel();
    for source in [clean, dirty] {
        let source = format!("{imports}{source}");
        let accepted = selected_at(&source, "main::main");
        let program = accepted.program();
        let artifact = std::str::from_utf8(program.artifact()).unwrap();
        let request = program.request().unwrap();
        kernel
            .check_qmatch_source_v5(artifact.as_bytes(), request)
            .unwrap();
        for replacement in [
            "let scratch=reset(scratch);(h(data),scratch)",
            "let _=measure_z(scratch);(h(data),init0())",
            "discard(scratch);(h(data),init0())",
        ] {
            // Keep the valid coherent circuit and substitute only its original
            // source. The native checker must reread the workspace's effect.
            let changed = artifact.replacen("(h(data),scratch)", replacement, 1);
            assert_ne!(changed, artifact);
            let error = kernel
                .check_qmatch_source_v5(changed.as_bytes(), request)
                .unwrap_err();
            assert_eq!(error.code, "contract", "{replacement}: {error}");
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn original_workspace_examples_fit_the_shared_exact_work_limit() {
    for (source, outputs) in [
        (
            include_str!(
                "fixtures/authoring_sessions/scoped-workspace-v030/attempt-01/clean-restores/main.qli"
            ),
            1,
        ),
        (
            include_str!(
                "fixtures/authoring_sessions/scoped-workspace-v030/attempt-01/dirty-restores/main.qli"
            ),
            2,
        ),
    ] {
        let checked = selected_at(source, "main::main");
        assert_eq!(checked.program().output_ports().len(), outputs);
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_context_checks_original_phase_parameters_and_aliases() {
    use qleisli::contract::exact::{Budget, Exact, Matrix};
    use qleisli::contract::{BasisType, Circuit};
    for parameters in [
        "let target=phase[1,3](h(target));",
        "static let numerator=1;static let denominator=3;let target=phase[numerator,denominator](h(target));",
    ] {
        let source = format!(
            "#![no_implicit_prelude]\n
            pub enum Selector{{Zero,One}}
            unitary fn idle(q:Q<Bit>)->Q<Bit>{{q}}
            unitary fn marked(q:Q<Bit>)->Q<Bit>{{phase[1,3](q)}}
            pub unitary fn select(selector:Q<Selector>,target:Q<Bit>)->(Q<Selector>,Q<Bit>){{
                {parameters}
                let(selector,target)=qmatch(selector,target){{Selector::Zero=>idle,Selector::One=>marked}};
                (selector,phase[7,3](target))}}"
        );
        let accepted = selected_at(&source, "main::select");
        let raw = accepted.program().raw();
        assert_eq!(raw.operations.len(), 6);
        for (index, exponent) in [(1, 1), (5, 7)] {
            let qleisli::ir::RawOp::ApplyUnitary { steps, .. } = &raw.operations[index] else {
                panic!("original phase must retain its own Raw interval");
            };
            let actual = Circuit::new(BasisType::Bit, steps.clone())
                .unwrap()
                .matrix(&mut Budget::new(10_000))
                .unwrap();
            let expected = Matrix::new(
                2,
                2,
                vec![
                    Exact::one(),
                    Exact::zero(),
                    Exact::zero(),
                    Exact::phase(exponent),
                ],
            )
            .unwrap();
            assert_eq!(actual, expected);
        }
        kernel().check_program(accepted.program()).unwrap();
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_nominal_qmatch_binds_the_actual_complete_call() {
    let source = "pub enum Tri { A, B, C }
        pub unitary fn idle(q:Q<Unit>)->Q<Unit>{q}
        pub unitary fn phase(q:Q<Unit>)->Q<Unit>{global_phase_eighth(q)}
        pub unitary fn keep(s:Q<Tri>,q:Q<Unit>)->(Q<Tri>,Q<Unit>){
            qmatch(s,q){Tri::C=>phase,Tri::A=>idle,Tri::B=>phase}}";
    let selected = selected(source);
    let request = selected.program().runtime_result().unwrap();
    assert!(
        matches!(request.parameters[0].get(1), Some(Atom::Finite(Basis::Enum(_, labels))) if labels == &["A", "B", "C"])
    );
    assert_eq!(request.public_effect, qleisli::ir::Effect::Unitary);
    kernel().check_program(selected.program()).unwrap();
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_checks_nominal_basis_rows_and_rejects_padding_leaks() {
    use qleisli::ir::RawOp;

    let source =
        include_str!("fixtures/authoring_sessions/nominal-basis-rows-v030/attempt-01/main.qli");
    let selected = selected(source);
    let program = selected.program();
    assert!(program.qmatch_source_checked());
    assert!(matches!(
        program.raw().operations.first(),
        Some(RawOp::LiftBasis { table, .. }) if table == &[1, 2, 0, 3]
    ));
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let original = r#""table":[1,2,0,3],"tag":"lift_basis""#;
    assert_eq!(artifact.matches(original).count(), 1);
    for table in ["[2,0,1,3]", "[1,2,3,0]"] {
        let changed = format!(r#""table":{table},"tag":"lift_basis""#);
        let artifact = artifact.replacen(original, &changed, 1);
        let error = kernel()
            .check_qmatch_source_v5(artifact.as_bytes(), program.request().unwrap())
            .unwrap_err();
        assert_eq!(error.code, "contract", "{error}");
        assert!(
            error.message.contains("Lean native checker rejected"),
            "{error}"
        );
    }

    let standalone = source.replace(
        "qmatch(s, q) { Tri::C => phase, Tri::B => idle, Tri::A => idle }",
        "(s, q)",
    );
    let selected = self::selected(&standalone);
    assert_eq!(
        selected.program().source_body_scope(),
        Some("finite-source-basis-context-v5")
    );
    assert!(!selected.program().qmatch_source_checked());
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn standalone_basis_checks_the_original_nominal_output_and_scope() {
    use qleisli::ir::RawOp;

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/standalone-nominal-basis-v030/attempt-01/output");
    let selected = ParsedProgram::load(BTreeMap::from([("main".into(), root.join("main.qli"))]))
        .unwrap()
        .instantiate_runtime_with_types(
            "main::prepare",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel())
        .unwrap();
    let program = selected.program();
    let request = program.request().unwrap();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-basis-context-v5")
    );
    assert!(!program.qmatch_source_checked());
    assert!(
        program
            .raw()
            .operations
            .iter()
            .any(|op| matches!(op, RawOp::LiftBasis { table, .. } if table == &[2]))
    );
    kernel().check_program(program).unwrap();

    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let table = r#""table":[2],"tag":"lift_basis""#;
    assert_eq!(artifact.matches(table).count(), 1);
    let forged = artifact.replacen(table, r#""table":[3],"tag":"lift_basis""#, 1);
    let error = kernel()
        .check_qmatch_source_v5(forged.as_bytes(), request)
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");
    assert!(
        error.message.contains("Lean native checker rejected"),
        "{error}"
    );

    let encoded = std::str::from_utf8(request).unwrap();
    let wrong_scope = encoded.replace(
        "finite-source-basis-context-v5",
        "finite-source-qmatch-context-v5",
    );
    let error = kernel()
        .check_qmatch_source_v5(program.artifact(), wrong_scope.as_bytes())
        .unwrap_err();
    assert_eq!(error.code, "format", "{error}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn protected_nominal_predicate_checks_the_original_body_and_literal_table() {
    use qleisli::ir::RawOp;
    let source = "#![no_implicit_prelude]
        pub enum Tri { A, B, C }
        classical fn is_b(tag:Tri)->Bit{match tag{Tri::A=>0,Tri::B=>1,Tri::C=>0}}
        unitary fn mark(q:Q<Bit>)->Q<Bit>{phase[1,1](q)}
        pub unitary fn keep(q:Q<Tri>, spectator:Q<Unit>)->(Q<Tri>,Q<Unit>){
            (with_computed(q,is_b){|flag|mark(flag)},spectator)}";
    let selected = selected(source);
    let program = selected.program();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-basis-context-v5")
    );
    assert!(matches!(
        program.raw().operations.as_slice(),
        [RawOp::ComputeUseUncompute { function, targets, ancilla_wires, .. }]
            if function == &[0, 1, 0, 0] && targets.is_empty() && ancilla_wires.len() == 1
    ));
    kernel().check_program(program).unwrap();
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let request = program.request().unwrap();
    for (original, forged) in [
        (r#""function":[0,1,0,0]"#, r#""function":[0,0,1,0]"#),
        (r#""function":[0,1,0,0]"#, r#""function":[0,1,0,1]"#),
        ("Tri::B=>1", "Tri::B=>0"),
        ("phase[1,1](q)", "phase[1,2](q)"),
    ] {
        assert_eq!(artifact.matches(original).count(), 1, "{original}");
        let changed = artifact.replacen(original, forged, 1);
        let error = kernel()
            .check_qmatch_source_v5(changed.as_bytes(), request)
            .unwrap_err();
        assert_eq!(error.code, "contract", "{error}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn nominal_predicate_leaves_padding_between_product_rows() {
    use qleisli::ir::RawOp;
    let source = "#![no_implicit_prelude]
        pub enum Tri { A, B, C }
        classical fn choose((tag,b):(Tri,Bit))->Bit{match tag{Tri::A=>b,Tri::B=>1,Tri::C=>0}}
        pub unitary fn keep(q:Q<(Tri,Bit)>)->Q<(Tri,Bit)>{
            with_computed(q,choose){|flag|phase[1,1](flag)}}";
    let selected = selected(source);
    assert!(matches!(
        selected.program().raw().operations.as_slice(),
        [RawOp::ComputeUseUncompute { function, .. }]
            if function == &[0, 1, 0, 0, 1, 1, 0, 0]
    ));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn project_checks_a_nominal_predicate_with_its_original_callee() {
    let source = "#![no_implicit_prelude]
        pub enum Tri { A, B, C }
        classical fn is_b(tag:Tri)->Bit{match tag{Tri::A=>0,Tri::B=>1,Tri::C=>0}}
        unitary fn mark(q:Q<Tri>)->Q<Tri>{with_computed(q,is_b){|flag|phase[1,1](flag)}}
        observe fn main()->Unit{discard(mark(basis unit(()) as _{Tri::B}))}";
    let program = compile_project(&SourceRoot::new(source).0).unwrap();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-basis-context-v5")
    );
    assert_eq!(
        run_closed(&program, SimulationLimits::default()).unwrap(),
        BTreeMap::from([(vec![], 1.0)])
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn certified_nominal_predicate_binds_both_original_actions() {
    use qleisli::ir::RawOp;
    let source = "#![no_implicit_prelude]
        pub enum Tri { A, B, C }
        classical fn is_b(tag:Tri)->Bit{match tag{Tri::A=>0,Tri::B=>1,Tri::C=>0}}
        unitary fn logical(q:Q<Tri>)->Q<Tri>{global_phase_eighth(q)}
        pub unitary fn keep(q:Q<Tri>)->Q<Tri>{
            with_computed(q,is_b,logical){|data,flag|(global_phase_eighth(data),flag)}}";
    let selected = selected(source);
    let program = selected.program();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-basis-context-v5")
    );
    assert!(matches!(
        program.raw().operations.as_slice(),
        [RawOp::CertifiedCompute { function, use_steps, logical_steps, .. }]
            if function == &[0, 1, 0, 0] && use_steps == logical_steps
    ));
    kernel().check_program(program).unwrap();
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let request = program.request().unwrap();
    let phases = r#""phases":[1]"#;
    assert_eq!(artifact.matches(phases).count(), 2);
    let forged = artifact.replace(phases, r#""phases":[2]"#);
    assert_eq!(
        kernel()
            .check_qmatch_source_v5(forged.as_bytes(), request)
            .unwrap_err()
            .code,
        "contract"
    );

    let closed =
        format!("{source} fn main()->Unit{{discard(keep(basis unit(()) as _{{Tri::B}}))}}");
    let project = compile_project(&SourceRoot::new(&closed).0).unwrap();
    assert_eq!(
        project.source_body_scope(),
        Some("finite-source-basis-context-v5")
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn named_compute_and_inline_predicates_fit_the_shared_budget_independently() {
    let studies =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/authoring_sessions");
    let study = studies.join("named-predicate-v033/attempt-01");
    let controls = studies.join("predicate-controls-v033/attempt-01");
    let named = compile_project(&study.join("named")).unwrap();
    let inline = compile_project(&study.join("inline")).unwrap();
    for program in [&named, &inline] {
        assert_eq!(
            program.source_body_scope(),
            Some("finite-source-basis-context-v5")
        );
        let probabilities = run_closed(program, SimulationLimits::default()).unwrap();
        assert_eq!(probabilities.len(), 1);
        assert!((probabilities[&Vec::new()] - 1.0).abs() < 1e-12);
    }
    let original = std::str::from_utf8(named.artifact()).unwrap();
    let request = named.request().unwrap();
    let checker = kernel();
    checker
        .check_qmatch_source_v5(original.as_bytes(), request)
        .unwrap();
    // The same public distribution cannot justify a different invocation,
    // changed emitted action or stale evidence for the original helper.
    let changed = original.replace("Mode::B,0", "Mode::A,0");
    assert_ne!(changed, original);
    assert!(
        checker
            .check_qmatch_source_v5(changed.as_bytes(), request)
            .is_err()
    );
    assert!(
        checker
            .check_qmatch_source_v5(original.as_bytes(), inline.request().unwrap())
            .is_err()
    );
    for (case, changed, intended) in [
        ("altered", "Mode::A,0", "Mode::B,0"),
        ("phase", "global_phase_eighth(h(b))", "h(b)"),
    ] {
        let other = compile_project(&controls.join(case)).unwrap();
        assert_eq!(other.source_body_scope(), named.source_body_scope());
        let written = std::str::from_utf8(other.artifact()).unwrap();
        let stale = written.replace(changed, intended);
        assert_ne!(written, stale);
        let error = checker
            .check_qmatch_source_v5(stale.as_bytes(), request)
            .unwrap_err();
        assert_eq!(error.code, "contract", "{case}: {error}");
    }
    // The extra uncalled wrapper requires a fresh check in this project
    // API. Its full source snapshot now has a distinct native allowance.
    let additional = compile_project(&controls.join("more")).unwrap();
    assert_eq!(additional.source_body_scope(), named.source_body_scope());
    let probabilities = run_closed(&additional, SimulationLimits::default()).unwrap();
    assert_eq!(probabilities.len(), 1);
    assert!((probabilities[&Vec::new()] - 1.0).abs() < 1e-12);
}

// Audit the retained comparison separately from the live budget and contract tests.
#[test]
fn named_predicate_measurements_include_each_reply_and_host_work() {
    let report = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/named-predicate-v033/work.csv");
    let data = std::fs::read_to_string(report).unwrap();
    let (mut source, mut host, mut replies) = (0, 0, 0);
    let mut native = [0, 0];
    for row in data.lines().skip(1) {
        let fields: [&str; 6] = row.split(',').collect::<Vec<_>>().try_into().unwrap();
        source += fields[1].parse::<usize>().unwrap();
        host += fields[2].parse::<usize>().unwrap();
        let count = fields[3].split_ascii_whitespace().count();
        replies += count;
        for (total, charges) in native.iter_mut().zip(&fields[4..]) {
            let work = charges.split_ascii_whitespace();
            assert_eq!(work.clone().count(), count, "{}", fields[0]);
            *total += work.map(|v| v.parse::<usize>().unwrap()).sum::<usize>();
        }
    }
    assert_eq!((source, host, replies), (267_444, 10_266, 76));
    assert_eq!(native.map(|n| n + host), [17_160_301, 16_811_917]);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn certified_nominal_predicate_preserves_split_join_axes() {
    use qleisli::ir::{CircuitAction, RawOp};
    let source = "#![no_implicit_prelude]
        pub enum Mode { A, B, C }
        classical fn is_b((m,b):(Mode,Bit))->Bit{match m{Mode::A=>0,Mode::B=>1,Mode::C=>0}}
        unitary fn logical(q:Q<(Mode,Bit)>)->Q<(Mode,Bit)>{
            let (m,b)=split(q);
            join(m,h(b))
        }
        pub unitary fn keep(q:Q<(Mode,Bit)>)->Q<(Mode,Bit)>{
            with_computed(q,is_b,logical){|data,flag|
                let (m,b)=split(data);
                let (b,m)=split(join(b,m));
                (join(m,h(b)),flag)
            }
        }";
    let selected = selected(source);
    let program = selected.program();
    assert!(matches!(
        program.raw().operations.as_slice(),
        [RawOp::CertifiedCompute { function, use_steps, logical_steps, .. }]
            if function == &[0, 1, 0, 0, 0, 1, 0, 0]
                && use_steps == logical_steps && use_steps.len() == 1
                && use_steps[0].controls.is_empty()
                && use_steps[0].action == CircuitAction::Hadamard { target: 2 }
    ));
    kernel().check_program(program).unwrap();

    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let expected = r#""action":{"tag":"hadamard","target":2}"#;
    let wrong_axis = r#""action":{"tag":"hadamard","target":0}"#;
    assert_eq!(artifact.matches(expected).count(), 2);
    let forged = artifact.replace(expected, wrong_axis);
    assert_eq!(
        kernel()
            .check_qmatch_source_v5(forged.as_bytes(), program.request().unwrap())
            .unwrap_err()
            .code,
        "contract"
    );

    let closed = "#![no_implicit_prelude]
        enum Mode{A,B,C}
        classical fn p((m,b):(Mode,Bit))->Bit{match m{Mode::A=>0,Mode::B=>1,Mode::C=>0}}
        unitary fn g(q:Q<(Mode,Bit)>)->Q<(Mode,Bit)>{let(m,b)=split(q);join(m,h(b))}
        observe fn main()->Unit{
            let q=basis unit(()) as _{(Mode::B,0)};
            discard(with_computed(q,p,g){|q,f|let(m,b)=split(q);(join(m,h(b)),f)})
        }";
    let project = compile_project(&SourceRoot::new(closed).0).unwrap();
    assert_eq!(
        project.source_body_scope(),
        Some("finite-source-basis-context-v5")
    );
    let outcomes = run_closed(&project, SimulationLimits::default()).unwrap();
    assert_eq!(outcomes.len(), 1);
    assert!((outcomes[&Vec::new()] - 1.0).abs() < 1e-12);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_arm_compares_the_original_nominal_meaning_to_the_applied_operator() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/nominal-meaning-arm-v030/attempt-01/main.qli");
    let source = ParsedProgram::load(BTreeMap::from([("main".into(), path)])).unwrap();
    let finite = source.finite_meaning_target("main::Flip").unwrap();
    assert_eq!(finite.permutation_table(), [1, 0]);
    let selected = source
        .instantiate_runtime_with_types(
            "main::select",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel())
        .unwrap();
    let program = selected.program();
    assert!(program.qmatch_source_checked());
    kernel().check_program(program).unwrap();

    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let original = "Flag::Flip => not bit";
    assert_eq!(artifact.matches(original).count(), 1);
    let stale = artifact.replacen(original, "Flag::Flip => bit", 1);
    let error = kernel()
        .check_qmatch_source_v5(stale.as_bytes(), program.request().unwrap())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");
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
fn standalone_nominal_meaning_checks_the_actual_call_interval_and_scope() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(
            "tests/fixtures/authoring_sessions/standalone-nominal-meaning-v030/attempt-01/selected",
        )
        .join("main.qli");
    let source = ParsedProgram::load(BTreeMap::from([("main".into(), path)])).unwrap();
    let selected = source
        .instantiate_runtime_with_types(
            "main::undo",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel())
        .unwrap();
    let program = selected.program();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-meaning-context-v5")
    );
    assert!(!program.qmatch_source_checked());
    kernel().check_program(program).unwrap();

    let request = program.request().unwrap();
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    for (before, after) in [
        ("Label::Mark => b", "Label::Mark => 0"),
        (r#""adjoint":true"#, r#""adjoint":false"#),
    ] {
        assert_eq!(artifact.matches(before).count(), 1);
        let stale = artifact.replacen(before, after, 1);
        let error = kernel()
            .check_qmatch_source_v5(stale.as_bytes(), request)
            .unwrap_err();
        assert_eq!(error.code, "contract", "{error}");
        assert!(
            error.message.contains("Lean native checker rejected"),
            "{error}"
        );
    }

    let wrong_scope = std::str::from_utf8(request).unwrap().replace(
        "finite-source-meaning-context-v5",
        "finite-source-basis-context-v5",
    );
    let error = kernel()
        .check_qmatch_source_v5(program.artifact(), wrong_scope.as_bytes())
        .unwrap_err();
    assert_eq!(error.code, "format", "{error}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn rectangular_nominal_meaning_checks_the_written_supplier_and_return_code() {
    let source = r#"#![no_implicit_prelude]
        pub enum Mode { A, B, C }
        isometry fn specification(q: Q<Unit>) -> Q<Mode> { basis q as _ { Mode::B } }
        isometry fn implementation(q: Q<Unit>) -> Q<Mode> { basis q as _ { Mode::B } }
        meaning Prepare: Unit -> Mode = reference(specification);
        isometry fn invoke[const U: Op<Unit -> Mode>](q: Q<Unit>) -> Q<Mode>
            requires Applicable(U) { U(q) }
        pub isometry fn prepare(q: Q<Unit>) -> Q<Mode> {
            invoke[checked_op(implementation, Prepare)](q)
        }"#;
    let selected = selected_at(source, "main::prepare");
    let program = selected.program();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-meaning-context-v5")
    );
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    assert!(artifact.contains(r#""root":0"#));
    let programs = artifact.find(r#""programs":[{"#).unwrap();
    let first_table = r#""table":[1]"#;
    let offset = programs + artifact[programs..].find(first_table).unwrap();
    for code in [0, 3] {
        let mut mutated = artifact.to_owned();
        mutated.replace_range(
            offset..offset + first_table.len(),
            &format!(r#""table":[{code}]"#),
        );
        let error = kernel()
            .check_qmatch_source_v5(mutated.as_bytes(), program.request().unwrap())
            .unwrap_err();
        assert_eq!(error.code, "contract", "{error}");
    }

    let unused = source.replace("{ U(q) }", "{ basis q as _ { Mode::A } }");
    let selected = selected_at(&unused, "main::prepare");
    assert_eq!(
        selected.program().source_body_scope(),
        Some("finite-source-meaning-context-v5")
    );
    let mismatched = unused.replace(
        "implementation(q: Q<Unit>) -> Q<Mode> { basis q as _ { Mode::B } }",
        "implementation(q: Q<Unit>) -> Q<Mode> { basis q as _ { Mode::C } }",
    );
    assert_ne!(unused, mismatched);
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), mismatched)]),
    )
    .unwrap();
    let error = parsed
        .instantiate_runtime_with_types(
            "main::prepare",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error:?}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn declared_rectangular_nominal_meaning_checks_used_and_unused_supplies() {
    let source = "#![no_implicit_prelude]
pub enum M{A,B,C}
isometry fn r(q:Q<Unit>)->Q<M>{basis q as _{M::B}}
isometry fn a(q:Q<Unit>)->Q<M>{basis q as _{M::B}}
meaning P:Unit->M=reference(r);
isometry fn f[const U:Op<Unit->M,P>](q:Q<Unit>)->Q<M> requires Applicable(U){U(q)}
pub isometry fn g(q:Q<Unit>)->Q<M>{f[a](q)}";
    let unused = source.replace("{U(q)}", "{basis q as _{M::A}}");
    let written = source.replace("f[a]", "f[checked_op(a,P)]");
    for original in [source, unused.as_str(), written.as_str()] {
        let selected = selected_at(original, "main::g");
        assert_eq!(
            selected.program().source_body_scope(),
            Some("finite-source-meaning-context-v5")
        );
    }
    let closed = source.replace(
        "pub isometry fn g(q:Q<Unit>)->Q<M>{f[a](q)}",
        "pub observe fn main()->Unit{discard(f[a](unit(())));()}",
    );
    let project = SourceRoot::new(&closed);
    let checked = compile_project(&project.0).unwrap();
    assert_eq!(
        checked.source_body_scope(),
        Some("finite-source-meaning-context-v5")
    );

    let wrong = unused.replace(
        "fn a(q:Q<Unit>)->Q<M>{basis q as _{M::B}}",
        "fn a(q:Q<Unit>)->Q<M>{basis q as _{M::C}}",
    );
    assert_ne!(unused, wrong);
    let parsed =
        ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), wrong)])).unwrap();
    let error = parsed
        .instantiate_runtime_with_types(
            "main::g",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error:?}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn nominal_meaning_checks_the_original_cycle_and_inverse_on_three_labels() {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/nominal-meaning-ports-v030/attempt-01/selected");
    let selected = ParsedProgram::load(BTreeMap::from([(
        "main".into(),
        directory.join("main.qli"),
    )]))
    .unwrap()
    .instantiate_runtime_with_types(
        "main::undo",
        Default::default(),
        Default::default(),
        Default::default(),
    )
    .unwrap()
    .compile_runtime_with_kernel(&kernel())
    .unwrap();
    let program = selected.program();
    let request = program.request().unwrap();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-meaning-context-v5")
    );
    kernel().check_program(program).unwrap();
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let inverse = r#""permutation":[2,0,1,3]"#;
    let phases = r#""phases":[0,0,0,0]"#;
    for (before, after) in [
        (inverse, r#""permutation":[1,2,0,3]"#),
        (inverse, r#""permutation":[3,0,1,2]"#),
        (phases, r#""phases":[0,4,0,0]"#),
    ] {
        assert_eq!(artifact.matches(before).count(), 1);
        let forged = artifact.replacen(before, after, 1);
        let error = kernel()
            .check_qmatch_source_v5(forged.as_bytes(), request)
            .unwrap_err();
        assert_eq!(error.code, "contract", "{error}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn project_executes_the_checked_nominal_meaning_interval() {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/nominal-meaning-ports-v030/attempt-01/project");
    let program = compile_project(&directory).unwrap();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-meaning-context-v5")
    );
    assert_eq!(
        run_closed(&program, SimulationLimits::default()).unwrap(),
        BTreeMap::from([(vec![], 1.0)])
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn composed_meaning_keeps_the_nominal_intermediate_reference() {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "tests/fixtures/authoring_sessions/nominal-meaning-composition-v030/attempt-03/selected",
    );
    let source = ParsedProgram::load(BTreeMap::from([(
        "main".into(),
        directory.join("main.qli"),
    )]))
    .unwrap();
    let old_target = source.finite_meaning_target("main::Flip").unwrap_err();
    assert!(
        old_target
            .message()
            .contains("original typed runtime transport"),
        "{old_target}"
    );
    let selected = source
        .instantiate_runtime_with_types(
            "main::undo",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap()
        .compile_runtime_with_kernel(&kernel())
        .unwrap();
    let program = selected.program();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-meaning-context-v5")
    );
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let applied = r#""permutation":[1,0]"#;
    assert_eq!(artifact.matches(applied).count(), 1);
    let forged = artifact.replacen(applied, r#""permutation":[0,1]"#, 1);
    let error = kernel()
        .check_qmatch_source_v5(forged.as_bytes(), program.request().unwrap())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");

    let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "tests/fixtures/authoring_sessions/nominal-meaning-composition-v030/attempt-03/project",
    );
    let program = compile_project(&project).unwrap();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-meaning-context-v5")
    );
    assert_eq!(
        run_closed(&program, SimulationLimits::default()).unwrap(),
        BTreeMap::from([(vec![true], 1.0)])
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn tensor_meaning_checks_the_phase_on_the_original_nominal_product_axis() {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "tests/fixtures/authoring_sessions/nominal-meaning-composition-v030/attempt-03/tensor",
    );
    let selected = ParsedProgram::load(BTreeMap::from([(
        "main".into(),
        directory.join("main.qli"),
    )]))
    .unwrap()
    .instantiate_runtime_with_types(
        "main::undo",
        Default::default(),
        Default::default(),
        Default::default(),
    )
    .unwrap()
    .compile_runtime_with_kernel(&kernel())
    .unwrap();
    let program = selected.program();
    assert_eq!(
        program.source_body_scope(),
        Some("finite-source-meaning-context-v5")
    );
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let axis = r#""indices":[2]"#;
    assert!(artifact.contains(axis));
    let forged = artifact.replacen(axis, r#""indices":[0]"#, 1);
    let error = kernel()
        .check_qmatch_source_v5(forged.as_bytes(), program.request().unwrap())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_nominal_basis_lift_uses_logical_dimensions() {
    use qleisli::ir::{Effect, RawOp};

    let source = r#"#![no_implicit_prelude]
pub enum Tri { A, B, C }
unitary fn idle(q: Q<Bit>) -> Q<Bit> { q }
pub isometry fn keep(s: Q<Unit>, q: Q<Bit>, r: Q<Tri>) -> (Q<Unit>, Q<Bit>, Q<(Bit, Bit)>) {
    let r = basis r as tag { match tag { Tri::B => (1,0), Tri::A => (0,0), Tri::C => (0,1) } };
    let (s,q) = qmatch(s,q) { 0 => idle };
    (s,q,r)
}
"#;
    let accepted = selected(source);
    let program = accepted.program();
    assert!(program.qmatch_source_checked());
    assert_eq!(
        program.runtime_result().unwrap().public_effect,
        Effect::Isometry
    );
    assert!(matches!(
        program.raw().operations.first(),
        Some(RawOp::LiftBasis { table, .. }) if table == &[0, 1, 2, 3]
    ));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_binds_nominal_sources_used_only_in_the_body() {
    let entry = include_str!(
        "fixtures/authoring_sessions/nominal-body-provenance-v030/attempt-01/main.qli"
    );
    let labels = include_str!(
        "fixtures/authoring_sessions/nominal-body-provenance-v030/attempt-01/labels.qli"
    );
    let selected = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([
            ("main".into(), entry.into()),
            ("labels".into(), labels.into()),
        ]),
    )
    .unwrap()
    .instantiate_runtime_with_types(
        "main::keep",
        Default::default(),
        Default::default(),
        Default::default(),
    )
    .unwrap()
    .compile_runtime_with_kernel(&kernel())
    .unwrap();
    let program = selected.program();
    kernel().check_program(program).unwrap();

    // The physical circuit and all public port types remain unchanged. The
    // original body may no longer construct or project this private field.
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    assert_eq!(artifact.matches("pub bit: Bit").count(), 1);
    let private = artifact.replacen("pub bit: Bit", "bit: Bit", 1);
    let error = kernel()
        .check_qmatch_source_v5(private.as_bytes(), program.request().unwrap())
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
fn selected_mixed_runtime_binds_foreign_nominal_body_dependencies() {
    let main = "#![no_implicit_prelude] use labels::Packet;
        pub unitary fn keep(q:Q<Bit>)->(Q<Bit>,Bit){
            let packet=Packet{bit:1}; (q,packet.bit)
        }";
    let labels = "pub struct Packet{pub bit:Bit}";
    let selected = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([
            ("main".into(), main.into()),
            ("labels".into(), labels.into()),
        ]),
    )
    .unwrap()
    .instantiate_runtime_with_types(
        "main::keep",
        Default::default(),
        Default::default(),
        Default::default(),
    )
    .unwrap()
    .compile_runtime_with_kernel(&kernel())
    .unwrap();
    let program = selected.program();
    assert!(program.runtime_result().is_some());
    assert!(!program.qmatch_source_checked());
    kernel().check_program(program).unwrap();

    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    assert_eq!(artifact.matches("pub bit:Bit").count(), 1);
    let private = artifact.replacen("pub bit:Bit", "bit:Bit", 1);
    let error = kernel()
        .check_runtime_root(private.as_bytes(), program.request().unwrap())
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
fn selected_nominal_qmatch_checks_every_original_selection_in_order() {
    // The unchanged first authoring attempt: repeated H/Z sectors cancel as a
    // whole, so checking only the final identity would miss incorrect intervals.
    let source = "pub enum Tag { A, B, C, D }\nunitary fn idle(q: Q<Bit>) -> Q<Bit> { q }\nunitary fn turn(q: Q<Bit>) -> Q<Bit> { h(q) }\nunitary fn sign(q: Q<Bit>) -> Q<Bit> { phase[1,1](q) }\npub unitary fn route(s:Q<Tag>, q:Q<Bit>) -> (Q<Tag>,Q<Bit>) { let (s,q)=qmatch(s,q) { Tag::D=>sign, Tag::B=>turn, Tag::A=>idle, Tag::C=>sign }; qmatch(s,q) { Tag::D=>sign, Tag::B=>turn, Tag::A=>idle, Tag::C=>sign } }\n";
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    let instance = parsed
        .instantiate_runtime_with_types(
            "main::route",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap();
    let accepted = instance.compile_runtime_with_kernel(&kernel()).unwrap();
    let raw = accepted.program().raw();
    assert_eq!(raw.operations.len(), 6);
    assert_eq!(raw.quantum_inputs.len(), 2);
    assert_eq!(raw.quantum_outputs.len(), 2);
    kernel().check_program(accepted.program()).unwrap();

    for effect in ["unitary", "isometry", "observe"] {
        let source = format!(
            "pub enum Tag{{A,B}}
            unitary fn idle(q:Q<Bit>)->Q<Bit>{{q}}
            unitary fn sign(q:Q<Bit>)->Q<Bit>{{phase[1,1](q)}}
            pub {effect} fn keep(q:Q<Bit>,u:Q<Unit>,s:Q<Tag>)->(Q<Unit>,Q<Tag>,Q<Bit>){{
                let pair=(s,q); let (s,q)=pair;
                let (s,q)=qmatch(s,q){{Tag::B=>sign,Tag::A=>idle}};
                let next=qmatch(s,q){{Tag::A=>idle,Tag::B=>sign}};
                let (s,q)=next; (u,s,q)}}"
        );
        let accepted = selected(&source);
        let raw = accepted.program().raw();
        assert_eq!(raw.operations.len(), 6);
        assert_eq!(raw.quantum_outputs[0], raw.quantum_inputs[1].token);
        assert!(raw.quantum_inputs[1].wires.is_empty());
        kernel().check_program(accepted.program()).unwrap();
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_nominal_qmatch_retains_branch_phis_after_input_or_measurement() {
    use qleisli::ir::{Effect, RawOp};

    let source = r#"pub enum Tag { A, B }
unitary fn keep(q: Q<Bit>) -> Q<Bit> { q }
unitary fn turn(q: Q<Bit>) -> Q<Bit> { h(phase[1,3](h(q))) }
unitary fn choose(s: Q<Tag>, q: Q<Bit>) -> (Q<Tag>, Q<Bit>) {
    qmatch(s,q) { Tag::B => turn, Tag::A => keep }
}
pub unitary fn route(s: Q<Tag>, q: Q<Bit>, b: Bit) -> (Q<Tag>, Q<Bit>, Bit) {
    let (s,q,c) = if b {
        let (s,q) = choose(s,q);
        (s,q,1)
    } else {
        (s,q,0)
    };
    (s,q,c)
}
"#;
    let observed = source
        .replace("pub unitary fn route", "pub observe fn route")
        .replace("b: Bit)", "a: Q<Bit>)")
        .replace(
            "    let (s,q,c) = if b",
            "    let b = measure_z(a);\n    let (s,q,c) = if b",
        );
    let prepared = observed
        .replace(", a: Q<Bit>", "")
        .replace("measure_z(a)", "measure_z(h(init0()))");
    let explicit_basis = prepared.replace(
        "    let b = measure_z(h(init0()));",
        "    let a = basis unit(()) as _ { 0 };\n    let b = measure_z(h(a));",
    );
    for (source, expected_effect) in [
        (source, Effect::Unitary),
        (&observed, Effect::Observe),
        (&prepared, Effect::Observe),
        (&explicit_basis, Effect::Observe),
    ] {
        let accepted = selected_at(source, "main::route");
        assert!(accepted.program().qmatch_source_checked());
        let raw = accepted.program().raw();
        assert_eq!(raw.declared_effect, expected_effect);
        let Some(RawOp::ClassicalBranch {
            quantum_phis,
            classical_phis,
            ..
        }) = raw
            .operations
            .iter()
            .find(|op| matches!(op, RawOp::ClassicalBranch { .. }))
        else {
            panic!("the original ordinary branch must be retained");
        };
        assert_eq!(
            raw.quantum_outputs,
            quantum_phis
                .iter()
                .map(|phi| phi.output)
                .collect::<Vec<_>>()
        );
        assert_eq!(classical_phis.len(), 1);
        assert_eq!(raw.classical_outputs, [classical_phis[0].output]);
        kernel().check_program(accepted.program()).unwrap();
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_retains_extra_zero_width_owners_and_original_result_order() {
    for reverse in [false, true] {
        for (effect, expected) in [
            ("unitary", qleisli::ir::Effect::Unitary),
            ("isometry", qleisli::ir::Effect::Isometry),
            ("observe", qleisli::ir::Effect::Observe),
        ] {
            let (params, result, value) = if reverse {
                (
                    "q:Q<Unit>,s:Q<Tri>,z:Q<Unit>",
                    "(Q<Unit>,Q<Tri>,Q<Unit>)",
                    "(q,s,z)",
                )
            } else {
                (
                    "s:Q<Tri>,q:Q<Unit>,z:Q<Unit>",
                    "(Q<Tri>,Q<Unit>,Q<Unit>)",
                    "(s,q,z)",
                )
            };
            let source = format!(
                "pub enum Tri{{A,B,C}}
                pub unitary fn idle(q:Q<Unit>)->Q<Unit>{{q}}
                pub unitary fn phase(q:Q<Unit>)->Q<Unit>{{global_phase_eighth(q)}}
                pub {effect} fn keep({params})->{result}{{
                    let(s,q)=qmatch(s,q){{Tri::A=>idle,Tri::B=>phase,Tri::C=>idle}};
                    {value}}}"
            );
            let accepted = selected(&source);
            let raw = accepted.program().raw();
            assert_eq!(raw.quantum_inputs.len(), 3);
            assert_eq!(raw.quantum_outputs.len(), 3);
            let last = raw.quantum_inputs[2].token;
            assert!(raw.quantum_inputs[2].wires.is_empty());
            assert_eq!(raw.quantum_outputs[2], last);
            assert_eq!(
                accepted.program().runtime_result().unwrap().public_effect,
                expected
            );
            kernel().check_program(accepted.program()).unwrap();
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_checks_wide_interfaces_in_separate_sectors() {
    let variants = (0..16)
        .map(|ordinal| format!("L{ordinal}"))
        .collect::<Vec<_>>()
        .join(", ");
    for (selector, declaration) in [
        ("Bits<4>", String::new()),
        ("Selector", format!("pub enum Selector {{ {variants} }}")),
    ] {
        let arms = (0..16)
            .rev()
            .map(|ordinal| {
                let label = if selector == "Selector" {
                    format!("Selector::L{ordinal}")
                } else {
                    ordinal.to_string()
                };
                format!("{label} => global_phase_eighth")
            })
            .collect::<Vec<_>>()
            .join(", ");
        let source = format!(
            "#![no_implicit_prelude]
            {declaration}
            pub unitary fn route(s: Q<{selector}>, q: Q<Bits<3>>) -> (Q<{selector}>, Q<Bits<3>>) {{
                qmatch(s, q) {{ {arms} }}
            }}"
        );
        let selected = selected_at(&source, "main::route");
        let program = selected.program();
        assert!(program.qmatch_source_checked());
        let widths = program
            .raw()
            .quantum_inputs
            .iter()
            .map(|port| port.shape.bits)
            .collect::<Vec<_>>();
        assert_eq!(widths, [4, 3]);
        kernel().check_program(program).unwrap();
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qif_and_qmatch_retain_their_original_selection_order() {
    let source = r#"#![no_implicit_prelude]
pub enum Selector { A, B }
unitary fn mark(q: Q<Bit>) -> Q<Bit> { phase[1,3](q) }
pub unitary fn route(s: Q<Selector>, c: Q<Bit>, q: Q<Bit>) -> (Q<Selector>,Q<Bit>,Q<Bit>) {
    let (c,q) = qif(c,q) { 0 => h, 1 => mark };
    let (s,q) = qmatch(s,q) { Selector::B => h, Selector::A => mark };
    (s,c,q)
}
"#;
    let selected = selected_at(source, "main::route");
    let program = selected.program();
    assert!(program.qmatch_source_checked());
    let mut request =
        qleisli::interchange::qmatch::v5::Request::decode(program.request().unwrap()).unwrap();
    let [qif, qmatch] = request.context.sites.as_slice() else {
        panic!("both original selection sites must be retained");
    };
    assert_eq!(
        qif.position.offset as usize,
        source.find("qif(c,q)").unwrap()
    );
    assert_eq!(
        qmatch.position.offset as usize,
        source.find("qmatch(s,q)").unwrap()
    );
    assert!(qif.position.start + qif.position.count <= qmatch.position.start);
    kernel().check_program(program).unwrap();

    request.context.sites[0].arms.swap(0, 1);
    let error = kernel()
        .check_qmatch_source_v5(program.artifact(), &request.encode().unwrap())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");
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
fn selected_qmatch_keeps_controlled_permutations_after_evidence_preparation() {
    let source = "unitary fn flip(q:Q<Bit>)->Q<Bit>{h(phase[1,1](h(q)))}
        unitary fn idle(q:Q<(Bit,Bit)>)->Q<(Bit,Bit)>{q}
        unitary fn exchange(q:Q<(Bit,Bit)>)->Q<(Bit,Bit)>{let(a,b)=split(q);join(b,a)}
        unitary fn increment(q:Q<(Bit,Bit)>)->Q<(Bit,Bit)>{
            let(a,b)=split(q);let(a,b)=controlled(flip)(a,b);let a=flip(a);join(a,b)}
        unitary fn decrement(q:Q<(Bit,Bit)>)->Q<(Bit,Bit)>{
            let(a,b)=split(q);let a=flip(a);let(a,b)=controlled(flip)(a,b);join(a,b)}
        pub unitary fn route(s:Q<Bits<2>>,q:Q<(Bit,Bit)>)->(Q<Bits<2>>,Q<(Bit,Bit)>){
            qmatch(s,q){3=>decrement,0=>idle,2=>increment,1=>exchange}}";
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    let instance = parsed
        .instantiate_runtime_with_types(
            "main::route",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap();
    let accepted = instance.compile_runtime_with_kernel(&kernel()).unwrap();
    assert_eq!(accepted.program().raw().quantum_inputs.len(), 2);
    assert_eq!(accepted.program().raw().quantum_outputs.len(), 2);
    kernel().check_program(accepted.program()).unwrap();
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_applies_distinct_phased_arms_on_reversed_noncontiguous_axes() {
    use qleisli::contract::exact::{Budget, Exact};
    use qleisli::contract::{BasisType, Circuit};
    use qleisli::ir::{RawOp, WireId};

    let source = "#![no_implicit_prelude]
        unitary fn zero_arm(q:Q<Bit>)->Q<Bit>{phase[3,2](q)}
        unitary fn one_arm(q:Q<Bit>)->Q<Bit>{h(phase[1,1](h(phase[1,2](q))))}
        pub unitary fn route(t:Q<Bit>,r:Q<Bit>,u:Q<Unit>,s:Q<Bit>)->(Q<Bit>,Q<Bit>,Q<Unit>,Q<Bit>){
            let(s,t)=qmatch(s,t){0=>zero_arm,1=>one_arm}; (t,r,u,s)}";
    let accepted = selected_at(source, "main::route");
    let raw = accepted.program().raw();
    let [target, spectator, unit, selector] = raw.quantum_inputs.as_slice() else {
        panic!("original input owners");
    };
    assert_eq!(target.wires, [WireId(0)]);
    assert_eq!(spectator.wires, [WireId(1)]);
    assert!(unit.wires.is_empty());
    assert_eq!(selector.wires, [WireId(2)]);
    let [
        RawOp::Join {
            left,
            right,
            output: joined,
        },
        RawOp::ApplyUnitary {
            input,
            output,
            steps,
        },
        RawOp::Split {
            input: split,
            left: s,
            right: t,
            left_bits: 1,
        },
    ] = raw.operations.as_slice()
    else {
        panic!("expected the original selection interval");
    };
    assert_eq!(
        (*left, *right, input, output),
        (selector.token, target.token, joined, split)
    );
    assert_eq!(raw.quantum_outputs, [*t, spectator.token, unit.token, *s]);
    let local = Circuit::new(BasisType::Bits(2), steps.clone())
        .unwrap()
        .matrix(&mut Budget::new(100_000))
        .unwrap();
    let packed = |n: usize| (n >> 2) + 2 * (n & 1);
    for col in 0..8 {
        let (dest, phase) = if col < 4 {
            (col, 6 * (col & 1))
        } else {
            (col ^ 1, 2 * (col & 1))
        };
        for row in 0..8 {
            let actual = if (row ^ col) & 2 == 0 {
                local.get(packed(row), packed(col)).unwrap()
            } else {
                Exact::zero()
            };
            let expected = if row == dest {
                Exact::phase(phase as i32)
            } else {
                Exact::zero()
            };
            assert_eq!(actual, expected, "column {col}, row {row}");
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_binds_three_phased_arms_and_keeps_padding_dark() {
    use qleisli::contract::exact::{Budget, Exact};
    use qleisli::contract::{BasisType, Circuit};
    use qleisli::ir::RawOp;

    let source = r#"#![no_implicit_prelude]
pub enum Tri { First, Middle, Last }
unitary fn idle(q:Q<Bit>)->Q<Bit>{q}
unitary fn turn(q:Q<Bit>)->Q<Bit>{phase[3,2](q)}
unitary fn flip(q:Q<Bit>)->Q<Bit>{h(phase[1,1](h(q)))}
pub unitary fn keep(s:Q<Tri>,q:Q<Bit>)->(Q<Tri>,Q<Bit>){
    qmatch(s,q){Tri::Last=>flip,Tri::First=>idle,Tri::Middle=>turn}}
"#;
    let accepted = selected(source);
    let raw = accepted.program().raw();
    let [
        RawOp::Join {
            left,
            right,
            output: joined,
        },
        RawOp::ApplyUnitary {
            input,
            output,
            steps,
        },
        RawOp::Split {
            input: split,
            left: selector,
            right: target,
            left_bits: 2,
        },
    ] = raw.operations.as_slice()
    else {
        panic!("expected the complete two-wire selector and Bit target interval")
    };
    assert_eq!(
        (*left, *right),
        (raw.quantum_inputs[0].token, raw.quantum_inputs[1].token)
    );
    assert_eq!((input, output), (joined, split));
    assert_eq!(raw.quantum_outputs, [*selector, *target]);
    let matrix = Circuit::new(BasisType::Bits(3), steps.clone())
        .unwrap()
        .matrix(&mut Budget::new(100_000))
        .unwrap();

    // Tri occupies the two low wires. Only its three legal inputs have a
    // source meaning. Check every output, including the unused fourth label.
    for bit in 0..2 {
        for label in 0..3 {
            let col = label + 4 * bit;
            let dest = if label == 2 { col ^ 4 } else { col };
            let phase = if label == 1 && bit == 1 { 6 } else { 0 };
            for row in 0..8 {
                let expected = if row == dest {
                    Exact::phase(phase)
                } else {
                    Exact::zero()
                };
                assert_eq!(
                    matrix.get(row, col),
                    Some(expected),
                    "row {row}, column {col}"
                );
            }
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_preserves_nominal_targets_and_original_phases() {
    for (declaration, target, bits) in [
        ("pub enum Tri { A,B,C }", "Tri", 2),
        (
            "pub enum Tri { A,B,C } pub struct Record { payload: Tri, flag: Bit }",
            "Record",
            3,
        ),
        ("pub struct Empty {}", "Empty", 0),
    ] {
        for (selector, selector_declaration, labels) in [
            (
                "Select",
                "pub enum Select { Left,Right }",
                "Select::Right=>phase,Select::Left=>idle",
            ),
            ("Bit", "", "1=>phase,0=>idle"),
            ("Unit", "", "0=>phase"),
        ] {
            let source = format!(
                "{declaration} {selector_declaration}
                pub unitary fn idle(q:Q<{target}>)->Q<{target}>{{q}}
                pub unitary fn phase(q:Q<{target}>)->Q<{target}>{{global_phase_eighth(q)}}
                pub unitary fn keep(s:Q<{selector}>,q:Q<{target}>)->(Q<{selector}>,Q<{target}>){{
                    qmatch(s,q){{{labels}}}}}"
            );
            let accepted = selected(&source);
            let raw = accepted.program().raw();
            assert_eq!(raw.quantum_inputs.len(), 2);
            assert_eq!(raw.quantum_inputs[1].wires.len(), bits);
            assert_eq!(raw.quantum_outputs.len(), 2);
            let request = accepted.program().runtime_result().unwrap();
            assert!(matches!(
                request.parameters[1].get(1),
                Some(Atom::Finite(Basis::Enum(_, _) | Basis::Record(_, _)))
            ));
            kernel().check_program(accepted.program()).unwrap();
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_nominal_target_keeps_two_empty_owner_identities() {
    let accepted = selected(
        "pub enum One{Only} pub struct Empty{}
        pub unitary fn phase(q:Q<Empty>)->Q<Empty>{global_phase_eighth(q)}
        pub unitary fn keep(s:Q<One>,q:Q<Empty>)->(Q<One>,Q<Empty>){
            let pair=(s,q); let (tag,value)=pair;
            qmatch(tag,value){One::Only=>phase}}",
    );
    assert_eq!(accepted.program().raw().quantum_inputs.len(), 2);
    assert_eq!(accepted.program().raw().quantum_outputs.len(), 2);
    assert!(
        accepted
            .program()
            .raw()
            .quantum_inputs
            .iter()
            .all(|port| port.wires.is_empty())
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_nominal_target_arms_keep_original_imports_and_public_effects() {
    for effect in ["unitary", "observe", "isometry"] {
        let sources = BTreeMap::from([
            (
                "main".into(),
                "use facade::Tri; use facade::arm;
                pub unitary fn keep(s:Q<Bit>,q:Q<Tri>)->(Q<Bit>,Q<Tri>){
                    qmatch(s,q){0=>arm,1=>arm}}"
                    .into(),
            ),
            (
                "facade".into(),
                "pub use types::Tri; pub use implementation::arm;".into(),
            ),
            ("types".into(), "pub enum Tri{A,B,C}".into()),
            (
                "implementation".into(),
                format!(
                    "use types::Tri;
                pub {effect} fn arm(q:Q<Tri>)->Q<Tri>{{global_phase_eighth(q)}}"
                ),
            ),
        ]);
        let result = ParsedProgram::parse(Edition::E2026, sources)
            .and_then(|parsed| {
                parsed.instantiate_runtime_with_types(
                    "main::keep",
                    Default::default(),
                    Default::default(),
                    Default::default(),
                )
            })
            .map_err(|error| error.to_string())
            .and_then(|instance| {
                instance
                    .compile_runtime_with_kernel(&kernel())
                    .map_err(|error| error.message)
            });
        assert_eq!(result.is_ok(), effect == "unitary", "{effect}: {result:?}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_nominal_qmatch_keeps_structural_moves_and_suspended_callers() {
    let declarations = "pub enum Tri { A,B,C }
        pub unitary fn idle(q:Q<Bit>)->Q<Bit>{q}
        pub unitary fn phase(q:Q<Bit>)->Q<Bit>{global_phase_eighth(q)}
        pub unitary fn route(s:Q<Tri>,q:Q<Bit>)->(Q<Tri>,Q<Bit>){
            let pair=(s,q); let (tag,value)=pair;
            let result=qmatch(tag,value){Tri::C=>phase,Tri::A=>idle,Tri::B=>phase};
            let (tag,value)=result; (tag,value)}";
    let source = format!(
        "{declarations}
        pub unitary fn keep(s:Q<Tri>,q:Q<Bit>,r:Q<Bit>)->(Q<Bit>,Q<Tri>,Q<Bit>){{
            let r=h(r); let (s,q)=route(s,q); (r,s,q)}}"
    );
    let accepted = selected(&source);
    let raw = accepted.program().raw();
    assert_eq!(raw.quantum_inputs.len(), 3);
    assert_eq!(raw.quantum_outputs.len(), 3);
    kernel().check_program(accepted.program()).unwrap();
    let empty = selected(
        "pub enum One{Only}
        pub unitary fn phase(q:Q<Unit>)->Q<Unit>{global_phase_eighth(q)}
        pub unitary fn keep(s:Q<One>,q:Q<Unit>)->(Q<One>,Q<Unit>){
            let result=qmatch(s,q){One::Only=>phase}; result}",
    );
    assert_eq!(empty.program().raw().quantum_inputs.len(), 2);
    assert!(
        empty
            .program()
            .raw()
            .quantum_inputs
            .iter()
            .all(|port| port.wires.is_empty())
    );
    assert_eq!(empty.program().raw().quantum_outputs.len(), 2);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_nominal_qmatch_retains_named_basis_preparation_and_hidden_observation() {
    use qleisli::ir::{Effect, RawOp};

    let source =
            "pub enum Tri{A,B,C}
            pub unitary fn idle(q:Q<Unit>)->Q<Unit>{q}
            pub observe fn keep(s:Q<Tri>,q:Q<Unit>)->(Q<Tri>,Q<Unit>){
                let hidden=measure_z(init0()); qmatch(s,q){Tri::A=>idle,Tri::B=>idle,Tri::C=>idle}}"
        ;
    let accepted = selected(source);
    let program = accepted.program();
    assert!(program.qmatch_source_checked());
    assert_eq!(
        program.runtime_result().unwrap().public_effect,
        Effect::Observe
    );
    let raw = program.raw();
    assert_eq!(raw.declared_effect, Effect::Observe);
    assert!(raw.classical_outputs.is_empty());
    assert!(matches!(
        raw.operations.as_slice(),
        [
            RawOp::PackUnit { output: unit },
            RawOp::LiftBasis { input, output, table, .. },
            RawOp::MeasureZ { input: measured, .. },
            rest @ ..
        ] if unit == input && output == measured && table == &[0] && !rest.is_empty()
    ));
    kernel().check_program(program).unwrap();
    // Preparing |1> is also a valid Raw isometry. The same original source
    // still prepares |0>, even when the measurement result stays hidden.
    let artifact = std::str::from_utf8(program.artifact()).unwrap();
    let original = r#""table":[0],"tag":"lift_basis""#;
    let changed = r#""table":[1],"tag":"lift_basis""#;
    assert_eq!(artifact.matches(original).count(), 1);
    let altered = artifact.replacen(original, changed, 1);
    let error = kernel()
        .check_qmatch_source_v5(altered.as_bytes(), program.request().unwrap())
        .unwrap_err();
    assert_eq!(error.code, "contract", "{error}");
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
fn selected_qmatch_context_retains_the_exact_prefix_phase() {
    use qleisli::contract::exact::{Budget, Exact, Matrix};
    use qleisli::contract::{BasisType, Circuit};
    let accepted = selected(
        "pub enum Tri{A,B,C}
        pub unitary fn idle(q:Q<Unit>)->Q<Unit>{q}
        pub unitary fn keep(s:Q<Tri>,q:Q<Unit>)->(Q<Tri>,Q<Unit>){
            let s=global_phase_eighth(s);
            qmatch(s,q){Tri::A=>idle,Tri::B=>idle,Tri::C=>idle}}",
    );
    let raw = accepted.program().raw();
    assert_eq!(raw.operations.len(), 4);
    let qleisli::ir::RawOp::ApplyUnitary { input, steps, .. } = &raw.operations[0] else {
        panic!("the original scalar action must precede the selection");
    };
    assert_eq!(*input, raw.quantum_inputs[0].token);
    let actual = Circuit::new(BasisType::Bits(2), steps.clone())
        .unwrap()
        .matrix(&mut Budget::new(10_000))
        .unwrap();
    let expected = Matrix::new(
        4,
        4,
        (0..16)
            .map(|index| {
                if index / 4 == index % 4 {
                    Exact::phase(1)
                } else {
                    Exact::zero()
                }
            })
            .collect(),
    )
    .unwrap();
    assert_eq!(actual, expected);
    kernel().check_program(accepted.program()).unwrap();
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_context_preserves_grouped_postorder_calls_and_zero_width_owners() {
    let accepted = selected(
        "pub enum Tag{A,B}
        unitary fn idle(q:Q<Bit>)->Q<Bit>{q}
        pub unitary fn keep(s:Q<Tag>,q:Q<Bit>,z:Q<Unit>)->(Q<Unit>,Q<Tag>,Q<Bit>){
            let q=((/* λ */ h((h(q)))));
            let (s,q)=((/* μ */ qmatch(s,q){Tag::A=>idle,Tag::B=>idle}));
            let q=(h(h(q))); (z,s,q)}",
    );
    let raw = accepted.program().raw();
    assert_eq!(raw.operations.len(), 7);
    assert!(raw.quantum_inputs[2].wires.is_empty());
    assert_eq!(raw.quantum_outputs[0], raw.quantum_inputs[2].token);
    kernel().check_program(accepted.program()).unwrap();
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_context_checks_builtin_pairs_with_a_nominal_spectator() {
    let source = "pub enum Tag{A,B}
        unitary fn idle(q:Q<Bit>)->Q<Bit>{q}
        unitary fn turn(q:Q<Bit>)->Q<Bit>{h(q)}
        pub unitary fn keep(s:Q<Bit>,q:Q<Bit>,z:Q<Tag>)->(Q<Tag>,Q<Bit>,Q<Bit>){
            let(s,q)=qmatch(s,q){0=>idle,1=>turn}; (z,s,q)}";
    let accepted = selected(source);
    let raw = accepted.program().raw();
    assert_eq!(raw.quantum_outputs[0], raw.quantum_inputs[2].token);
    kernel().check_program(accepted.program()).unwrap();

    // The original v5 request carries primitive arm bodies alongside the
    // same typed spectator and selected ports.
    let primitives = source.replace("0=>idle,1=>turn", "0=>h,1=>h");
    let accepted = selected(&primitives);
    assert!(accepted.program().qmatch_source_checked());
    let raw = accepted.program().raw();
    assert_eq!(raw.quantum_outputs[0], raw.quantum_inputs[2].token);
    kernel().check_program(accepted.program()).unwrap();
    let root = SourceRoot::new(&primitives);
    let cli = std::process::Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .args([
            "check",
            "--entry=main::keep",
            "--ir-profile=raw",
            "--format=json",
        ])
        .arg(format!(
            "--module=main={}",
            root.0.join("main.qli").display()
        ))
        .output()
        .unwrap();
    let output = String::from_utf8(cli.stdout).unwrap();
    assert!(cli.status.success(), "{output}");
    assert!(
        output.contains("\"scope\":\"finite-source-qmatch-context-v5\""),
        "{output}"
    );
    assert!(output.contains("\"source_steps_checked\":true"));
    assert!(output.contains("\"source_preservation_verified\":false"));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_builtin_qmatch_keeps_the_runtime_root_for_register_primitives() {
    let accepted = selected(
        "pub unitary fn keep(s:Q<Bit>,q:Q<Bits<1>>)->(Q<Bit>,Q<Bits<1>>){
            let (b,r)=take_bit[1,0](q);
            let (s,b)=qmatch(s,b){0=>h,1=>h};
            (s,put_bit[1,0](b,r))
        }",
    );
    assert!(!accepted.program().qmatch_source_checked());
    kernel().check_program(accepted.program()).unwrap();
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_builtin_qmatch_keeps_the_runtime_root_for_exclusive_access() {
    for source in [
        "pub unitary fn keep(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
            h(excl q);
            qmatch(s,q){0=>h,1=>h}
        }",
        "unitary fn apply(q:Q<Bit>)->Q<Bit>{h(excl q);q}
        pub unitary fn keep(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
            qmatch(s,apply(q)){0=>h,1=>h}
        }",
    ] {
        let accepted = selected(source);
        assert!(!accepted.program().qmatch_source_checked());
        kernel().check_program(accepted.program()).unwrap();
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_builtin_qmatch_keeps_the_runtime_root_for_function_contracts() {
    let accepted = selected(
        "unitary fn implementation(q:Q<Bit>)->Q<Bit>{h(q)}
        unitary fn specification(q:Q<Bit>)->Q<Bit>{h(q)}
        pub unitary fn keep(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
            let q=apply_contract(implementation,specification,q);
            qmatch(s,q){0=>h,1=>h}
        }",
    );
    assert!(!accepted.program().qmatch_source_checked());
    kernel().check_program(accepted.program()).unwrap();
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_nominal_qmatch_binds_compound_static_child_intervals() {
    let accepted = selected(
        "pub enum Flag { A, B }
        pub unitary fn keep(s:Q<Flag>,q:Q<Bit>)->(Q<Flag>,Q<Bit>){
            let q=if static 1==1 {let q=phase[1,3](q);h(q)} else {q};
            qmatch(s,q){Flag::A=>h,Flag::B=>global_phase_eighth}
        }",
    );
    assert!(accepted.program().qmatch_source_checked());
    let request =
        qleisli::interchange::qmatch::v5::Request::decode(accepted.program().request().unwrap())
            .unwrap();
    let [interval] = request.context.static_intervals.as_slice() else {
        panic!("expected the selected original compound interval");
    };
    assert_eq!(interval.parent, request.context.positions[0]);
    assert_eq!(
        interval
            .children
            .iter()
            .map(|child| (child.start, child.count))
            .collect::<Vec<_>>(),
        [(0, 1), (1, 1)]
    );
    kernel().check_program(accepted.program()).unwrap();
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_builtin_qmatch_keeps_the_runtime_root_for_static_continuations() {
    let source = "pub unitary fn keep[const n:Nat](s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
        let q=if static n==0 {if static n==0 {h(q)} else {q}} else {q};
        qmatch(s,q){0=>h,1=>h}
    }";
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    for n in [0, 1] {
        let kernel = kernel();
        let instance = parsed
            .instantiate_runtime_with_types(
                "main::keep",
                Default::default(),
                BTreeMap::from([("n".into(), n)]),
                Default::default(),
            )
            .unwrap();
        let accepted = instance.compile_runtime_with_kernel(&kernel).unwrap();
        assert_eq!(accepted.program().qmatch_source_checked(), n == 1);
        kernel.check_program(accepted.program()).unwrap();
    }
    for source in [
        "use std::state::init0;
        pub isometry fn keep(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>,Q<Bit>){
            let fresh=if static 0==0 {init0()} else {init0()};
            let (s,q)=qmatch(s,q){0=>h,1=>h};
            (s,q,fresh)
        }",
        "pub unitary fn keep(s:Q<Bit>,q:Q<Bit>,b:Bit)->(Q<Bit>,Q<Bit>){
            let q=if static 0==0 {if b {h(q)} else {q}} else {q};
            qmatch(s,q){0=>h,1=>h}
        }",
    ] {
        let accepted = selected(source);
        assert!(!accepted.program().qmatch_source_checked());
        kernel().check_program(accepted.program()).unwrap();
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_nominal_qmatch_uses_original_imports_and_public_arm_effects() {
    for effect in ["unitary", "observe", "isometry"] {
        let main = "use facade::Tri; use facade::arm;
            pub unitary fn keep(s:Q<Tri>,q:Q<Unit>)->(Q<Tri>,Q<Unit>){
                qmatch(s,q){Tri::C=>arm,Tri::A=>arm,Tri::B=>arm}}";
        let sources = BTreeMap::from([
            ("main".into(), main.into()),
            (
                "facade".into(),
                "pub use types::Tri; pub use implementation::arm;".into(),
            ),
            ("types".into(), "pub enum Tri{A,B,C}".into()),
            (
                "implementation".into(),
                format!("pub {effect} fn arm(q:Q<Unit>)->Q<Unit>{{q}}"),
            ),
        ]);
        let result = ParsedProgram::parse(Edition::E2026, sources)
            .and_then(|parsed| {
                parsed.instantiate_runtime_with_types(
                    "main::keep",
                    Default::default(),
                    Default::default(),
                    Default::default(),
                )
            })
            .map_err(|error| error.to_string())
            .and_then(|instance| {
                instance
                    .compile_runtime_with_kernel(&kernel())
                    .map_err(|error| error.message)
            });
        assert_eq!(result.is_ok(), effect == "unitary", "{effect}: {result:?}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_uses_the_common_original_source_and_named_arm_evidence() {
    let source = "pub unitary fn idle(q:Q<Unit>)->Q<Unit>{q}
        pub unitary fn phase(q:Q<Unit>)->Q<Unit>{global_phase_eighth(q)}
        pub unitary fn keep(s:Q<Bit>,q:Q<Unit>)->(Q<Bit>,Q<Unit>){
            qmatch(s,q){1=>phase,0=>idle}}";
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    let instance = parsed
        .instantiate_runtime_with_types(
            "main::keep",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap();
    let kernel = kernel();
    let selected = instance.compile_runtime_with_kernel(&kernel).unwrap();
    assert!(selected.program().qmatch_source_checked());
    let request = selected.program().runtime_result().unwrap();
    assert_eq!(
        request.parameters,
        vec![
            vec![Atom::Quantum, Atom::Finite(Basis::Bit)],
            vec![Atom::Quantum, Atom::Finite(Basis::Unit)]
        ]
    );
    assert_eq!(request.public_effect, qleisli::ir::Effect::Unitary);
    assert_eq!(
        kernel
            .check_program(selected.program())
            .unwrap()
            .program()
            .runtime_result(),
        Some(request)
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_keeps_public_arm_effects_and_checks_inactive_arms() {
    let root = "use helper::arm;
        pub unitary fn keep(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
            qmatch(s,q){0=>h,1=>arm}}";
    for effect in ["observe", "isometry"] {
        let error = ParsedProgram::parse(
            Edition::E2026,
            BTreeMap::from([
                ("main".into(), root.into()),
                (
                    "helper".into(),
                    format!("pub {effect} fn arm(q:Q<Bit>)->Q<Bit>{{q}}"),
                ),
            ]),
        )
        .unwrap_err();
        assert!(
            error.to_string().contains("Unitary") || error.to_string().contains("unitary"),
            "{error}"
        );
    }
    let source = "pub unitary fn idle(q:Q<Bit>)->Q<Bit>{q}
        pub unitary fn keep[const n:Nat](s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
            if static n==0 {(s,q)} else {qmatch(s,q){0=>idle,1=>idle}}}";
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    assert!(
        parsed
            .requires_typed_runtime_transport("main::keep")
            .unwrap()
    );
    for n in [0, 1] {
        let instance = parsed
            .instantiate_runtime_with_types(
                "main::keep",
                Default::default(),
                BTreeMap::from([("n".into(), n)]),
                Default::default(),
            )
            .unwrap();
        instance.compile_runtime_with_kernel(&kernel()).unwrap();
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_static_bases_and_naturals_keep_the_original_generic_interface() {
    let source = "pub enum Tri{A,B,C} pub unitary fn keep[const A:Basis,const n:Nat](q:Q<A>,word:Bits<n>)->(Q<A>,Bits<n>) requires n>=1 {(q,word)}";
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    let instance = parsed
        .instantiate_runtime_with_types(
            "main::keep",
            BTreeMap::from([("A".into(), parsed.basis_binding("main::Tri").unwrap())]),
            BTreeMap::from([("n".into(), 1)]),
            Default::default(),
        )
        .unwrap();
    let selected = instance.compile_runtime_with_kernel(&kernel()).unwrap();
    let request = selected.program().runtime_result().unwrap();
    assert_eq!(request.static_naturals, vec![("n".into(), 1)]);
    assert_eq!(request.static_bases[0].0, "A");
    assert!(
        matches!(&request.static_bases[0].1[0], Basis::Enum(origin, _)
        if origin.source == source)
    );
    assert_eq!(request.parameters[1], vec![Atom::Finite(Basis::Bits(1))]);
    assert_eq!(request.input_rows, vec![vec![false], vec![true]]);
    assert_eq!(
        kernel()
            .check_program(selected.program())
            .unwrap()
            .program()
            .runtime_result(),
        Some(request)
    );
    assert!(run_closed(selected.program(), SimulationLimits::default()).is_err());
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_unused_static_nominal_actuals_retain_their_source_in_closed_execution() {
    let parsed = ParsedProgram::parse(Edition::E2026, BTreeMap::from([
        ("main".into(), "pub observe fn keep[const Unused:Basis,const n:Nat]()->Bit requires n>=1 {measure_z(init0())}".into()),
        ("types".into(), "pub enum Tri{A,B,C}".into()),
    ])).unwrap();
    let instance = parsed
        .instantiate_runtime_with_types(
            "main::keep",
            BTreeMap::from([("Unused".into(), parsed.basis_binding("types::Tri").unwrap())]),
            BTreeMap::from([("n".into(), 2)]),
            Default::default(),
        )
        .unwrap();
    let selected = instance.compile_runtime_with_kernel(&kernel()).unwrap();
    let request = selected.program().runtime_result().unwrap();
    assert!(
        matches!(&request.static_bases[0].1[0], Basis::Enum(origin, _)
        if origin.module == "types" && origin.source == "pub enum Tri{A,B,C}")
    );
    assert_eq!(request.static_naturals, vec![("n".into(), 2)]);
    assert_eq!(request.public_effect, qleisli::ir::Effect::Observe);
    assert_eq!(
        run_closed(selected.program(), SimulationLimits::default()).unwrap(),
        BTreeMap::from([(vec![false], 1.0)])
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_generic_dependencies_preserve_nominal_owners_and_distinct_formals() {
    let source = "pub enum Tri{A,B,C} pub struct Empty{} pub struct Item{tag:Tri,bit:Bit}
        pub unitary fn relay[const X:Basis,const m:Nat](q:Q<X>,word:Bits<m>)->(Q<X>,Bits<m>) requires m>=1 {(q,word)}
        pub unitary fn keep[const n:Nat,const A:Basis](q:Q<A>,word:Bits<n>)->(Q<A>,Bits<n>) requires n>=1 {relay[A,n](q,word)}";
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    for name in ["main::Tri", "main::Empty", "main::Item"] {
        let instance = parsed
            .instantiate_runtime_with_types(
                "main::keep",
                BTreeMap::from([("A".into(), parsed.basis_binding(name).unwrap())]),
                BTreeMap::from([("n".into(), 1)]),
                Default::default(),
            )
            .unwrap();
        let selected = instance.compile_runtime_with_kernel(&kernel()).unwrap();
        let request = selected.program().runtime_result().unwrap();
        assert_eq!(request.static_naturals, vec![("n".into(), 1)]);
        assert_eq!(request.static_bases[0].0, "A");
        assert_eq!(request.parameters[1], vec![Atom::Finite(Basis::Bits(1))]);
        assert_eq!(request.input_storage[0][0], request.storage[1]);
        assert_eq!(request.public_effect, qleisli::ir::Effect::Unitary);
        assert_eq!(
            kernel()
                .check_program(selected.program())
                .unwrap()
                .program()
                .runtime_result(),
            Some(request)
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn ordinary_generic_forwarding_does_not_grant_nominal_control() {
    for action in ["controlled(relay[A])(c,q)", "(c,adjoint(relay[A])(q))"] {
        let parsed = ParsedProgram::parse(
            Edition::E2026,
            BTreeMap::from([(
                "main".into(),
                format!(
                    "pub enum Tri{{A,B,C}}
        pub unitary fn relay[const X:Basis](q:Q<X>)->Q<X>{{q}}
        pub unitary fn keep[const A:Basis](c:Q<Bit>,q:Q<A>)->(Q<Bit>,Q<A>){{{action}}}"
                ),
            )]),
        )
        .unwrap();
        let instance = parsed
            .instantiate_runtime_with_types(
                "main::keep",
                BTreeMap::from([("A".into(), parsed.basis_binding("main::Tri").unwrap())]),
                Default::default(),
                Default::default(),
            )
            .unwrap();
        let error = instance.compile_runtime_with_kernel(&kernel()).unwrap_err();
        assert!(error.message.contains("nominal"), "{error:?}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn generic_runtime_actuals_keep_original_nominal_names_and_nested_type_arguments() {
    let declarations = "pub enum Tri{A,B,C}
        pub unitary fn relay[const X:Basis](q:Q<X>)->Q<X>{q}";
    for body in [
        "pub unitary fn keep(q:Q<Tri>)->Q<Tri>{relay[type(Tri)](q)}",
        "pub unitary fn keep(q:Q<(Tri,Bits<0>)>)->Q<(Tri,Bits<0>)>{relay[type((Tri,Bits<0>))](q)}",
    ] {
        let source = format!("{declarations}{body}");
        compile_project(&SourceRoot::new(&format!("{source} fn main()->Unit{{()}}")).0).unwrap();
        let checked = selected(&source);
        let request = checked.program().runtime_result().unwrap();
        assert_eq!(request.input_storage[0], request.storage);
        assert_eq!(request.parameters[0], request.result);
        assert_eq!(request.public_effect, qleisli::ir::Effect::Unitary);
    }
    let source = format!("{declarations}
        pub unitary fn keep[const A:Basis,const n:Nat](q:Q<(A,Bits<n>)>)->Q<(A,Bits<n>)>{{relay[type((A,Bits<n>))](q)}}");
    let parsed =
        ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), source)])).unwrap();
    let instance = parsed
        .instantiate_runtime_with_types(
            "main::keep",
            BTreeMap::from([("A".into(), parsed.basis_binding("main::Tri").unwrap())]),
            BTreeMap::from([("n".into(), 0)]),
            Default::default(),
        )
        .unwrap();
    let checked = instance.compile_runtime_with_kernel(&kernel()).unwrap();
    let request = checked.program().runtime_result().unwrap();
    assert_eq!(request.input_storage[0], request.storage);
    assert_eq!(request.parameters[0], request.result);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn imported_generic_runtime_call_executes_with_unused_nominal_actuals() {
    let parsed = ParsedProgram::parse(Edition::E2026, BTreeMap::from([
        ("main".into(), "use helper::relay; pub observe fn keep[const A:Basis,const n:Nat]()->Bit requires n>=1 {measure_z(relay[A,n](init0()))}".into()),
        ("helper".into(), "pub unitary fn relay[const Unused:Basis,const m:Nat](q:Q<Bit>)->Q<Bit> requires m>=1 {q}".into()),
        ("types".into(), "pub enum Tri{A,B,C}".into()),
    ])).unwrap();
    let instance = parsed
        .instantiate_runtime_with_types(
            "main::keep",
            BTreeMap::from([("A".into(), parsed.basis_binding("types::Tri").unwrap())]),
            BTreeMap::from([("n".into(), 1)]),
            Default::default(),
        )
        .unwrap();
    let checked = instance.compile_runtime_with_kernel(&kernel()).unwrap();
    assert!(checked.program().runtime_result().is_some());
    assert_eq!(
        run_closed(checked.program(), SimulationLimits::default()).unwrap(),
        BTreeMap::from([(vec![false], 1.0)])
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn ordinary_generic_calls_check_unused_nominal_actuals_and_closed_partial_widths() {
    let source = "pub enum Tri{A,B,C}
        unitary fn relay[const Unused:Basis]()->Unit{()}
        unitary fn main()->Unit{relay[type(Tri)]()}";
    let program = compile_project(&SourceRoot::new(source).0).unwrap();
    assert_eq!(
        run_closed(&program, SimulationLimits::default()).unwrap(),
        BTreeMap::from([(vec![], 1.0)])
    );
    let source = "unitary fn relay[const Unused:Basis](q:Q<Unit>)->Q<Unit>{q}
        unitary fn unused[const A:Basis](q:Q<Unit>)->Q<Unit>{relay[type((A,Bits<4294967295>,Bit))](q)}
        pub unitary fn keep()->Unit{()}";
    let parsed = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([("main".into(), source.into())]),
    )
    .unwrap();
    let instance = parsed
        .instantiate_runtime_with_types(
            "main::keep",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap();
    let error = instance.compile_runtime_with_kernel(&kernel()).unwrap_err();
    assert!(error.message.contains("u32"), "{error:?}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn generic_nominal_calls_preserve_the_callees_public_observe_effect() {
    let helper = "pub observe fn opaque[const A:Basis](q:Q<A>)->Q<A>{q}";
    for effect in ["unitary", "isometry", "observe"] {
        let source = format!(
            "use helper::opaque; pub enum Tri{{A,B,C}}
            pub {effect} fn keep[const B:Basis](q:Q<B>)->Q<B>{{opaque[B](q)}}"
        );
        let parsed = ParsedProgram::parse(
            Edition::E2026,
            BTreeMap::from([("main".into(), source), ("helper".into(), helper.into())]),
        );
        if effect != "observe" {
            let error = parsed.unwrap_err();
            assert_eq!(error.code(), "effect", "{error}");
            continue;
        }
        let parsed = parsed.unwrap();
        let instance = parsed
            .instantiate_runtime_with_types(
                "main::keep",
                BTreeMap::from([("B".into(), parsed.basis_binding("main::Tri").unwrap())]),
                Default::default(),
                Default::default(),
            )
            .unwrap();
        let checked = instance.compile_runtime_with_kernel(&kernel()).unwrap();
        assert_eq!(
            checked.program().runtime_result().unwrap().public_effect,
            qleisli::ir::Effect::Observe
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn source_keeps_mixed_inputs_nominal_quantum_types_and_original_input_order() {
    let source = "pub enum Tri {A,B,C} pub unitary fn keep(flag:Bit,q:Q<Tri>)->(Bit,Q<Tri>){(flag,q)} fn main()->Unit{()}";
    // Project checking also visits the original public helper, with no fake entry.
    compile_project(&SourceRoot::new(source).0).unwrap();
    let selected = selected(source);
    let request = selected.program().runtime_result().unwrap();
    assert_eq!(selected.runtime_parameters(), 2);
    assert_eq!(request.parameters[0], vec![Atom::Finite(Basis::Bit)]);
    assert_eq!(request.parameters[1][0], Atom::Quantum);
    assert!(
        matches!(&request.parameters[1][1], Atom::Finite(Basis::Enum(origin, labels))
        if origin.source == source && origin.module == "main" && labels == &["A","B","C"])
    );
    assert_eq!(request.result[0], Atom::Finite(Basis::Pair));
    assert_eq!(request.input_rows, vec![vec![false], vec![true]]);
    let Storage::Quantum(input) = &request.input_storage[1][0] else {
        panic!("owner")
    };
    let Storage::Quantum(output) = &request.storage[2] else {
        panic!("returned owner")
    };
    assert_eq!(input, output);
    assert!(run_closed(selected.program(), SimulationLimits::default()).is_err());
    assert_eq!(
        kernel()
            .check_program(selected.program())
            .unwrap()
            .program()
            .runtime_result(),
        Some(request)
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn source_keeps_zero_width_quantum_owner_and_ordinary_parameter_distinct() {
    let selected = selected(
        "pub enum One{Only} pub unitary fn keep(empty:Unit,q:Q<One>)->(Q<One>,Unit){(q,empty)}",
    );
    let request = selected.program().runtime_result().unwrap();
    assert_eq!(selected.runtime_parameters(), 2);
    assert_eq!(request.parameters[0], vec![Atom::Finite(Basis::Unit)]);
    assert_eq!(selected.program().raw().quantum_inputs.len(), 1);
    assert_eq!(selected.program().raw().quantum_inputs[0].shape.bits, 0);
    assert!(matches!(request.input_storage[1][0], Storage::Quantum(_)));
    assert!(run_closed(selected.program(), SimulationLimits::default()).is_err());
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn quantum_record_and_nested_runtime_tuples_keep_distinct_shapes() {
    let selected = selected(
        "pub enum Tri{A,B,C} pub struct Packet{pub tag:Tri,pub bit:Bit} pub unitary fn keep(q:Q<Packet>,v:Tri)->((Q<Packet>,Unit),Tri){((q,()),v)}",
    );
    let request = selected.program().runtime_result().unwrap();
    assert!(
        matches!(&request.parameters[0][1], Atom::Finite(Basis::Record(origin, fields))
        if origin.declaration == "Packet" && fields == &["tag","bit"])
    );
    assert_eq!(
        request.input_rows,
        vec![vec![false, false], vec![true, false], vec![false, true]]
    );
    assert_eq!(
        request.result[..3],
        [
            Atom::Finite(Basis::Pair),
            Atom::Finite(Basis::Pair),
            Atom::Quantum
        ]
    );
    assert_eq!(request.storage[..2], [Storage::Tuple(2), Storage::Tuple(2)]);
    let Storage::Quantum(input) = &request.input_storage[0][0] else {
        panic!("record owner")
    };
    let Storage::Quantum(output) = &request.storage[2] else {
        panic!("nested record owner")
    };
    assert_eq!(input, output);
    assert_eq!(input.port.shape.bits, 3);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn source_hidden_observation_keeps_its_public_effect() {
    let source = "pub enum Tri{A,B,C} pub observe fn keep(q:Q<Tri>)->Q<Tri>{let hidden=measure_z(init0()); q} fn main()->Unit{()}";
    compile_project(&SourceRoot::new(source).0).unwrap();
    let selected = selected(source);
    assert_eq!(
        selected.program().runtime_result().unwrap().public_effect,
        qleisli::ir::Effect::Observe
    );
    assert_eq!(
        selected.program().raw().declared_effect,
        qleisli::ir::Effect::Observe
    );
    for body in ["discard(q)", "let hidden=measure_z(init0()); q"] {
        let result = if body == "discard(q)" {
            "Unit"
        } else {
            "Q<Tri>"
        };
        let dishonest = format!(
            "pub enum Tri{{A,B,C}} pub unitary fn keep(q:Q<Tri>)->{result}{{{body}}} fn main()->Unit{{()}}"
        );
        assert!(compile_project(&SourceRoot::new(&dishonest).0).is_err());
        assert!(
            ParsedProgram::parse(Edition::E2026, BTreeMap::from([("main".into(), dishonest)]))
                .is_err()
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn nominal_quantum_products_split_join_without_erasing_basis_or_axis_order() {
    let selected = selected(
        "pub enum Tri{A,B,C} pub unitary fn keep(q:Q<(Tri,Bit)>)->Q<(Bit,Tri)>{let (a,b)=split(q);join(b,a)}",
    );
    let request = selected.program().runtime_result().unwrap();
    let Storage::Quantum(input) = &request.input_storage[0][0] else {
        panic!("owner")
    };
    let Storage::Quantum(output) = &request.storage[0] else {
        panic!("owner")
    };
    assert_eq!(
        input.port.wires,
        vec![
            qleisli::ir::WireId(0),
            qleisli::ir::WireId(1),
            qleisli::ir::WireId(2)
        ]
    );
    assert_eq!(
        output.port.wires,
        vec![
            qleisli::ir::WireId(2),
            qleisli::ir::WireId(0),
            qleisli::ir::WireId(1)
        ]
    );
    assert!(matches!(input.basis[1], Basis::Enum(..)));
    assert!(matches!(output.basis[2], Basis::Enum(..)));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_ordinary_result_can_observe_small_quantum_temporaries() {
    let selected = selected(
        "pub enum Tri{A,B,C} pub observe fn keep()->Tri{let b=measure_z(h(init0()));if b{Tri::B}else{Tri::A}}",
    );
    assert!(selected.program().ordinary_result().is_some());
    let actual = run_closed(selected.program(), SimulationLimits::default()).unwrap();
    assert_eq!(actual.len(), 2);
    assert!((actual[&vec![false, false]] - 0.5).abs() < 1e-12);
    assert!((actual[&vec![true, false]] - 0.5).abs() < 1e-12);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn quantum_nominal_imports_keep_original_declared_code_and_require_native_checking() {
    let leaf = "pub enum Tri{A,B,C}";
    let program = ParsedProgram::parse(
        Edition::E2026,
        BTreeMap::from([
            (
                "main".into(),
                "use facade::Tri; pub unitary fn keep(q:Q<Tri>)->Q<Tri>{global_phase_eighth(q)}"
                    .into(),
            ),
            ("facade".into(), "pub use leaf::Tri;".into()),
            ("leaf".into(), leaf.into()),
        ]),
    )
    .unwrap();
    let instance = program
        .instantiate_runtime_with_types(
            "main::keep",
            Default::default(),
            Default::default(),
            Default::default(),
        )
        .unwrap();
    let checked = instance.compile_runtime_with_kernel(&kernel()).unwrap();
    let request = checked.program().runtime_result().unwrap();
    assert!(
        matches!(&request.parameters[0][1], Atom::Finite(Basis::Enum(origin,_))
        if origin.module == "leaf" && origin.source == leaf)
    );
    assert!(!checked.program().raw().operations.is_empty());
    let missing = Kernel::new("/nonexistent/qleisli-runtime-source-test", Edition::E2026);
    assert!(instance.compile_runtime_with_kernel(&missing).is_err());
    assert!(checked.program().portable_artifact().is_err());
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn runtime_cli_reports_actual_scope_and_refuses_open_execution_and_untyped_export() {
    use std::process::Command;
    let root = SourceRoot::new("pub enum Tri{A,B,C} pub unitary fn keep(q:Q<Tri>)->Q<Tri>{q}");
    let invoke = |action: &str| {
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .args([
                action,
                "--entry=main::keep",
                "--ir-profile=raw",
                "--format=json",
            ])
            .arg(format!(
                "--module=main={}",
                root.0.join("main.qli").display()
            ))
            .output()
            .unwrap()
    };
    let checked = invoke("check");
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stdout)
    );
    let text = String::from_utf8(checked.stdout).unwrap();
    assert!(text.contains("\"scope\":\"finite-runtime-root-v2\""));
    assert!(text.contains("\"runtime_result_checked\":true"));
    assert!(text.contains("\"ordinary_result_checked\":false"));
    assert!(text.contains("\"source_preservation_verified\":false"));
    let run = invoke("run");
    assert!(!run.status.success());
    assert!(
        String::from_utf8(run.stdout)
            .unwrap()
            .contains("zero runtime parameters")
    );
    let output = root.0.join("unportable.qirf");
    let emitted = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .args([
            "emit-proposal",
            "--entry=main::keep",
            "--ir-profile=raw",
            "--format=json",
        ])
        .arg(format!(
            "--module=main={}",
            root.0.join("main.qli").display()
        ))
        .arg(format!("--output={}", output.display()))
        .output()
        .unwrap();
    assert!(!emitted.status.success());
    assert!(!output.exists());
    assert!(
        String::from_utf8(emitted.stdout)
            .unwrap()
            .contains("complete typed request transport")
    );
}
