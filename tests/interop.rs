mod common;
use common::accept;
use qleisli::AcceptedProgram;
use qleisli::interop::{
    InteropErrorKind, MAX_OPENQASM_BYTES, export_llq, export_openqasm3, export_qir_base,
    import_openqasm3,
};
use qleisli::ir::*;
use qleisli::sim::{SimulationLimits, run_closed};

const BELL: &str = include_str!("fixtures/interop/bell.qasm");
const GATES: &str = include_str!("fixtures/interop/gates.qasm");

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn openqasm_register_names_exclude_keywords() {
    let edition = qleisli::edition::Edition::E2026;
    for kind in ["qubit", "bit"] {
        for name in ["in", "pragma"] {
            let text = source(&format!("{kind} {name};"));
            let error = import_openqasm3(edition, &text).unwrap_err();
            let span = error.span.unwrap();
            assert_eq!(&text[span.start..span.end], name);
        }
    }
    assert!(
        import_openqasm3(
            edition,
            &source("qubit input_wire; bit in_bit; reset input_wire; in_bit = measure input_wire;")
        )
        .is_ok()
    );
}

fn source(body: &str) -> String {
    format!("OPENQASM 3.0; include \"stdgates.inc\"; {body}")
}
fn probability(program: &AcceptedProgram, bits: &[bool]) -> f64 {
    run_closed(program, SimulationLimits::default())
        .unwrap()
        .get(bits)
        .copied()
        .unwrap_or(0.0)
}
fn close(actual: f64, expected: f64) {
    assert!((actual - expected).abs() < 1e-12, "{actual} != {expected}");
}
fn raw(ops: Vec<RawOp>, outputs: Vec<ClassicalId>) -> AcceptedProgram {
    accept(RawProgram {
        quantum_inputs: vec![],
        classical_inputs: vec![],
        operations: ops,
        quantum_outputs: vec![],
        classical_outputs: outputs,
        declared_effect: Effect::Observe,
    })
    .unwrap()
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_export_emits_the_checked_clean_body_and_reuses_its_wire() {
    let gate = |index| CircuitStep {
        controls: vec![],
        action: CircuitAction::Hadamard { target: index },
    };
    let clean = |source, source_out, wire| RawOp::CertifiedCompute {
        source: TokenId(source),
        source_out: TokenId(source_out),
        ancilla_wires: vec![WireId(wire)],
        function: vec![0, 0],
        use_steps: vec![gate(1), gate(0), gate(1)],
        logical_steps: vec![gate(0)],
    };
    let program = raw(
        vec![
            RawOp::Init0 {
                output: TokenId(10),
                wire: WireId(6),
            },
            clean(10, 11, 7),
            clean(11, 13, 8),
            RawOp::MeasureZ {
                input: TokenId(13),
                output: ClassicalId(20),
            },
        ],
        vec![ClassicalId(20)],
    );
    let emitted = export_openqasm3(&program).unwrap();
    assert_eq!(emitted, include_str!("fixtures/interop/clean-reuse.qasm"));
    assert_eq!(
        export_llq(&program).unwrap(),
        concat!(
            "llq 1\n\ndef circuit : Circuit (Vector Bool 1) := do\n",
            "  let q0 ← qubit\n  let q1 ← qubit\n",
            "  applyGate .h [q1]\n  applyGate .h [q0]\n  applyGate .h [q1]\n",
            "  applyGate .h [q1]\n  applyGate .h [q0]\n  applyGate .h [q1]\n",
            "  measureAll #v[q0]\n\n#run circuit\n"
        )
    );
    let round_trip = import_openqasm3(qleisli::edition::Edition::E2026, &emitted).unwrap();
    close(probability(&round_trip, &[false]), 1.0);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn exported_finite_predicate_uses_ordered_targets_and_two_scratch_bits() {
    let program = raw(
        vec![
            RawOp::Init0 {
                output: TokenId(0),
                wire: WireId(4),
            },
            RawOp::Init0 {
                output: TokenId(1),
                wire: WireId(2),
            },
            RawOp::Gate {
                gate: SingleGate::H,
                input: TokenId(0),
                output: TokenId(2),
            },
            RawOp::ComputeUseUncompute {
                source: TokenId(2),
                source_out: TokenId(3),
                targets: vec![TargetTransition {
                    input: TokenId(1),
                    output: TokenId(4),
                }],
                ancilla_wires: vec![WireId(8), WireId(9)],
                function: vec![0, 3],
                use_ops: vec![ProtectedUse::ControlledTargetGate {
                    controls: vec![Control {
                        bit: ProtectedBit {
                            region: ProtectedRegion::Ancilla,
                            index: 1,
                        },
                        when_one: true,
                    }],
                    target_index: 0,
                    gate: SingleGate::X,
                }],
            },
            RawOp::MeasureZ {
                input: TokenId(4),
                output: ClassicalId(0),
            },
            RawOp::MeasureZ {
                input: TokenId(3),
                output: ClassicalId(1),
            },
        ],
        vec![ClassicalId(0), ClassicalId(1)],
    );
    let text = export_openqasm3(&program).unwrap();
    assert!(text.contains("qubit[4] q;"), "{text}");
    assert!(text.contains("cx q[3], q[1];"), "{text}");
    let imported = import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
    close(probability(&imported, &[false, false]), 0.5);
    close(probability(&imported, &[true, true]), 0.5);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_export_realizes_source_clean_and_dirty_workspaces() {
    let source = include_str!("fixtures/interop/typed-workspaces/main.qli");
    let root = common::SourceRoot::new(source);
    let source_program = qleisli::frontend::compile::compile_project(&root.0).unwrap();
    assert!(source_program.portable_artifact().is_err());
    assert!(export_qir_base(&source_program).is_err());
    let emitted = export_openqasm3(&source_program).unwrap();
    assert_eq!(
        emitted,
        include_str!("fixtures/interop/typed-workspaces.qasm")
    );
    let round_trip = import_openqasm3(qleisli::edition::Edition::E2026, &emitted).unwrap();
    close(probability(&round_trip, &[true, false]), 1.0);
    let mut cli = std::process::Command::new(env!("CARGO_BIN_EXE_qleisli"));
    cli.args(["interop", "emit-qasm"])
        .arg(&root.0)
        .arg("--input=qli");
    let output = common::run_cli_report(&mut cli, 0);
    let expected_text = emitted
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\u000a");
    assert!(output.contains(&expected_text), "{output}");
    let json = common::run_cli_report(cli.arg("--resources"), 0);
    assert!(json.contains(&expected_text), "{json}");
    let (text, resources) = qleisli::interop::export_openqasm3_with_resources(&source_program)
        .expect("Lean checks the actual workspace target");
    assert_eq!(text, emitted);
    assert!(resources.exact_work > 0);
    assert!(resources.exact_work <= qleisli::contract::DEFAULT_EXACT_WORK);
    assert_eq!(resources.qubits, 3);
    assert_eq!(resources.resets, 3);
    assert_eq!(resources.gates, 3);
    assert_eq!(resources.swaps, 0);
    assert_eq!(resources.t_gates, 0);
    assert_eq!(resources.measurements, 2);
    assert!(
        json.contains(
            "\"qubits\":3,\"resets\":3,\"gates\":3,\"swaps\":0,\"t_gates\":0,\"measurements\":2"
        ),
        "{json}",
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_workspace_resource_report_retains_zero_gate_scopes() {
    let source = "#![no_implicit_prelude]\n\
        isometry fn zero()->Q<Bit>{basis unit(()) as _ {0}}\n\
        unitary fn same(q:Q<Bit>)->Q<Bit>{q}\n\
        observe fn main()->Bit{measure_z(clean(zero(),same){|data,scratch|(data,scratch)})}";
    let root = common::SourceRoot::new(source);
    let program = qleisli::frontend::compile::compile_project(&root.0).unwrap();
    let (text, resources) = qleisli::interop::export_openqasm3_with_resources(&program).unwrap();
    assert_eq!(text, export_openqasm3(&program).unwrap());
    assert_eq!(resources.qubits, 2);
    assert_eq!(resources.resets, 2);
    assert_eq!(resources.gates, 0);
    assert_eq!(resources.measurements, 1);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_workspace_resource_report_replays_named_scopes_with_caller_spectators() {
    let source = "#![no_implicit_prelude]\n\
        isometry fn zero()->Q<Bit>{basis unit(()) as _ {0}}\n\
        unitary fn mark(q:Q<Bit>)->Q<Bit>{clean(q,h){|data,scratch|(h(data),scratch)}}\n\
        unitary fn mark_twice(q:Q<Bit>)->Q<Bit>{mark(mark(q))}\n\
        observe fn main()->(Bit,Bit){\n\
            let held=h(zero()); let q=mark_twice(zero());\n\
            let a=measure_z(held); let b=measure_z(q); (b,a)}";
    let root = common::SourceRoot::new(source);
    let program = qleisli::frontend::compile::compile_project(&root.0).unwrap();
    let (text, resources) = qleisli::interop::export_openqasm3_with_resources(&program).unwrap();
    assert!(
        text.contains("h q[0];\nh q[1];\nh q[1];\nc[0] = measure q[1];\nc[1] = measure q[0];\n")
    );
    assert_eq!(resources.qubits, 3);
    assert_eq!(resources.resets, 3);
    assert_eq!(resources.gates, 3);
    assert_eq!(resources.measurements, 2);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_indexed_access_preserves_accounted_live_wires() {
    use qleisli::frontend::compile::{ErrorCode, compile_project};
    use qleisli::interop::{OpenQasmResources, export_openqasm3_with_resources};

    let source = |access: &str| {
        "use std::state::init0;
        unitary fn keep(q:Q<Bit>)->Q<Bit>{q}
        observe fn main()->(Bit,Bit){
            let held=init0();
            let empty=basis unit(()) as _ {empty_bits()};
            let q=put_bit[1,0](init0(),empty);
            ACCESS
            let (q,empty)=take_bit[1,0](q);
            let q=clean(q,keep){|data,scratch|(data,scratch)};
            finish(basis empty as _ {()});
            (measure_z(held),measure_z(q))
        }"
        .replace("ACCESS", access)
    };
    let checked = |access| compile_project(&common::SourceRoot::new(&source(access)).0).unwrap();
    let counts = |resources: &OpenQasmResources| {
        [
            resources.qubits,
            resources.resets,
            resources.gates,
            resources.swaps,
            resources.t_gates,
            resources.measurements,
        ]
    };

    let access = checked("h(excl q[0]);");
    let explicit = checked("let (q,empty)=take_bit[1,0](q); let q=put_bit[1,0](h(q),empty);");
    assert_eq!(access.raw(), explicit.raw());
    let (text, resources) = export_openqasm3_with_resources(&access).unwrap();
    let (explicit_text, explicit_resources) = export_openqasm3_with_resources(&explicit).unwrap();
    assert_eq!(text, explicit_text);
    assert_eq!(counts(&resources), [3, 3, 1, 0, 0, 2]);
    assert_eq!(counts(&explicit_resources), counts(&resources));

    // Two further Hadamards cancel as an operator and still cost two gates.
    let extra = checked("h(excl q[0]); h(excl q[0]); h(excl q[0]);");
    assert_ne!(extra.raw(), access.raw());
    let (_, extra_resources) = export_openqasm3_with_resources(&extra).unwrap();
    assert_eq!(counts(&extra_resources), [3, 3, 3, 0, 0, 2]);

    let omitted = source("h(excl q[0]);").replace("measure_z(q)", "0");
    let error = compile_project(&common::SourceRoot::new(&omitted).0).unwrap_err();
    assert_eq!(error.code, ErrorCode::Ownership, "{error}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_workspace_resources_follow_the_selected_provider() {
    let definitions = "use std::state::init0;
        unitary fn identity(q: Q<Bit>) -> Q<Bit> { q }
        unitary fn double_h(q: Q<Bit>) -> Q<Bit> { h(h(q)) }
        unitary fn apply[const U: Op<Bit>](q: Q<Bit>) -> Q<Bit> requires Applicable(U) { U(q) }";
    for (body, invocations) in [
        (
            "let q = apply[PROVIDER](init0());
             let q = clean(q, identity) { |data, scratch| (data, scratch) };
             measure_z(apply[PROVIDER](q))",
            2,
        ),
        (
            "let q = clean(init0(), identity) { |data, scratch| (apply[PROVIDER](data), scratch) };
             measure_z(q)",
            1,
        ),
    ] {
        for (provider, gates_per_call) in [("identity", 0), ("double_h", 2)] {
            let body = body.replace("PROVIDER", provider);
            let root = common::SourceRoot::new(&format!(
                "{definitions}\npub observe fn main() -> Bit {{ {body} }}"
            ));
            let program = qleisli::frontend::compile::compile_project(&root.0).unwrap();
            let (text, resources) =
                qleisli::interop::export_openqasm3_with_resources(&program).unwrap();
            assert_eq!(text, export_openqasm3(&program).unwrap());
            assert_eq!(literal_target(&text).1.len(), gates_per_call * invocations);
            assert_eq!(resources.gates, gates_per_call * invocations);
            assert_eq!(resources.qubits, 2);
            assert_eq!(resources.measurements, 1);
        }
    }

    let phased = format!(
        "{definitions}
         unitary fn eighth(q: Q<Bit>) -> Q<Bit> {{ phase[1,3](q) }}
         pub observe fn main() -> Bit {{
             let q = clean(init0(), LOGICAL) {{ |data, scratch| (apply[eighth](data), scratch) }};
             measure_z(q)
         }}"
    );
    let accepted = common::SourceRoot::new(&phased.replace("LOGICAL", "eighth"));
    let program = qleisli::frontend::compile::compile_project(&accepted.0).unwrap();
    let (text, resources) = qleisli::interop::export_openqasm3_with_resources(&program).unwrap();
    assert_eq!(resources.t_gates, 1);
    exact_target(&text, &[0, 1]).unwrap();

    let changed = common::SourceRoot::new(&phased.replace("LOGICAL", "identity"));
    let error = qleisli::frontend::compile::compile_project(&changed.0).unwrap_err();
    assert!(
        error.message.contains("clean workspace restoration failed"),
        "{error}"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_workspace_reports_only_the_actual_provider_realization() {
    use qleisli::frontend::compile::compile_project;
    use qleisli::interop::export_openqasm3_with_resources;

    // Original authoring and command scope: "fixtures/authoring_sessions/provider-derived-resources-v030/README.md".
    let manifest =
        include_str!("fixtures/authoring_sessions/provider-derived-resources-v030/Qargo.toml");
    let cases: [(&str, &str, usize, &[&str]); 3] = [
        (
            include_str!(
                "fixtures/authoring_sessions/provider-derived-resources-v030/composed-inverse.qli"
            ),
            include_str!(
                "fixtures/authoring_sessions/provider-derived-resources-v030/composed-inverse-target.json"
            ),
            2,
            &[],
        ),
        (
            include_str!(
                "fixtures/authoring_sessions/provider-derived-resources-v030/inverse-power.qli"
            ),
            include_str!(
                "fixtures/authoring_sessions/provider-derived-resources-v030/inverse-power-target.json"
            ),
            2,
            &["sdg q[0];"],
        ),
        (
            include_str!(
                "fixtures/authoring_sessions/provider-derived-resources-v030/ordered-tensor.qli"
            ),
            include_str!(
                "fixtures/authoring_sessions/provider-derived-resources-v030/ordered-tensor-target.json"
            ),
            3,
            &["t q[0];", "tdg q[1];"],
        ),
    ];
    for (source, first_report, qubits, expected_gates) in cases {
        assert!(first_report.contains(r#""outcome":"ok""#));
        assert!(first_report.contains(&format!(r#""gates":{},"#, expected_gates.len())));
        let root = common::SourceRoot::new(source);
        root.write("Qargo.toml", manifest);
        let program = compile_project(&root.0).unwrap();
        let (target, resources) = export_openqasm3_with_resources(&program).unwrap();
        assert_eq!(target, export_openqasm3(&program).unwrap());
        assert_eq!(literal_target(&target).1.len(), expected_gates.len());
        assert_eq!(
            target
                .lines()
                .filter(|line| expected_gates.contains(line))
                .collect::<Vec<_>>(),
            expected_gates,
            "{target}"
        );
        assert_eq!(resources.gates, expected_gates.len());
        assert_eq!((resources.qubits, resources.resets), (qubits, qubits));
        assert_eq!(
            literal_output_axes(&target),
            (0..qubits - 1).collect::<Vec<_>>()
        );
    }

    let first_source_check = include_str!(
        "fixtures/authoring_sessions/provider-derived-resources-v030/unsupported-phase-check.json"
    );
    let first_refusal = include_str!(
        "fixtures/authoring_sessions/provider-derived-resources-v030/unsupported-phase-target.json"
    );
    assert!(first_source_check.contains(r#""outcome":"ok""#));
    assert!(first_refusal.contains(r#""code":"unsupported""#));
    assert!(first_refusal.contains(r#""result":null"#));

    let root = common::SourceRoot::new(include_str!(
        "fixtures/authoring_sessions/provider-derived-resources-v030/unsupported-phase.qli"
    ));
    root.write("Qargo.toml", manifest);
    let program = compile_project(&root.0).unwrap();
    let error = export_openqasm3_with_resources(&program).unwrap_err();
    assert_eq!(error.kind, InteropErrorKind::Unsupported);
    assert!(
        error.to_string().contains("uncontrolled scalar phase"),
        "{error}"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_workspace_resource_report_tracks_bits_register_axes() {
    let explicit_update = "let (bit,rest)=take_bit[2,1](q); put_bit[2,1](h(bit),rest)";
    let source = "use std::state::init0;\n\
        use std::structure::{empty,consume_empty};\n\
        unitary fn mark(q:Q<Bits<2>>)->Q<Bits<2>>{UPDATE}\n\
        observe fn main()->(Bit,Bit,Bit){\n\
            let low=init0(); let high=init0();\n\
            let q=put_bit[2,1](high,put_bit[1,0](low,empty()));\n\
            let q=clean(q,mark){|data,scratch|(mark(data),scratch)};\n\
            let (q,s)=dirty(q,init0(),mark){|data,scratch|(mark(data),scratch)};\n\
            let (upper,q)=take_bit[2,1](q); let (lower,q)=take_bit[1,0](q);\n\
            consume_empty(q); (measure_z(lower),measure_z(upper),measure_z(s))}";
    let checked = |update| {
        let root = common::SourceRoot::new(&source.replace("UPDATE", update));
        qleisli::frontend::compile::compile_project(&root.0).unwrap()
    };
    let explicit = checked(explicit_update);
    let access = checked("h(excl q[1]); q");
    assert_eq!(access.raw(), explicit.raw());
    let (text, resources) = qleisli::interop::export_openqasm3_with_resources(&access).unwrap();
    let (explicit_text, explicit_resources) =
        qleisli::interop::export_openqasm3_with_resources(&explicit).unwrap();
    assert_eq!(text, explicit_text);
    assert_eq!(
        text.lines()
            .filter(|line| line.starts_with("h "))
            .collect::<Vec<_>>(),
        ["h q[1];", "h q[1];"]
    );
    assert_eq!(literal_output_axes(&text), [0, 1, 3]);
    let counts = |resources: &qleisli::interop::OpenQasmResources| {
        [
            resources.qubits,
            resources.resets,
            resources.gates,
            resources.swaps,
            resources.t_gates,
            resources.measurements,
        ]
    };
    assert_eq!(counts(&resources), [4, 4, 2, 0, 0, 3]);
    assert_eq!(counts(&resources), counts(&explicit_resources));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_workspace_resources_bind_the_declared_controlled_phase() {
    let source = include_str!(
        "fixtures/authoring_sessions/workspace-controlled-logical-v030/attempt-02/main.qli"
    );
    let root = common::SourceRoot::new(source);
    root.write(
        "Qargo.toml",
        include_str!(
            "fixtures/authoring_sessions/workspace-controlled-logical-v030/attempt-02/Qargo.toml"
        ),
    );
    let program = qleisli::frontend::compile::compile_project(&root.0).unwrap();
    let (text, resources) = qleisli::interop::export_openqasm3_with_resources(&program).unwrap();
    assert!(
        text.contains("t q[0];\nt q[1];\ncx q[0], q[1];\ntdg q[1];\ncx q[0], q[1];\n"),
        "{text}"
    );
    assert_eq!(resources.qubits, 3);
    assert_eq!(resources.resets, 3);
    assert_eq!(resources.gates, 9);
    assert_eq!(resources.t_gates, 3);
    assert_eq!(resources.measurements, 2);
    assert!(resources.exact_work <= qleisli::contract::DEFAULT_EXACT_WORK);

    let emitted = import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
    for item in [&program, &emitted] {
        let distribution = run_closed(item, SimulationLimits::default()).unwrap();
        for (bits, expected) in [
            ([false, false], 0.625),
            ([true, false], 0.125),
            ([false, true], 0.125),
            ([true, true], 0.125),
        ] {
            close(
                distribution.get(bits.as_slice()).copied().unwrap_or(0.0),
                expected,
            );
        }
    }

    let changed = common::SourceRoot::new(include_str!(
        "fixtures/authoring_sessions/workspace-controlled-logical-v030/attempt-03/main.qli"
    ));
    changed.write(
        "Qargo.toml",
        include_str!(
            "fixtures/authoring_sessions/workspace-controlled-logical-v030/attempt-03/Qargo.toml"
        ),
    );
    let error = qleisli::frontend::compile::compile_project(&changed.0).unwrap_err();
    assert!(
        error.message.contains("clean workspace restoration failed"),
        "{error}"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_workspace_resource_report_counts_physical_clean_uncomputation() {
    let source = r#"
        use std::gate::x;
        use std::state::init0;
        use std::structure::{empty,consume_empty};

        unitary fn mark(q: Q<Bits<1>>) -> Q<Bits<1>> {
            let (bit,rest)=take_bit[1,0](q); put_bit[1,0](phase[1,1](bit),rest)
        }
        observe fn main() -> Bit {
            let q=put_bit[1,0](h(init0()),empty());
            let q=clean(q,mark) { |data,scratch|
                let (bit,rest)=take_bit[1,0](data);
                let (bit,scratch)=controlled(x)(bit,scratch);
                let scratch=phase[1,1](scratch);
                let (bit,scratch)=controlled(x)(bit,scratch);
                (put_bit[1,0](bit,rest),scratch)
            };
            let (bit,rest)=take_bit[1,0](q);
            consume_empty(rest);
            measure_z(h(bit))
        }
    "#;
    let root = common::SourceRoot::new(source);
    let program = qleisli::frontend::compile::compile_project(&root.0).unwrap();
    let (text, resources) = qleisli::interop::export_openqasm3_with_resources(&program).unwrap();
    assert_eq!(resources.qubits, 2);
    assert_eq!(resources.resets, 2);
    assert_eq!(resources.gates, 5);
    assert_eq!(resources.swaps, 0);
    assert_eq!(resources.measurements, 1);
    assert!(
        text.contains("cx q[0], q[1];\nz q[1];\ncx q[0], q[1];\n"),
        "{text}"
    );
    assert_eq!(literal_output_axes(&text), [0]);
    let emitted = import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
    for execution in [&program, &emitted] {
        close(probability(execution, &[true]), 1.0);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_export_checks_the_retained_source_interface() {
    use qleisli::edition::Edition;
    use qleisli::frontend::compile::ParsedProgram;
    use qleisli::interchange::native::Kernel;

    let root = common::SourceRoot::new("struct Empty {} pub fn main() -> Empty { Empty {} }");
    let nominal = qleisli::frontend::compile::compile_project(&root.0).unwrap();
    let error = export_openqasm3(&nominal).unwrap_err();
    assert_eq!(error.kind, InteropErrorKind::Unsupported);
    assert!(error.message.contains("result must be Unit or a product"));

    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let selected = ParsedProgram::parse(
        Edition::E2026,
        [(
            "main".into(),
            "pub observe fn keep(u:Unit)->Bit{measure_z(h(init0()))}".into(),
        )]
        .into_iter()
        .collect(),
    )
    .unwrap()
    .instantiate_runtime_with_types(
        "main::keep",
        Default::default(),
        Default::default(),
        Default::default(),
    )
    .unwrap()
    .compile_runtime_with_kernel(&kernel)
    .unwrap();
    let program = selected.program();
    assert!(program.raw().classical_inputs.is_empty());
    assert!(program.raw().quantum_inputs.is_empty());
    let error = export_openqasm3(program).unwrap_err();
    assert_eq!(error.kind, InteropErrorKind::Unsupported);
    assert!(
        error
            .message
            .contains("closed terminal computation required")
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn independent_bell_and_gate_fixtures_are_verified() {
    let bell = import_openqasm3(qleisli::edition::Edition::E2026, BELL).unwrap();
    close(probability(&bell, &[false, false]), 0.5);
    close(probability(&bell, &[true, true]), 0.5);
    assert!(bell.raw().operations.iter().all(|op| matches!(
        op,
        RawOp::Init0 { .. }
            | RawOp::ApplyUnitary { .. }
            | RawOp::Join { .. }
            | RawOp::Split { .. }
            | RawOp::MeasureZ { .. }
            | RawOp::Discard { .. }
    )));
    let gates = import_openqasm3(qleisli::edition::Edition::E2026, GATES).unwrap();
    for program in [&bell, &gates] {
        let canonical = export_openqasm3(program).unwrap();
        assert!(canonical.contains("reset q;"));
        let roundtrip = import_openqasm3(qleisli::edition::Edition::E2026, &canonical).unwrap();
        let before = run_closed(program, SimulationLimits::default()).unwrap();
        let after = run_closed(&roundtrip, SimulationLimits::default()).unwrap();
        for (bits, p) in &before {
            close(after.get(bits).copied().unwrap_or(0.0), *p);
        }
        for (bits, p) in &after {
            close(before.get(bits).copied().unwrap_or(0.0), *p);
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn control_axes_and_classical_order_do_not_follow_measurement_order() {
    let p = import_openqasm3(qleisli::edition::Edition::E2026, &source("qubit[3] q; bit a; bit[2] b; reset q; x q[2]; cx q[2], q[0]; b[1] = measure q[0]; a = measure q[1]; b[0] = measure q[2];")).unwrap();
    close(probability(&p, &[false, true, true]), 1.0);
    assert_eq!(
        export_llq(&p).unwrap(),
        concat!(
            "llq 1\n\ndef circuit : Circuit (Vector Bool 3) := do\n",
            "  let q0 ← qubit\n  let q1 ← qubit\n  let q2 ← qubit\n",
            "  applyGate .x [q2]\n  applyGate .cx [q2, q0]\n",
            "  measureAll #v[q1, q2, q0]\n\n#run circuit\n"
        )
    );
    let exported = export_openqasm3(&p).unwrap();
    assert!(exported.contains("c[0] = measure q[1];\nc[1] = measure q[2];\nc[2] = measure q[0];"));
    let qir = export_qir_base(&p).unwrap();
    assert!(qir.contains("@__quantum__qis__mz__body(ptr inttoptr (i64 1 to ptr), ptr null)"));
    assert!(qir.contains("@__quantum__qis__mz__body(ptr null, ptr inttoptr (i64 2 to ptr))"));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn llq_uses_exact_named_gates_and_control_first_operands() {
    let gates = source(
        "qubit[3] q; reset q;
         h q[0]; x q[1]; y q[2]; z q[0]; s q[1]; sdg q[2]; t q[0]; tdg q[1];
         cx q[2], q[0]; cz q[0], q[1]; swap q[2], q[1]; ccx q[2], q[1], q[0];",
    );
    let program = import_openqasm3(qleisli::edition::Edition::E2026, &gates).unwrap();
    assert_eq!(
        export_llq(&program).unwrap(),
        concat!(
            "llq 1\n\ndef circuit : Circuit (Vector Bool 0) := do\n",
            "  let q0 ← qubit\n  let q1 ← qubit\n  let q2 ← qubit\n",
            "  applyGate .h [q0]\n  applyGate .x [q1]\n",
            "  applyGate .y [q2]\n  applyGate .z [q0]\n",
            "  applyGate .s [q1]\n  applyGate .sdg [q2]\n",
            "  applyGate .t [q0]\n  applyGate .tdg [q1]\n",
            "  applyGate .cx [q2, q0]\n  applyGate .cz [q0, q1]\n",
            "  applyGate .swap [q2, q1]\n  applyGate .ccx [q2, q1, q0]\n",
            "  measureAll #v[]\n\n#run circuit\n"
        )
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn llq_long_circuits_share_allocations_across_ordered_blocks() {
    let input = source(&format!(
        "qubit[3] q; bit c; reset q; {} cx q[2], q[0]; c = measure q[0];",
        "h q[1]; t q[1]; ".repeat(32)
    ));
    let program = import_openqasm3(qleisli::edition::Edition::E2026, &input).unwrap();
    let text = export_llq(&program).unwrap();
    assert_eq!(
        text,
        format!(
            concat!(
                "llq 1\n\nprivate def gates0 (q1 : Qubit) : Circuit Unit := do\n{}\n",
                "private def gates1 (q0 q2 : Qubit) : Circuit Unit := do\n",
                "  applyGate .cx [q2, q0]\n\n",
                "def circuit : Circuit (Vector Bool 1) := do\n",
                "  let q0 ← qubit\n  let q1 ← qubit\n  let q2 ← qubit\n",
                "  gates0 q1\n  gates1 q0 q2\n  measureAll #v[q0]\n\n#run circuit\n"
            ),
            "  applyGate .h [q1]\n  applyGate .t [q1]\n".repeat(32)
        )
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn exact_phase_interference_and_hidden_terminal_results() {
    let cr = import_openqasm3(
        qleisli::edition::Edition::E2026,
        &source("// comment\rqubit q; bit c; reset q; x q; c = measure q;"),
    )
    .unwrap();
    close(probability(&cr, &[true]), 1.0);
    for gates in [
        "h q; z q; h q;",
        "h q; s q; s q; h q;",
        "h q; t q; t q; t q; t q; h q;",
        "y q;",
    ] {
        let p = import_openqasm3(
            qleisli::edition::Edition::E2026,
            &source(&format!("qubit q; bit c; reset q; {gates} c = measure q;")),
        )
        .unwrap();
        close(probability(&p, &[true]), 1.0);
    }
    let p = import_openqasm3(
        qleisli::edition::Edition::E2026,
        &source(
            "qubit[2] q; bit c; reset q; h q[0]; cx q[0], q[1]; measure q[0]; c = measure q[1];",
        ),
    )
    .unwrap();
    close(probability(&p, &[false]), 0.5);
    close(probability(&p, &[true]), 0.5);
    assert!(
        p.raw()
            .operations
            .iter()
            .any(|op| matches!(op, RawOp::Discard { .. }))
    );
    let p = import_openqasm3(qleisli::edition::Edition::E2026, "OPENQASM 3.0;").unwrap();
    close(probability(&p, &[]), 1.0);
    assert_eq!(
        export_llq(&p).unwrap(),
        "llq 1\n\ndef circuit : Circuit (Vector Bool 0) := do\n  measureAll #v[]\n\n#run circuit\n"
    );
    assert!(
        export_qir_base(&p)
            .unwrap()
            .contains("array_record_output(i64 0, ptr @label.0)")
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn invalid_source_is_rejected_with_original_locations() {
    let cases = [
        "qubit q; h q;", // OpenQASM declarations do not initialize qubits.
        "qubit q;",
        "qubit[2] q; reset q[0]; h q[0];",
        "qubit q; reset q; reset q;",
        "qubit q; reset q; x q; reset q;",
        "qubit q; reset q; bit c;",
        "qubit[0] q;",
        "qubit[01] q;",
        "qubit q; qubit q;",
        "qubit h;",
        "qubit rx; reset rx;",
        "qubit U; reset U;",
        "qubit reset;",
        "qubit[1] q; reset q; h q;",
        "qubit q; reset q[0];",
        "qubit[1] q; reset q[1];",
        "qubit[2] q; reset q; cx q[0], q[0];",
        "qubit q; reset q; measure q; x q;",
        "qubit q; reset q; measure q; measure q;",
        "qubit[2] q; bit c; reset q; c = measure q[0]; c = measure q[1];",
        "qubit[2] q; bit[1] c; reset q; c = measure q;",
        "qubit q; bit[1] c; reset q; c = measure q;",
        "qubit q; bit c; reset q;",
        "qubit q; reset q; h missing;",
        "qubit q; reset q; rx(0.1) q;",
        "qubit q; reset q; inv @ h q;",
        "gate h a {}",
        "include \"stdgates.inc\";",
        "/* unterminated",
        "/* outer /* nested */ */",
        "extern magic();",
    ];
    for body in cases {
        let text = source(body);
        let err = import_openqasm3(qleisli::edition::Edition::E2026, &text).expect_err(body);
        let span = err.span.expect(body);
        assert!(span.start <= span.end && span.end <= text.len(), "{body}");
    }
    for text in [
        "",
        "OPENQASM 2.0;",
        "OPENQASM 3.2;",
        "OPENQASM 3 .0;",
        "OPENQASM 3. 0;",
        "OPENQASM 3.0; qubit pi; reset pi;",
        "OPENQASM 3.0;\u{b}qubit q; reset q;",
        "OPENQASM 3.0; include \"../../secret\";",
        "OPENQASM 3.0; qubit q; reset q; h q;",
    ] {
        assert!(
            import_openqasm3(qleisli::edition::Edition::E2026, text).is_err(),
            "{text}"
        );
    }
    let text = source("// 日本語\r\nqubit q; reset q; mystery q;");
    let err = import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap_err();
    assert_eq!(err.span.unwrap().start, text.find("mystery").unwrap());
    // Every truncated prefix must return an error or a complete accepted program,
    // never panic or reinterpret an unfinished declaration as valid ownership.
    for (end, _) in BELL.char_indices() {
        let _ = import_openqasm3(qleisli::edition::Edition::E2026, &BELL[..end]);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn import_limits_are_checked_before_expansion() {
    let err = import_openqasm3(
        qleisli::edition::Edition::E2026,
        &" ".repeat(MAX_OPENQASM_BYTES + 1),
    )
    .unwrap_err();
    assert_eq!(err.kind, InteropErrorKind::Limit);
    for body in [
        "qubit[13] q;",
        "bit[13] c;",
        "qubit[99999999999999999999999999999] q;",
    ] {
        assert_eq!(
            import_openqasm3(qleisli::edition::Edition::E2026, &source(body))
                .unwrap_err()
                .kind,
            InteropErrorKind::Limit
        );
    }
    let prefix = "qubit q; reset q; ";
    let allowed = source(&format!("{prefix}{}measure q;", "h q;".repeat(8)));
    import_openqasm3(qleisli::edition::Edition::E2026, &allowed).unwrap();
    assert_eq!(
        import_openqasm3(
            qleisli::edition::Edition::E2026,
            &source(&format!("{prefix}{}measure q;", "h q;".repeat(4097)))
        )
        .unwrap_err()
        .kind,
        InteropErrorKind::Limit
    );
    assert_eq!(
        import_openqasm3(qleisli::edition::Edition::E2026, &";".repeat(65_537))
            .unwrap_err()
            .kind,
        InteropErrorKind::Limit
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn valid_ir_can_still_be_unrepresentable_in_the_target() {
    let p = import_openqasm3(qleisli::edition::Edition::E2026, BELL).unwrap();
    let mut duplicated = p.raw().clone();
    duplicated
        .classical_outputs
        .push(duplicated.classical_outputs[0]);
    let duplicated = accept(duplicated).unwrap();
    for result in [export_openqasm3(&duplicated), export_llq(&duplicated)] {
        assert_eq!(result.unwrap_err().kind, InteropErrorKind::Unsupported);
    }
    let scalar = raw(
        vec![
            RawOp::Init0 {
                output: TokenId(0),
                wire: WireId(0),
            },
            RawOp::ApplyUnitary {
                input: TokenId(0),
                output: TokenId(1),
                steps: vec![CircuitStep {
                    controls: vec![],
                    action: CircuitAction::Monomial {
                        indices: vec![],
                        permutation: vec![0],
                        phases: vec![1],
                    },
                }],
            },
            RawOp::Discard { input: TokenId(1) },
        ],
        vec![],
    );
    for result in [
        export_openqasm3(&scalar),
        export_qir_base(&scalar),
        export_llq(&scalar),
    ] {
        let err = result.unwrap_err();
        assert_eq!(err.operation, Some(1));
        assert_eq!(err.kind, InteropErrorKind::Unsupported);
    }
    let open = accept(RawProgram {
        quantum_inputs: vec![QuantumPort {
            token: TokenId(0),
            wires: vec![WireId(0)],
            shape: BasisShape::BIT,
        }],
        classical_inputs: vec![],
        operations: vec![],
        quantum_outputs: vec![TokenId(0)],
        classical_outputs: vec![],
        declared_effect: Effect::Unitary,
    })
    .unwrap();
    assert!(export_qir_base(&open).is_err());
    assert!(export_llq(&open).is_err());
    let observed = raw(
        vec![
            RawOp::Init0 {
                output: TokenId(0),
                wire: WireId(0),
            },
            RawOp::MeasureZ {
                input: TokenId(0),
                output: ClassicalId(0),
            },
            RawOp::Init0 {
                output: TokenId(1),
                wire: WireId(1),
            },
            RawOp::Discard { input: TokenId(1) },
        ],
        vec![ClassicalId(0)],
    );
    assert_eq!(export_qir_base(&observed).unwrap_err().operation, Some(2));
    assert_eq!(export_llq(&observed).unwrap_err().operation, Some(2));
    let p =
        qleisli::frontend::compile::compile_project(std::path::Path::new("examples/bell")).unwrap();
    assert_eq!(
        export_llq(&p).unwrap(),
        include_str!("fixtures/interop/bell.llq")
    );
    assert!(export_qir_base(&p).is_err());
    assert!(
        export_openqasm3(&p).is_err(),
        "arbitrary lifts are not silently rewritten"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn qli_frontend_and_qir_profile_contract() {
    let project = common::current_source_project(std::path::Path::new(
        "tests/fixtures/frontend_v030/ordinary-type-cutover/current/interop/terminal",
    ));
    let p = qleisli::frontend::compile::compile_project(&project).unwrap();
    let qasm = export_openqasm3(&p).unwrap();
    close(
        probability(
            &import_openqasm3(qleisli::edition::Edition::E2026, &qasm).unwrap(),
            &[true, true],
        ),
        0.5,
    );
    let qir = export_qir_base(&import_openqasm3(qleisli::edition::Edition::E2026, GATES).unwrap())
        .unwrap();
    for expected in [
        "define i64 @main() #0",
        "\nentry:",
        "\nbody:",
        "\nmeasurements:",
        "\noutput:",
        "\"qir_profiles\"=\"base_profile\"",
        "\"required_num_qubits\"=\"3\"",
        "\"required_num_results\"=\"3\"",
        "ptr writeonly",
        "\"irreversible\"",
        "qleisli.bit-vector.v1",
        "!\"qir_major_version\", i32 2",
        "!\"dynamic_qubit_management\", i1 false",
        "!\"dynamic_result_management\", i1 false",
        "@__quantum__qis__z__body",
        "@__quantum__qis__ccx__body",
        "ret i64 0",
    ] {
        assert!(qir.contains(expected), "{expected}");
    }
    assert!(!qir.contains("result_record_output(ptr null, ptr null)"));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn export_tracks_reordered_owners_and_control_phase() {
    let mut p = raw(
        vec![
            RawOp::Init0 {
                output: TokenId(0),
                wire: WireId(80),
            },
            RawOp::Gate {
                gate: SingleGate::X,
                input: TokenId(0),
                output: TokenId(1),
            },
            RawOp::Init0 {
                output: TokenId(2),
                wire: WireId(2),
            },
            RawOp::Join {
                left: TokenId(2),
                right: TokenId(1),
                output: TokenId(3),
            },
            RawOp::ApplyUnitary {
                input: TokenId(3),
                output: TokenId(4),
                steps: vec![CircuitStep {
                    controls: vec![BitControl {
                        index: 1,
                        when_one: true,
                    }],
                    action: CircuitAction::Monomial {
                        indices: vec![0],
                        permutation: vec![1, 0],
                        phases: vec![0, 0],
                    },
                }],
            },
            RawOp::Split {
                input: TokenId(4),
                left: TokenId(5),
                right: TokenId(6),
                left_bits: 1,
            },
            RawOp::MeasureZ {
                input: TokenId(5),
                output: ClassicalId(20),
            },
            RawOp::MeasureZ {
                input: TokenId(6),
                output: ClassicalId(10),
            },
        ],
        vec![ClassicalId(20), ClassicalId(10)],
    )
    .raw()
    .clone();
    let text = export_openqasm3(&accept(p.clone()).unwrap()).unwrap();
    assert!(text.contains("cx q[0], q[1];"));
    assert!(text.contains("c[0] = measure q[1];"));
    close(
        probability(
            &import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap(),
            &[true, true],
        ),
        1.0,
    );
    if let RawOp::ApplyUnitary { steps, .. } = &mut p.operations[4] {
        steps[0].controls[0].when_one = false;
    }
    let negative = export_openqasm3(&accept(p.clone()).unwrap()).unwrap();
    close(
        probability(
            &import_openqasm3(qleisli::edition::Edition::E2026, &negative).unwrap(),
            &[false, true],
        ),
        1.0,
    );
    assert!(export_qir_base(&accept(p.clone()).unwrap()).is_ok());
    if let RawOp::ApplyUnitary { steps, .. } = &mut p.operations[4] {
        steps[0].controls[0].when_one = true;
        steps[0].action = CircuitAction::Monomial {
            indices: vec![],
            permutation: vec![0],
            phases: vec![1],
        };
    }
    assert!(
        export_openqasm3(&accept(p).unwrap())
            .unwrap()
            .contains("t q[0];")
    );
}

fn allocate_then_discard(width: u32) -> AcceptedProgram {
    let mut operations = (0..width)
        .map(|id| RawOp::Init0 {
            output: TokenId(id),
            wire: WireId(id),
        })
        .collect::<Vec<_>>();
    operations.extend((0..width).map(|id| RawOp::Discard { input: TokenId(id) }));
    raw(operations, vec![])
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn terminal_export_width_limit_is_independent_of_native_raw_width() {
    let supported = allocate_then_discard(12);
    assert!(
        export_openqasm3(&supported)
            .unwrap()
            .contains("qubit[12] q;")
    );
    assert!(
        export_qir_base(&supported)
            .unwrap()
            .contains(r#""required_num_qubits"="12""#)
    );

    let wide = allocate_then_discard(13);
    for decline in [
        export_openqasm3(&wide),
        export_qir_base(&wide),
        export_llq(&wide),
    ] {
        let error = decline.unwrap_err();
        assert_eq!(error.kind, InteropErrorKind::Limit);
        assert!(error.message.contains("at most 12 allocated qubits"));
    }
}

#[test]
#[ignore = "#278: historical 4,097-gate export stress; native acceptance has independent work/time limits and maximum runs await maintainer authorization"]
fn export_has_independent_capacity_checks() {
    let mut ops = vec![RawOp::Init0 {
        output: TokenId(0),
        wire: WireId(0),
    }];
    for id in 0..4097 {
        ops.push(RawOp::Gate {
            gate: SingleGate::H,
            input: TokenId(id),
            output: TokenId(id + 1),
        });
    }
    ops.push(RawOp::Discard {
        input: TokenId(4097),
    });
    assert_eq!(
        export_openqasm3(&raw(ops, vec![])).unwrap_err().kind,
        InteropErrorKind::Limit
    );
    assert_eq!(
        export_qir_base(&allocate_then_discard(13))
            .unwrap_err()
            .kind,
        InteropErrorKind::Limit
    );
}

// These probes consume literal exported gate words, then ask the native encoded
// contract checker for independently specified all-column equations. Native
// re-import is a separate output-validity check, not an export theorem.
fn ordinary_terminal(body: &str, definitions: &str, result: &str) -> AcceptedProgram {
    let text = format!(
        "use std::state::init0;
         use std::gate::t;
\x20\x20\x20\x20\x20\x20\x20\x20\x20
         unitary fn phase_body(q:Q<Bit>)->Q<Bit>{{t(q)}}
         unitary fn wrapper(q:Q<Bit>)->Q<Bit>{{apply_contract(phase_body,phase_body,q)}}
         unitary fn unchanged(q:Q<Bit>)->Q<Bit>{{q}}
         {definitions}
         pub observe fn main()->{result}{{{body}}}"
    );
    qleisli::frontend::compile::compile_project(&common::SourceRoot::new(&text).0).unwrap()
}

fn has_contract(program: &AcceptedProgram) -> bool {
    program.raw().operations.iter().any(|op| match op {
        RawOp::ApplyUnitary { steps, .. } => steps
            .iter()
            .any(|step| matches!(step.action, CircuitAction::Contract { .. })),
        _ => false,
    })
}

fn literal_target(text: &str) -> (usize, Vec<CircuitStep>) {
    let mut width = None;
    let mut steps = vec![];
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("qubit[") {
            width = Some(rest.strip_suffix("] q;").unwrap().parse::<usize>().unwrap());
            continue;
        }
        if line.is_empty()
            || line == "OPENQASM 3.0;"
            || line == "include \"stdgates.inc\";"
            || line == "reset q;"
            || line.starts_with("bit[")
            || line.starts_with("c[")
        {
            continue;
        }
        let (gate, operands) = line.strip_suffix(';').unwrap().split_once(' ').unwrap();
        let axes: Vec<usize> = operands
            .split(", ")
            .map(|arg| {
                arg.strip_prefix("q[")
                    .unwrap()
                    .strip_suffix(']')
                    .unwrap()
                    .parse()
                    .unwrap()
            })
            .collect();
        let (controls, action) = match gate {
            "h" => {
                assert_eq!(axes.len(), 1);
                (vec![], CircuitAction::Hadamard { target: axes[0] })
            }
            "x" | "cx" | "ccx" => {
                let arity = match gate {
                    "x" => 1,
                    "cx" => 2,
                    _ => 3,
                };
                assert_eq!(axes.len(), arity);
                (
                    axes[..arity - 1]
                        .iter()
                        .map(|&index| BitControl {
                            index,
                            when_one: true,
                        })
                        .collect(),
                    CircuitAction::Monomial {
                        indices: vec![axes[arity - 1]],
                        permutation: vec![1, 0],
                        phases: vec![0, 0],
                    },
                )
            }
            "t" | "tdg" | "s" | "sdg" | "z" => {
                assert_eq!(axes.len(), 1);
                let exponent = match gate {
                    "t" => 1,
                    "tdg" => 7,
                    "s" => 2,
                    "sdg" => 6,
                    _ => 4,
                };
                (
                    vec![],
                    CircuitAction::Monomial {
                        indices: axes,
                        permutation: vec![0, 1],
                        phases: vec![0, exponent],
                    },
                )
            }
            _ => panic!("unexpected target gate in bounded exact probe: {line}"),
        };
        steps.push(CircuitStep { controls, action });
    }
    let width = width.expect("physical target declaration");
    assert!(width <= 4, "only small target experiments");
    (width, steps)
}

fn exact_target(text: &str, logical_phases: &[u8]) -> Result<(), qleisli::contract::ContractError> {
    exact_target_matrix(text, exact_diagonal(logical_phases)?)
}

fn exact_diagonal(
    logical_phases: &[u8],
) -> Result<qleisli::contract::exact::Matrix, qleisli::contract::exact::ExactError> {
    use qleisli::contract::exact::{Exact, Matrix};
    let logical_dim = logical_phases.len();
    Matrix::new(
        logical_dim,
        logical_dim,
        (0..logical_dim * logical_dim)
            .map(|i| {
                if i / logical_dim == i % logical_dim {
                    Exact::phase(i32::from(logical_phases[i / logical_dim]))
                } else {
                    Exact::zero()
                }
            })
            .collect(),
    )
}

fn exact_target_matrix(
    text: &str,
    meaning: qleisli::contract::exact::Matrix,
) -> Result<(), qleisli::contract::ContractError> {
    exact_target_matrix_with_output_axes(text, meaning, None)
}

fn literal_output_axes(text: &str) -> Vec<usize> {
    let mut axes = vec![];
    for line in text.lines() {
        if let Some(output) = line.strip_prefix("c[") {
            let (index, wire) = output.split_once("] = measure q[").unwrap();
            assert_eq!(index.parse::<usize>().unwrap(), axes.len());
            axes.push(wire.strip_suffix("];").unwrap().parse().unwrap());
        }
    }
    axes
}

// The actual literal readout supplies the output encoding, separately from
// the independently requested logical operator. No producer wire map is used.
fn exact_routed_target_matrix(
    text: &str,
    meaning: qleisli::contract::exact::Matrix,
) -> Result<(), qleisli::contract::ContractError> {
    exact_target_matrix_with_output_axes(text, meaning, Some(&literal_output_axes(text)))
}

fn exact_target_matrix_with_output_axes(
    text: &str,
    meaning: qleisli::contract::exact::Matrix,
    output_axes: Option<&[usize]>,
) -> Result<(), qleisli::contract::ContractError> {
    use qleisli::contract::exact::{Budget, Exact, Matrix};
    use qleisli::contract::{
        BasisType, CheckedContract, Circuit, Contract, DEFAULT_EXACT_WORK, Encoding,
    };
    let (width, steps) = literal_target(text);
    let logical_dim = meaning.cols();
    assert!(logical_dim.is_power_of_two());
    assert_eq!(meaning.rows(), logical_dim);
    let logical = BasisType::Bits(logical_dim.trailing_zeros());
    let physical = BasisType::Bits(u32::try_from(width).unwrap());
    let mut budget = Budget::new(DEFAULT_EXACT_WORK);
    let embedding = Matrix::new(
        1 << width,
        logical_dim,
        (0..(1 << width) * logical_dim)
            .map(|i| {
                if i / logical_dim == i % logical_dim {
                    Exact::one()
                } else {
                    Exact::zero()
                }
            })
            .collect(),
    )?;
    let encoding = Encoding::new(logical.clone(), physical.clone(), embedding, &mut budget)?;
    let output_encoding = if let Some(axes) = output_axes {
        assert_eq!(logical_dim, 1 << width, "this probe has no workspace");
        let mut ordered = axes.to_vec();
        ordered.sort_unstable();
        assert_eq!(ordered, (0..width).collect::<Vec<_>>());
        let output = Matrix::new(
            logical_dim,
            logical_dim,
            (0..logical_dim * logical_dim)
                .map(|entry| {
                    let column = entry % logical_dim;
                    let physical_row = axes.iter().enumerate().fold(0, |bits, (logical, &axis)| {
                        bits | (((column >> logical) & 1) << axis)
                    });
                    if entry / logical_dim == physical_row {
                        Exact::one()
                    } else {
                        Exact::zero()
                    }
                })
                .collect(),
        )?;
        Encoding::new(logical, physical.clone(), output, &mut budget)?
    } else {
        encoding.clone()
    };
    let contract = Contract::new(encoding, output_encoding, meaning, &mut budget)?;
    CheckedContract::check(
        qleisli::edition::Edition::E2026,
        Circuit::new(physical, steps)?,
        contract,
        &mut budget,
    )
    .map(|_| ())
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn ordinary_contract_export_preserves_t_phase_and_nested_adjoint() {
    for (operation, exponent, literal, qis, retains_contract) in [
        ("t", 1, "t", "t__body", false),
        ("wrapper", 1, "t", "t__body", true),
        ("adjoint(wrapper)", 7, "tdg", "t__adj", true),
        ("adjoint(adjoint(wrapper))", 1, "t", "t__body", true),
    ] {
        let program = ordinary_terminal(&format!("measure_z({operation}(init0()))"), "", "Bit");
        assert_eq!(
            has_contract(&program),
            retains_contract,
            "contract representation for {operation}"
        );
        let text = export_openqasm3(&program).unwrap();
        assert_eq!(literal_target(&text).1.len(), 1, "{text}");
        assert!(text.contains(&format!("{literal} q[0];")), "{text}");
        assert!(
            export_qir_base(&program)
                .unwrap()
                .contains(&format!("call void @__quantum__qis__{qis}("))
        );
        import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
        exact_target(&text, &[0, exponent]).unwrap();
        assert!(exact_target(&text, &[0, 0]).is_err());
        assert!(
            exact_target(&text, &[exponent, exponent]).is_err(),
            "global phase is not T"
        );
        assert!(
            exact_target(&text, &[0, (8 - exponent) % 8]).is_err(),
            "inverse direction"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn ordinary_contract_export_keeps_reference_axes_and_reordered_owners() {
    let program = ordinary_terminal(
        "let a=init0();let b=init0();let q=join(b,a);let(b,a)=split(q);let b=wrapper(b);(measure_z(a),measure_z(b))",
        "",
        "(Bit,Bit)",
    );
    let text = export_openqasm3(&program).unwrap();
    assert!(has_contract(&program));
    assert!(text.contains("t q[1];"), "{text}");
    import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
    exact_target(&text, &[0, 0, 1, 1]).unwrap();
    assert!(exact_target(&text.replace("t q[1];", "t q[0];"), &[0, 0, 1, 1]).is_err());

    let program = ordinary_terminal(
        "let a=init0();let b=init0();let c=init0();let q=apply_contract(on_last,on_last,join(b,join(c,a)));let(b,q)=split(q);let(c,a)=split(q);(measure_z(a),(measure_z(b),measure_z(c)))",
        "unitary fn on_last(q:Q<(Bit,(Bit,Bit))>)->Q<(Bit,(Bit,Bit))>{let(a,q)=split(q);let(b,c)=split(q);join(a,join(b,wrapper(c)))}",
        "(Bit,(Bit,Bit))",
    );
    let text = export_openqasm3(&program).unwrap();
    assert!(has_contract(&program));
    assert!(text.contains("t q[0];"), "{text}");
    import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
    exact_target(&text, &[0, 1, 0, 1, 0, 1, 0, 1]).unwrap();
    assert!(
        exact_target(
            &text.replace("t q[0];", "t q[2];"),
            &[0, 1, 0, 1, 0, 1, 0, 1]
        )
        .is_err()
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn controlled_ordinary_contract_export_returns_scratch_exactly() {
    for (arms, expected) in [
        ("0=>unchanged,1=>wrapper", [0, 0, 0, 1]),
        ("0=>wrapper,1=>unchanged", [0, 0, 1, 0]),
    ] {
        let program = ordinary_terminal(
            &format!("let(a,b)=qif(init0(),init0()){{{arms}}};(measure_z(a),measure_z(b))"),
            "",
            "(Bit,Bit)",
        );
        let text = export_openqasm3(&program).unwrap();
        assert!(has_contract(&program));
        assert_eq!(literal_target(&text).0, 3, "one clean synthesis qubit");
        import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
        exact_target(&text, &expected).unwrap();
        assert!(exact_target(&text.replace("t q[2];\n", ""), &expected).is_err());
        let uncompute = text
            .lines()
            .rev()
            .find(|line| line.starts_with("ccx "))
            .unwrap();
        let last = text.rfind(uncompute).unwrap();
        let mut missing_uncompute = text.clone();
        missing_uncompute.replace_range(last..last + uncompute.len() + 1, "");
        assert!(
            exact_target(&missing_uncompute, &expected).is_err(),
            "scratch must return to zero for every input"
        );
        if arms.starts_with("0=>wrapper") {
            assert!(
                exact_target(&text.replace("x q[0];\n", ""), &expected).is_err(),
                "control polarity"
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn legacy_conditional_phase_words_and_monomials_realize_the_same_operator() {
    use qleisli::contract::exact::Budget;
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK};
    use qleisli::edition::Edition;
    use qleisli::interchange::finite_leaf::{UnitaryBoundary, check_unitary};
    use qleisli::interchange::native::{Kernel, Proposal};
    use qleisli::interchange::{RootInterface, Version};

    let ty = BasisType::Pair(Box::new(BasisType::Bit), Box::new(BasisType::Bit));
    let port = |id| QuantumPort {
        token: TokenId(id),
        wires: vec![WireId(0), WireId(1)],
        shape: BasisShape { bits: 2 },
    };
    let boundary = UnitaryBoundary::new(ty.clone(), port(0), port(5)).unwrap();
    let interface = RootInterface {
        input: ty.clone(),
        output: ty,
    };
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let t_word = |residue| {
        vec![
            UnitaryStep::Gate {
                gate: SingleGate::T,
                target_index: 0,
            };
            usize::from(residue)
        ]
    };
    for zero_phase in 0..8u8 {
        let one_phase = (zero_phase + 3) % 8;
        let legacy = vec![
            RawOp::Split {
                input: TokenId(0),
                left: TokenId(1),
                right: TokenId(2),
                left_bits: 1,
            },
            RawOp::QuantumIf {
                control: TokenId(1),
                target: TokenId(2),
                control_out: TokenId(3),
                target_out: TokenId(4),
                zero_ops: t_word(zero_phase),
                one_ops: t_word(one_phase),
            },
            RawOp::Join {
                left: TokenId(3),
                right: TokenId(4),
                output: TokenId(5),
            },
        ];
        let phases = [(false, zero_phase), (true, one_phase)];
        let monomial = vec![RawOp::ApplyUnitary {
            input: TokenId(0),
            output: TokenId(5),
            steps: phases
                .into_iter()
                .map(|(when_one, residue)| CircuitStep {
                    controls: vec![BitControl { index: 0, when_one }],
                    action: CircuitAction::Monomial {
                        indices: vec![1],
                        permutation: vec![0, 1],
                        phases: vec![0, residue],
                    },
                })
                .collect(),
        }];
        let required = exact_diagonal(&[0, 0, zero_phase, one_phase]).unwrap();
        for (encoding, operations) in [("T word", legacy), ("monomial", monomial)] {
            let raw = RawProgram {
                quantum_inputs: vec![port(0)],
                classical_inputs: vec![],
                operations,
                quantum_outputs: vec![TokenId(5)],
                classical_outputs: vec![],
                declared_effect: Effect::Unitary,
            };
            let legacy_profile = kernel.check_raw(&raw, None, Version::V1, None).unwrap();
            let proposal = Proposal::from_raw(&raw, Some(&interface), Version::V2, None).unwrap();
            let checked = check_unitary(
                Edition::E2026,
                proposal.artifact(),
                &boundary,
                &required,
                &mut Budget::new(DEFAULT_EXACT_WORK),
            )
            .unwrap_or_else(|error| panic!("{encoding} phases {phases:?}: {error}"));
            assert_eq!(legacy_profile.program().raw(), checked.program().raw());
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn conditional_phase_and_adjoint_export_with_a_reference_axis() {
    let program = ordinary_terminal(
        "let a=init0();let b=init0();let r=init0();
         let(a,b)=qif(a,b){0=>wrapper,1=>inverse};
         (measure_z(a),(measure_z(b),measure_z(r)))",
        "unitary fn inverse(q:Q<Bit>)->Q<Bit>{adjoint(wrapper)(q)}",
        "(Bit,(Bit,Bit))",
    );
    assert!(has_contract(&program));
    let text = export_openqasm3(&program).unwrap();
    exact_target(&text, &[0, 0, 1, 7, 0, 0, 1, 7]).unwrap();
    assert!(exact_target(&text, &[0, 0, 7, 1, 0, 0, 7, 1]).is_err());
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn adjacent_contract_phases_merge_before_assigning_workspace() {
    let program = ordinary_terminal(
        "let(a,b)=qif(init0(),init0()){0=>unchanged,1=>twice};(measure_z(a),measure_z(b))",
        "unitary fn twice(q:Q<Bit>)->Q<Bit>{wrapper(wrapper(q))}",
        "(Bit,Bit)",
    );
    assert!(has_contract(&program));
    let text = export_openqasm3(&program).unwrap();
    assert_eq!(
        literal_target(&text).0,
        2,
        "adjacent even phase needs no synthesis qubit: {text}"
    );
    import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
    exact_target(&text, &[0, 0, 0, 2]).unwrap();
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn uncontrolled_unit_contract_phase_is_not_erased_by_export() {
    let program = ordinary_terminal(
        "let u=apply_contract(scalar,scalar,unit(()));finish(u);()",
        "unitary fn scalar(u:Q<Unit>)->Q<Unit>{global_phase_eighth(u)}",
        "Unit",
    );
    assert!(has_contract(&program));
    use qleisli::contract::exact::{Budget, Exact, Matrix};
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK};
    use qleisli::interchange::finite_leaf::{UnitaryBoundary, check_unitary};
    use qleisli::interchange::native::Proposal;
    use qleisli::interchange::{RootInterface, Version};
    let implementation = program
        .raw()
        .operations
        .iter()
        .find_map(|op| {
            let RawOp::ApplyUnitary { steps, .. } = op else {
                return None;
            };
            steps.iter().find_map(|step| match &step.action {
                CircuitAction::Contract { evidence, .. } => Some(evidence.implementation()),
                _ => None,
            })
        })
        .unwrap();
    let boundary = UnitaryBoundary::new(
        BasisType::Unit,
        implementation.quantum_inputs[0].clone(),
        QuantumPort {
            token: implementation.quantum_outputs[0],
            wires: vec![],
            shape: BasisShape { bits: 0 },
        },
    )
    .unwrap();
    let interface = RootInterface {
        input: BasisType::Unit,
        output: BasisType::Unit,
    };
    let proposal = Proposal::from_raw(implementation, Some(&interface), Version::V2, None).unwrap();
    for (phase, accepted) in [(1, true), (0, false)] {
        let matrix = Matrix::new(1, 1, vec![Exact::phase(phase)]).unwrap();
        assert_eq!(
            check_unitary(
                qleisli::edition::Edition::E2026,
                proposal.artifact(),
                &boundary,
                &matrix,
                &mut Budget::new(DEFAULT_EXACT_WORK)
            )
            .is_ok(),
            accepted
        );
    }
    for result in [export_openqasm3(&program), export_qir_base(&program)] {
        let error = result.unwrap_err();
        assert_eq!(error.kind, InteropErrorKind::Unsupported);
        assert!(
            error.message.contains("uncontrolled scalar phase"),
            "{error}"
        );
        assert!(error.operation.is_some());
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn ordinary_contract_adjoint_reverses_noncommuting_body_order() {
    use qleisli::contract::exact::{Exact, Matrix};
    let program = ordinary_terminal(
        "measure_z(adjoint(mixed)(init0()))",
        "unitary fn mixed(q:Q<Bit>)->Q<Bit>{h(wrapper(q))}",
        "Bit",
    );
    assert!(has_contract(&program));
    let text = export_openqasm3(&program).unwrap();
    assert!(text.contains("h q[0];\ntdg q[0];"), "{text}");
    import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
    // (H T)^dagger = T^dagger H, including every complex coefficient.
    let scale = Exact::inv_sqrt2();
    let phase = Exact::phase(7).mul(scale).unwrap();
    let expected = Matrix::new(2, 2, vec![scale, scale, phase, phase.neg().unwrap()]).unwrap();
    exact_target_matrix(&text, expected.clone()).unwrap();
    let wrong_order = text.replace("h q[0];\ntdg q[0];", "tdg q[0];\nh q[0];");
    assert!(exact_target_matrix(&wrong_order, expected).is_err());
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn ordinary_hzh_words_export_existing_x_cx_ccx_with_full_phase() {
    use qleisli::contract::exact::{Exact, Matrix};
    for (width, body, result, literal, qis) in [
        (
            1usize,
            "measure_z(invoke[readable_flip](init0()))",
            "Bit",
            "x q[0];",
            "x__body",
        ),
        (
            2,
            "let(a,b)=cnot(init0(),init0());(measure_z(b),measure_z(a))",
            "(Bit,Bit)",
            "cx q[0], q[1];",
            "cnot__body",
        ),
        (
            3,
            "let((a,b),c)=toffoli(init0(),init0(),init0());((measure_z(c),measure_z(a)),measure_z(b))",
            "((Bit,Bit),Bit)",
            "ccx q[1], q[0], q[2];",
            "ccx__body",
        ),
    ] {
        let program = ordinary_terminal(
            body,
            "use std::gate::{z,cnot,toffoli}; unitary fn readable_flip(q:Q<Bit>)->Q<Bit>{h(z(h(q)))} fn invoke[const U:Op<Bit>](q:Q<Bit>)->Q<Bit> requires Applicable(U){U(q)}",
            result,
        );
        assert!(
            has_contract(&program),
            "actual ordinary function receipts at width {width}"
        );
        let text = export_openqasm3(&program).unwrap();
        assert!(text.contains(literal), "{text}");
        let (physical_width, emitted) = literal_target(&text);
        assert_eq!(physical_width, width, "no synthesis workspace");
        assert_eq!(emitted.len(), 1, "only exact adjacent HZH folds: {text}");
        assert!(
            export_qir_base(&program)
                .unwrap()
                .contains(&format!("call void @__quantum__qis__{qis}("))
        );
        import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
        let dimension = 1usize << width;
        // Independent full-column specification: flip the final physical axis
        // iff all preceding controls are one; no scalar-phase quotient.
        let expected = Matrix::new(
            dimension,
            dimension,
            (0..dimension * dimension)
                .map(|entry| {
                    let row = entry / dimension;
                    let column = entry % dimension;
                    let mask = (1usize << (width - 1)) - 1;
                    let image = if column & mask == mask {
                        column ^ (1 << (width - 1))
                    } else {
                        column
                    };
                    if row == image {
                        Exact::one()
                    } else {
                        Exact::zero()
                    }
                })
                .collect(),
        )
        .unwrap();
        exact_target_matrix(&text, expected.clone()).unwrap();
        assert!(
            exact_target_matrix(&text.replace(literal, ""), expected.clone()).is_err(),
            "the flip is required"
        );
        let wrong_phase = Matrix::new(
            dimension,
            dimension,
            expected
                .entries()
                .iter()
                .map(|entry| {
                    if entry == &Exact::one() {
                        Exact::phase(1)
                    } else {
                        Exact::zero()
                    }
                })
                .collect(),
        )
        .unwrap();
        assert!(
            exact_target_matrix(&text, wrong_phase).is_err(),
            "full scalar phase is retained"
        );
        if width > 1 {
            let wrong_axis = if width == 2 {
                "cx q[1], q[0];"
            } else {
                "ccx q[2], q[0], q[1];"
            };
            assert!(
                exact_target_matrix(&text.replace(literal, wrong_axis), expected).is_err(),
                "target/control axes are distinct obligations"
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn ordinary_swap_and_structural_axes_keep_distinct_export_work_and_readout_order() {
    use qleisli::contract::ContractError;
    use qleisli::contract::exact::{Exact, Matrix};
    let swap_words = ["cx q[0], q[1];", "cx q[1], q[0];", "cx q[0], q[1];"];
    let swap_qir = [
        "call void @__quantum__qis__cnot__body(ptr null, ptr inttoptr (i64 1 to ptr))",
        "call void @__quantum__qis__cnot__body(ptr inttoptr (i64 1 to ptr), ptr null)",
        "call void @__quantum__qis__cnot__body(ptr null, ptr inttoptr (i64 1 to ptr))",
    ];
    let forward_readout = "c[0] = measure q[0];\nc[1] = measure q[1];";
    let reverse_readout = "c[0] = measure q[1];\nc[1] = measure q[0];";
    // Independently fixed little-endian |a,b> -> |b,a>, coefficient +1.
    // All columns are checked, rather than only the clients' zero input.
    let permutation = [0, 2, 1, 3];
    let expected = Matrix::new(
        4,
        4,
        (0..16)
            .map(|entry| {
                if entry / 4 == permutation[entry % 4] {
                    Exact::one()
                } else {
                    Exact::zero()
                }
            })
            .collect(),
    )
    .unwrap();
    for (physical, import, body) in [
        (
            true,
            "use std::gate::swap;",
            "let (a,b) = swap(init0(),init0());",
        ),
        (
            false,
            "use std::structure::permute_axes;",
            "let (a,b) = split(permute_axes(join(init0(),init0())));",
        ),
    ] {
        let source = format!(
            "use std::state::init0;\n{import}\npub observe fn main()->(Bit,Bit){{\n{body}\n(measure_z(a),measure_z(b))\n}}\n"
        );
        let program =
            qleisli::frontend::compile::compile_project(&common::SourceRoot::new(&source).0)
                .unwrap();
        if physical {
            assert!(has_contract(&program));
        }
        let text = export_openqasm3(&program).unwrap();
        let (width, emitted) = literal_target(&text);
        assert_eq!(width, 2, "no synthesis workspace");
        assert_eq!(emitted.len(), if physical { 3 } else { 0 }, "{text}");
        let gate_words: Vec<_> = text
            .lines()
            .filter(|line| line.starts_with("cx "))
            .collect();
        let required_words: &[&str] = if physical { &swap_words } else { &[] };
        assert_eq!(gate_words.as_slice(), required_words, "{text}");
        let (readout, wrong_readout, axes) = if physical {
            (forward_readout, reverse_readout, [0, 1])
        } else {
            (reverse_readout, forward_readout, [1, 0])
        };
        assert!(text.contains(readout), "{text}");
        assert_eq!(literal_output_axes(&text), axes);

        let qir = export_qir_base(&program).unwrap();
        let qis: Vec<_> = qir
            .lines()
            .map(str::trim)
            .filter(|line| line.starts_with("call void @__quantum__qis__"))
            .collect();
        let required_gates: &[&str] = if physical { &swap_qir } else { &[] };
        let required_readout = if physical {
            [
                "call void @__quantum__qis__mz__body(ptr null, ptr null)",
                "call void @__quantum__qis__mz__body(ptr inttoptr (i64 1 to ptr), ptr inttoptr (i64 1 to ptr))",
            ]
        } else {
            [
                "call void @__quantum__qis__mz__body(ptr inttoptr (i64 1 to ptr), ptr null)",
                "call void @__quantum__qis__mz__body(ptr null, ptr inttoptr (i64 1 to ptr))",
            ]
        };
        let required_qis = [required_gates, &required_readout].concat();
        assert_eq!(qis, required_qis, "{qir}");
        import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
        exact_routed_target_matrix(&text, expected.clone()).unwrap();

        // Gate action and output coordinates are independent obligations. The
        // shared equation alone does not certify the distinct source work or
        // authorize an optimizer to exchange these two implementations.
        let wrong_map = text.replace(readout, wrong_readout);
        let wrong_work = if physical {
            text.replace("cx q[1], q[0];\n", "")
        } else {
            text.replace(
                "reset q;\n",
                &format!("reset q;\n{}\n", swap_words.join("\n")),
            )
        };
        let wrong_phase = text.replace("reset q;\n", "reset q;\nz q[0];\n");
        for (fault, changed) in [
            ("readout map", wrong_map),
            ("physical gate work", wrong_work),
            ("relative phase", wrong_phase),
        ] {
            assert_ne!(changed, text, "{fault}");
            // Each mutation is still a valid target program. The independent
            // exact request must reject its altered ordered operator.
            import_openqasm3(qleisli::edition::Edition::E2026, &changed).unwrap();
            assert_eq!(
                exact_routed_target_matrix(&changed, expected.clone()).unwrap_err(),
                ContractError::EquationMismatch,
                "{fault}: {changed}"
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn register_routing_exports_keep_physical_gates_and_structural_order() {
    use qleisli::contract::exact::{Exact, Matrix};
    let register_swap = include_str!(
        "fixtures/authoring_sessions/register-axis-routing-v030/attempt-01/swap_registers.qli"
    );
    for (provider, body, expected_gates, expected_axes, gather) in [
        (
            register_swap,
            "let (a,b) = swap_registers[2](a,b);",
            vec![
                "cx q[0], q[2];",
                "cx q[2], q[0];",
                "cx q[0], q[2];",
                "cx q[1], q[3];",
                "cx q[3], q[1];",
                "cx q[1], q[3];",
            ],
            [0, 1, 2, 3],
            [2, 3, 0, 1],
        ),
        (
            "",
            "let a = transpose_axes[2,0,1](a);",
            vec![],
            [1, 0, 2, 3],
            [1, 0, 2, 3],
        ),
    ] {
        let source = format!(
            "use std::structure::{{empty,consume_empty,transpose_axes}};\n\
             use std::state::init0;\n\
             {provider}\n\
             isometry fn pair()->Q<Bits<2>>{{let a=init0();let b=init0();put_bit[2,0](a,put_bit[1,0](b,empty()))}}\n\
             observe fn main()->(Bit,Bit,Bit,Bit){{\n\
             let a=pair();let b=pair();{body}\n\
             let (a0,a)=take_bit[2,0](a);let (a1,a)=take_bit[1,0](a);\n\
             let (b0,b)=take_bit[2,0](b);let (b1,b)=take_bit[1,0](b);\n\
             consume_empty(a);consume_empty(b);(measure_z(a0),measure_z(a1),measure_z(b0),measure_z(b1))}}"
        );
        let program =
            qleisli::frontend::compile::compile_project(&common::SourceRoot::new(&source).0)
                .unwrap();
        let qasm = export_openqasm3(&program).unwrap();
        assert_eq!(literal_target(&qasm).0, 4);
        assert_eq!(literal_output_axes(&qasm), expected_axes);
        assert_eq!(
            qasm.lines()
                .filter(|line| line.starts_with("cx "))
                .collect::<Vec<_>>(),
            expected_gates
        );
        let qir = export_qir_base(&program).unwrap();
        assert_eq!(
            qir.matches("call void @__quantum__qis__cnot__body(")
                .count(),
            expected_gates.len()
        );
        let expected = Matrix::new(
            16,
            16,
            (0..256)
                .map(|entry| {
                    let input = entry % 16;
                    let output: usize = gather
                        .iter()
                        .enumerate()
                        .map(|(axis, source)| ((input >> source) & 1) << axis)
                        .sum();
                    if entry / 16 == output {
                        Exact::one()
                    } else {
                        Exact::zero()
                    }
                })
                .collect(),
        )
        .unwrap();
        exact_routed_target_matrix(&qasm, expected).unwrap();
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn both_exports_require_the_complete_basis_table_to_be_an_axis_map() {
    let build = |table| {
        raw(
            vec![
                RawOp::Init0 {
                    output: TokenId(0),
                    wire: WireId(0),
                },
                RawOp::Init0 {
                    output: TokenId(1),
                    wire: WireId(1),
                },
                RawOp::Init0 {
                    output: TokenId(2),
                    wire: WireId(2),
                },
                RawOp::Join {
                    left: TokenId(0),
                    right: TokenId(1),
                    output: TokenId(3),
                },
                RawOp::Join {
                    left: TokenId(3),
                    right: TokenId(2),
                    output: TokenId(4),
                },
                RawOp::LiftBasis {
                    input: TokenId(4),
                    output: TokenId(5),
                    output_wires: vec![WireId(0), WireId(1), WireId(2)],
                    table,
                },
                RawOp::Split {
                    input: TokenId(5),
                    left: TokenId(6),
                    right: TokenId(7),
                    left_bits: 1,
                },
                RawOp::Split {
                    input: TokenId(7),
                    left: TokenId(8),
                    right: TokenId(9),
                    left_bits: 1,
                },
                RawOp::MeasureZ {
                    input: TokenId(6),
                    output: ClassicalId(0),
                },
                RawOp::MeasureZ {
                    input: TokenId(8),
                    output: ClassicalId(1),
                },
                RawOp::MeasureZ {
                    input: TokenId(9),
                    output: ClassicalId(2),
                },
            ],
            vec![ClassicalId(0), ClassicalId(1), ClassicalId(2)],
        )
    };
    let ordered = vec![0, 2, 4, 6, 1, 3, 5, 7];
    let valid = build(ordered.clone());
    let qasm = export_openqasm3(&valid).unwrap();
    assert_eq!(literal_output_axes(&qasm), [2, 0, 1]);
    assert!(literal_target(&qasm).1.is_empty());
    let qir = export_qir_base(&valid).unwrap();
    assert_eq!(qir.matches("call void @__quantum__qis__").count(), 3);

    // The corrupted permutation preserves zero and every one-hot image.
    // Its changed multi-bit rows make it a general unitary basis table.
    let mut changed = ordered;
    changed.swap(3, 7);
    let valid_but_not_wiring = build(changed);
    for error in [
        export_openqasm3(&valid_but_not_wiring).unwrap_err(),
        export_qir_base(&valid_but_not_wiring).unwrap_err(),
    ] {
        assert_eq!(error.kind, InteropErrorKind::Unsupported);
        assert_eq!(error.operation, Some(5));
        assert!(error.message.contains("only equal-width axis permutations"));
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn ordinary_inlined_hzh_exports_literal_x_across_pure_raw_steps() {
    use qleisli::contract::exact::{Exact, Matrix};
    let program = ordinary_terminal(
        "measure_z(readable_flip(init0()))",
        "use std::gate::z; unitary fn readable_flip(q:Q<Bit>)->Q<Bit>{h(z(h(q)))}",
        "Bit",
    );
    assert!(
        !has_contract(&program),
        "this ordinary direct call exercises separate original Raw steps"
    );
    let pure: Vec<_> = program
        .raw()
        .operations
        .iter()
        .filter(|op| matches!(op, RawOp::Gate { .. } | RawOp::ApplyUnitary { .. }))
        .collect();
    assert_eq!(pure.len(), 3, "three distinct original Raw operations");
    assert!(matches!(
        pure[0],
        RawOp::Gate {
            gate: SingleGate::H,
            ..
        }
    ));
    assert!(matches!(
        pure[2],
        RawOp::Gate {
            gate: SingleGate::H,
            ..
        }
    ));
    let RawOp::ApplyUnitary { steps, .. } = pure[1] else {
        panic!("original Z action")
    };
    assert_eq!(steps.len(), 1);
    assert!(steps[0].controls.is_empty());
    assert!(
        matches!(&steps[0].action, CircuitAction::Monomial { indices, permutation, phases }
        if indices == &[0] && permutation == &[0,1] && phases == &[0,4])
    );
    let original = program.raw().clone();
    let text = export_openqasm3(&program).unwrap();
    let (width, emitted) = literal_target(&text);
    assert_eq!(width, 1);
    assert_eq!(emitted.len(), 1);
    assert!(text.contains("x q[0];"), "{text}");
    assert!(
        export_qir_base(&program)
            .unwrap()
            .contains("call void @__quantum__qis__x__body(")
    );
    let expected = Matrix::new(
        2,
        2,
        vec![Exact::zero(), Exact::one(), Exact::one(), Exact::zero()],
    )
    .unwrap();
    exact_target_matrix(&text, expected.clone()).unwrap();
    assert!(exact_target_matrix(&text.replace("x q[0];", ""), expected).is_err());
    let wrong_phase = Matrix::new(
        2,
        2,
        vec![
            Exact::zero(),
            Exact::phase(1),
            Exact::phase(1),
            Exact::zero(),
        ],
    )
    .unwrap();
    assert!(exact_target_matrix(&text, wrong_phase).is_err());
    assert_eq!(program.raw(), &original);
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn final_target_window_sees_merged_diagonals_before_terminal_phase_folding() {
    let gate = |gate, input| RawOp::Gate {
        gate,
        input: TokenId(input),
        output: TokenId(input + 1),
    };
    for exponent in [Some(1), Some(2), None] {
        let mut operations = vec![
            RawOp::Init0 {
                output: TokenId(0),
                wire: WireId(0),
            },
            gate(SingleGate::H, 0),
        ];
        let (next, expected) = if let Some(k) = exponent {
            let diagonal = CircuitStep {
                controls: vec![],
                action: CircuitAction::Monomial {
                    indices: vec![0],
                    permutation: vec![0, 1],
                    phases: vec![0, k],
                },
            };
            operations.push(RawOp::ApplyUnitary {
                input: TokenId(1),
                output: TokenId(2),
                steps: vec![diagonal; 4 / usize::from(k)],
            });
            (2, "x q[0];")
        } else {
            operations.extend((1..=4).map(|input| gate(SingleGate::T, input)));
            (5, "h q[0];\nz q[0];\nh q[0];")
        };
        operations.extend([
            gate(SingleGate::H, next),
            RawOp::MeasureZ {
                input: TokenId(next + 1),
                output: ClassicalId(0),
            },
        ]);
        let program = raw(operations, vec![ClassicalId(0)]);
        let text = export_openqasm3(&program).unwrap();
        assert!(
            text.ends_with(&format!("reset q;\n{expected}\nc[0] = measure q[0];\n")),
            "{text}"
        );
        let imported = import_openqasm3(qleisli::edition::Edition::E2026, &text).unwrap();
        close(probability(&imported, &[true]), 1.0);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn final_target_window_does_not_cross_fresh_preparation() {
    for singleton in [false, true] {
        let mut operations = vec![
            RawOp::Init0 {
                output: TokenId(0),
                wire: WireId(0),
            },
            RawOp::Gate {
                gate: SingleGate::H,
                input: TokenId(0),
                output: TokenId(1),
            },
        ];
        if singleton {
            operations.extend([
                RawOp::PackUnit { output: TokenId(2) },
                RawOp::LiftBasis {
                    input: TokenId(2),
                    output: TokenId(3),
                    output_wires: vec![WireId(1)],
                    table: vec![0],
                },
            ]);
        } else {
            operations.push(RawOp::Init0 {
                output: TokenId(3),
                wire: WireId(1),
            });
        }
        operations.extend([
            RawOp::Gate {
                gate: SingleGate::Z,
                input: TokenId(1),
                output: TokenId(4),
            },
            RawOp::Gate {
                gate: SingleGate::H,
                input: TokenId(4),
                output: TokenId(5),
            },
            RawOp::MeasureZ {
                input: TokenId(5),
                output: ClassicalId(0),
            },
            RawOp::MeasureZ {
                input: TokenId(3),
                output: ClassicalId(1),
            },
        ]);
        let program = raw(operations, vec![ClassicalId(0), ClassicalId(1)]);
        let text = export_openqasm3(&program).unwrap();
        assert!(text.contains("h q[0];\nz q[0];\nh q[0];"), "{text}");
        assert!(!text.contains("x q[0];"));
        assert_eq!(literal_target(&text).0, 2);
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn terminal_exports_identify_the_branch_instead_of_its_literal_condition() {
    let root = common::SourceRoot::new(
        "use std::gate::x;
         unitary fn encode(b: Bit, q: Q<Bit>) -> Q<Bit> { if b { x(q) } else { q } }
         observe fn main() -> Bit { measure_z(encode(1,init0())) }",
    );
    let program = qleisli::frontend::compile::compile_project(&root.0).unwrap();
    let ops = &program.raw().operations;
    let branch = ops
        .iter()
        .position(|op| matches!(op, RawOp::ClassicalBranch { .. }))
        .unwrap();
    assert!(
        ops[..branch]
            .iter()
            .any(|op| matches!(op, RawOp::ClassicalConst { .. }))
    );
    for error in [
        export_llq(&program).unwrap_err(),
        export_qir_base(&program).unwrap_err(),
        export_openqasm3(&program).unwrap_err(),
    ] {
        assert_eq!(error.kind, InteropErrorKind::Unsupported);
        assert_eq!(error.operation, Some(branch));
        assert!(error.message.contains("classical branch"), "{error}");
    }
    assert!(program.specialization_origin(branch).is_none());
    for action in ["emit-qasm", "emit-qir"] {
        let report = common::run_cli_report(
            std::process::Command::new(env!("CARGO_BIN_EXE_qleisli"))
                .args(["interop", action])
                .arg(&root.0)
                .arg("--input=qli"),
            1,
        );
        assert!(
            report.contains("classical branch")
                && report.contains(r#""path":"main.qli""#)
                && report.contains(r#""line":2,"column":"#),
            "{report}"
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn terminal_export_distinguishes_feedback_from_classical_readout() {
    for (body, message) in [
        (
            "let a = init0(); let b = measure_z(init0()); measure_z(if b { h(a) } else { a })",
            "classical branch",
        ),
        ("not measure_z(init0())", "classical post-processing"),
        (
            "let b = measure_z(init0()); measure_z(init0())",
            "after terminal observation",
        ),
    ] {
        let root = common::SourceRoot::new(&format!("observe fn main() -> Bit {{ {body} }}"));
        let program = qleisli::frontend::compile::compile_project(&root.0).unwrap();
        let error = export_llq(&program).unwrap_err();
        assert!(error.message.contains(message), "{error}");
        if message == "classical branch" {
            assert!(matches!(
                program.raw().operations[error.operation.unwrap()],
                RawOp::ClassicalBranch { .. }
            ));
        }
    }
}
