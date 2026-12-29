//! Selected-source routing, bounded execution, and independent request separation.
//! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
mod common;

use common::SourceRoot;
#[cfg(unix)]
use qleisli::frontend::compile::ParsedProgram;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture(category: &str, name: &str) -> PathBuf {
    common::current_namespace_fixture(
        &Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/authoring_sessions/mixed-boolean-v030")
            .join(category)
            .join(name)
            .join("main.qli"),
    )
}

fn kernel() -> PathBuf {
    std::fs::canonicalize(
        std::env::var_os("QLEISLI_KERNEL")
            .or_else(|| std::env::var_os("QLEISLI_HIERARCHY_KERNEL"))
            .expect("select the separately built, audited native kernel"),
    )
    .unwrap()
}

fn selected(action: &str, path: &Path, entry: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
    // Leading formatting must dispatch to the same selected-source plan.
    command
        .args(["--format=json", action])
        .arg(format!("--entry={entry}"))
        .arg(format!("--module=main={}", path.display()));
    command
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn documented_std_qrate_command_checks_the_library_sources() {
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .args(["check", "stdlib", "--qrate"])
        .env("QLEISLI_KERNEL", kernel())
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.replace('\\', "/").contains("stdlib/src"), "{report}");
    assert!(
        report.contains("concrete scope: all project roots"),
        "{report}"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_word_limits_report_the_quantum_branch_and_retain_the_failed_site() {
    let eight = include_str!("fixtures/authoring_sessions/command-routes-v035/word8.qli");
    let nine = include_str!("fixtures/authoring_sessions/command-routes-v035/word9.qli");
    let branch = "if flag { x(excl reg[0]); reg } else { reg }";
    let refusal = |text: &str| {
        let root = SourceRoot::new(text);
        let output = selected("run", &root.0.join("main.qli"), "main::main")
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        let json = result(output, "run", false);
        assert!(json.contains(r#""code":"limit""#), "{json}");
        assert!(!json.contains("<source>:0..0"), "{json}");
        json
    };
    for (source, width, limit, original) in [
        (eight, 8, "six physical bits", "19:1"),
        (nine, 9, "exceed eight bits", "4:24"),
    ] {
        let start = source.find(branch).unwrap();
        let end = start + branch.len();
        let diagnostic = refusal(source);
        for needle in [
            format!(
                r#""start":{start},"end":{end},"line":{},"column":5"#,
                width + 8
            ),
            format!("runtime `if` returns Q<Bits<{width}>>"),
            format!("Width checked at main.qli:{original}"),
            limit.into(),
        ] {
            assert!(diagnostic.contains(&needle), "{diagnostic}");
        }
        // The smaller reported reproducer passes a literal flag to the same
        // function. The source if is still a runtime conditional.
        let literal = SourceRoot::new(&source.replace("measure_z(h(init0()))", "1"));
        let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .args(["run", "--entry=main::main"])
            .arg(format!(
                "--module=main={}",
                literal.0.join("main.qli").display()
            ))
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        let text = String::from_utf8(output.stderr).unwrap();
        assert!(
            text.contains(&format!("main.qli:{}:5: limit:", width + 8)),
            "{text}"
        );
        assert!(
            text.contains(limit) && !text.contains("<source>:0..0"),
            "{text}"
        );
    }
    // The uncalled quantum if has the same width. The reachable classical
    // one cannot supply the source position of a quantum word selection.
    let unrelated = nine.replace(branch, "let b = if flag { 1 } else { 0 }; reg")
        + "\nunitary fn unused(q: Q<Bits<9>>, b: Bit) -> Q<Bits<9>> { if b { q } else { q } }\n";
    let diagnostic = refusal(&unrelated);
    assert!(
        diagnostic.contains(r#""line":4,"column":24"#),
        "{diagnostic}"
    );
    assert!(!diagnostic.contains("runtime `if`"), "{diagnostic}");
    let ambiguous = nine.replace(branch, &format!("let reg = {branch}; {branch}"));
    let diagnostic = refusal(&ambiguous);
    assert!(!diagnostic.contains("runtime `if`"), "{diagnostic}");
}

#[cfg(all(unix, not(feature = "packaged-kernel")))]
#[test]
fn incomplete_native_decisions_are_io_for_raw_hierarchy_and_coefficients() {
    use qleisli::edition::Edition;
    use qleisli::interchange::native::{CoefficientParadigm, Kernel};

    let root = SourceRoot::new(include_str!(
        "fixtures/authoring_sessions/selected-frames-v033/attempt-01/turn/main.qli"
    ));
    let checker = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/verification_v030/native-edition-context/request-failure.py");
    // The test checker writes a valid header and request digest, then stops.
    for options in [
        &["--ir-profile=raw"][..],
        &["--ir-profile=hierarchy"],
        &["--ir-profile=hierarchy", "--paradigm=R_infty"],
    ] {
        let output = selected("check", &root.0.join("main.qli"), "main::turn")
            .args(options)
            .arg(format!("--lean-kernel={}", checker.display()))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        let failure = result(output, "check", false);
        assert!(failure.contains(r#""code":"io""#), "{options:?} {failure}");
        assert!(
            failure.contains("truncated or trailing native response"),
            "{failure}"
        );
    }
    let error = Kernel::new(checker, Edition::E2026)
        .check_coefficient(CoefficientParadigm::RInfinity, b"rinfty-sparse-v1\n0\n")
        .err()
        .unwrap();
    assert_eq!(error.code, "io");
    assert!(
        error
            .message
            .contains("truncated or trailing native response")
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_coefficient_refusals_distinguish_a_phase_from_entry_context() {
    let phase = "phase[3, 5](q)";
    let single = format!("pub unitary fn turn(q: Q<Bit>) -> Q<Bit> {{\n    {phase}\n}}\n");
    let multiple = single.replace(phase, &format!("let q = {phase};\n    phase[1, 4](q)"));
    let reduced = single.replace(phase, "phase[4, 5](q)");
    let root = SourceRoot::new(&single);
    let file = root.0.join("main.qli");
    let invoke = |paradigm: &str, json: bool| {
        let mut cli = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        cli.args(["check", "--entry=main::turn", "--ir-profile=hierarchy"])
            .arg(format!("--module=main={}", file.display()))
            .arg(format!("--lean-kernel={}", kernel().display()))
            .arg(format!("--paradigm={paradigm}"));
        if json {
            cli.arg("--format=json");
        }
        cli.output().unwrap()
    };
    let start = single.find(phase).unwrap();
    let end = start + phase.len();
    let refusal = result(invoke("R_3", true), "check", false);
    assert!(
        refusal.contains(r#""code":"coefficient_domain""#),
        "{refusal}"
    );
    assert!(
        refusal.contains(r#""primary":{"module":"main","path":"#),
        "{refusal}"
    );
    assert!(
        refusal.contains(&format!(
            r#""start":{start},"end":{end},"line":2,"column":5"#
        )),
        "{refusal}"
    );
    let text = invoke("R_3", false);
    assert_eq!(text.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&text.stderr).contains("main.qli:2:5: coefficient_domain:"),
        "{text:?}"
    );
    result(invoke("R_infty", true), "check", true);

    root.write("main.qli", &multiple);
    let refusal = result(invoke("R_3", true), "check", false);
    assert!(
        refusal.contains(r#""code":"coefficient_domain""#),
        "{refusal}"
    );
    assert!(refusal.contains(r#""primary":null,"related":[{"message":"selected specialization declared here","location":{"module":"main","path":"#), "{refusal}");
    assert!(
        refusal.contains(&format!(
            r#""start":0,"end":{},"line":1,"column":1}}}}]"#,
            multiple.trim_end().len()
        )),
        "{refusal}"
    );
    let text = invoke("R_3", false);
    assert_eq!(text.status.code(), Some(1));
    assert!(text.stdout.is_empty());
    let stderr = String::from_utf8(text.stderr).unwrap();
    let (error, note) = stderr.split_once('\n').unwrap();
    assert!(error.starts_with("coefficient_domain: "), "{stderr:?}");
    assert_eq!(
        note,
        format!(
            "{}:1:1: note: selected specialization declared here\n",
            file.display()
        )
    );
    result(invoke("R_infty", true), "check", true);

    root.write("main.qli", &reduced);
    for paradigm in ["R_3", "R_infty"] {
        result(invoke(paradigm, true), "check", true);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_rinf_control_uses_wide_keys_for_membership() {
    // The controlled adjoint of the 2^-66 turn conjugates it to the key 2^65 - 1, beyond the
    // word range. R_infty membership computes that step with exact wide keys; R_3 keeps word
    // arithmetic and refuses with limit (#823, D3). At 2^-65 the key still fits a word.
    let source = |exponent: u32| {
        format!(
            "unitary fn phase_gate(q: Q<Bit>) -> Q<Bit> {{\n    phase[1,{exponent}](q)\n}}\n\
             unitary fn turn(q: Q<Bit>) -> Q<Bit> {{ adjoint(phase_gate)(q) }}\n\n\
             pub unitary fn route(q: Q<Bit>) -> Q<Bit> {{\n    turn(ctrl q);\n    q\n}}\n"
        )
    };
    for (exponent, r3) in [(66, "limit"), (65, "coefficient_domain")] {
        let files = SourceRoot::new(&source(exponent));
        let invoke = |paradigm: &str| {
            selected("check", &files.0.join("main.qli"), "main::route")
                .arg("--ir-profile=hierarchy")
                .arg(format!("--paradigm={paradigm}"))
                .arg(format!("--lean-kernel={}", kernel().display()))
                .output()
                .unwrap()
        };
        let report = result(invoke("R_infty"), "check", true);
        assert!(
            report.contains("\"source_control_checked\":true"),
            "{report}"
        );
        assert!(
            report.contains("\"coefficient_paradigm\":\"R_infty\""),
            "{report}"
        );
        let refusal = result(invoke("R_3"), "check", false);
        assert!(refusal.contains(&format!("\"code\":\"{r3}\"")), "{refusal}");
    }
}

#[test]
fn selected_openqasm_target_options_reject_incomplete_or_incompatible_requests() {
    let missing = Path::new("missing-realization-source.qli");
    for (action, args) in [
        (
            "check",
            &["--target-openqasm=missing.qasm", "--max-gates=1"][..],
        ),
        ("check", &["--max-gates=1", "--max-t-gates=0"]),
        (
            "run",
            &[
                "--target-openqasm=missing.qasm",
                "--max-gates=1",
                "--max-t-gates=0",
            ],
        ),
        (
            "check",
            &[
                "--target-openqasm=missing.qasm",
                "--max-gates=1",
                "--max-t-gates=0",
                "--ir-profile=raw",
            ],
        ),
        (
            "check",
            &[
                "--target-openqasm=missing.qasm",
                "--max-gates=1",
                "--max-t-gates=0",
                "--qpe-provider=missing.json",
            ],
        ),
    ] {
        let output = selected(action, missing, "main::turn")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        let report = result(output, action, false);
        assert!(report.contains("\"code\":\"usage\""), "{report}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_openqasm_target_checks_exact_action_and_the_actual_target_costs() {
    let sources = SourceRoot::new(include_str!(
        "fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/phase.qli"
    ));
    let source = sources.0.join("main.qli");
    let target = sources.0.join("implementation.qasm");
    let one = include_bytes!(
        "fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/s.qasm"
    );
    let two = include_bytes!(
        "fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/tt.qasm"
    );
    let shifted = include_bytes!(
        "fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/global-shift.qasm"
    );
    let invoke = |gate_limit, t_limit, paradigm: Option<&str>| {
        let mut command = selected("check", &source, "main::turn");
        command
            .arg(format!("--lean-kernel={}", kernel().display()))
            .arg(format!("--target-openqasm={}", target.display()))
            .arg(format!("--max-gates={gate_limit}"))
            .arg(format!("--max-t-gates={t_limit}"));
        command.env("QLEISLI_VERIFICATION_TRACE", "1");
        if let Some(paradigm) = paradigm {
            command.arg(format!("--paradigm={paradigm}"));
        }
        let mut output = command.output().unwrap();
        let trace = String::from_utf8(std::mem::take(&mut output.stderr)).unwrap();
        assert!(trace.contains("\"route\":\"selected-source\""), "{trace}");
        assert!(
            trace.contains("\"obligation\":\"--hierarchy-openqasm-check\""),
            "{trace}"
        );
        output
    };
    std::fs::write(&target, one).unwrap();
    #[cfg(all(unix, not(feature = "packaged-kernel")))]
    for (case, code) in [
        ("truncated-realization", "io"),
        ("wrong-status", "io"),
        ("refusal", "format"),
    ] {
        let checker = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/verification_v030/native-edition-context/request-failure.py");
        let fixtures = SourceRoot::new("");
        std::os::unix::fs::symlink(kernel(), fixtures.0.join("real-checker")).unwrap();
        let executable = fixtures.0.join(case);
        std::fs::copy(checker, &executable).unwrap();
        let output = selected("check", &source, "main::turn")
            .arg(format!("--lean-kernel={}", executable.display()))
            .arg(format!("--target-openqasm={}", target.display()))
            .args(["--max-gates=1", "--max-t-gates=0"])
            .output()
            .unwrap();
        let report = result(output, "check", false);
        assert!(
            report.contains(&format!("\"code\":\"{code}\"")),
            "{case}: {report}"
        );
    }
    let report = result(invoke(1, 0, None), "check", true);
    for field in [
        "\"coefficient_paradigm\":\"R_infty\"",
        "\"ir_profile\":\"hierarchy\"",
        "\"source_preservation_verified\":false",
        "\"kind\":\"exact-openqasm-gate\"",
        "\"target_profile\":\"openqasm3-canonical-ordered-gate-r8-v1\"",
        "\"target_sha256\":\"sha256:e7b1970b3cc8c5be8ac56c1e38a2655e133065cc587cb64fa545899d1e9e2c3e\"",
        "\"resource_counts\":{\"wires\":1,\"gates\":1,\"t_gates\":0}",
        "\"resource_limits\":{\"gates\":1,\"t_gates\":0}",
    ] {
        assert!(report.contains(field), "{field}: {report}");
    }
    let restricted = result(invoke(1, 0, Some("R_3")), "check", true);
    assert!(
        restricted.contains("\"coefficient_paradigm\":\"R_3\""),
        "{restricted}"
    );

    std::fs::write(&target, two).unwrap();
    let refusal = result(invoke(1, 0, None), "check", false);
    assert!(refusal.contains("\"code\":\"contract\""), "{refusal}");
    let replacement = result(invoke(2, 2, None), "check", true);
    assert!(
        replacement.contains("\"resource_counts\":{\"wires\":1,\"gates\":2,\"t_gates\":2}"),
        "{replacement}"
    );
    assert!(
        replacement
            .contains("sha256:25aa5133559e932bc860aebcffc164da2ad9a26ddfcc3413fa8f7ea07c638005"),
        "{replacement}"
    );

    std::fs::write(&target, shifted).unwrap();
    let refusal = result(invoke(5, 0, None), "check", false);
    assert!(refusal.contains("\"code\":\"contract\""), "{refusal}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_checked_qmatch_arm_compares_the_original_phase() {
    let source = "#![no_implicit_prelude]
        unitary fn keep(q:Q<Bit>)->Q<Bit>{q}
        unitary fn sign(q:Q<Bit>)->Q<Bit>{phase[1,1](q)}
        meaning Sign:Bit=reference(sign);
        pub unitary fn route(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
            qmatch(s,q){0=>keep,1=>checked_op(sign,Sign)}
        }";
    for (text, valid) in [
        (source.to_owned(), true),
        (source.replace("reference(sign)", "reference(keep)"), false),
    ] {
        let files = SourceRoot::new(&text);
        let output = selected("check", &files.0.join("main.qli"), "main::route")
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap();
        let report = result(output, "check", valid);
        if valid {
            assert!(
                report.contains("\"runtime_result_checked\":true"),
                "{report}"
            );
        } else {
            assert!(report.contains("\"code\":\"contract\""), "{report}");
            assert!(report.contains("exact equation"), "{report}");
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_workspace_checks_the_original_restoration_contract() {
    let source = "#![no_implicit_prelude]
        unitary fn dirty_body(q:Q<Bit>,d:Q<Bit>)->(Q<Bit>,Q<Bit>){
            dirty(q,d,h){|a,s|(h(a),s)}
        }
        pub unitary fn entry(q:Q<Bit>,d:Q<Bit>)->(Q<Bit>,Q<Bit>){dirty_body(q,d)}";
    for (text, valid) in [
        (source.to_owned(), true),
        (source.replace("(h(a),s)", "(h(a),phase[1,1](s))"), false),
    ] {
        let files = SourceRoot::new(&text);
        let output = selected("check", &files.0.join("main.qli"), "main::entry")
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap();
        let report = result(output, "check", valid);
        if valid {
            assert!(
                report.contains("\"runtime_result_checked\":true"),
                "{report}"
            );
        } else {
            assert!(
                report.contains("dirty workspace restoration failed"),
                "{report}"
            );
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn project_phase_reports_the_concrete_exponent_and_live_caller() {
    let study = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/phase-instantiation-v033/attempt-01");
    let command = |case: &str, action: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        cmd.current_dir(study.join(case))
            .env("QLEISLI_KERNEL", kernel())
            .args([action, "--format=json"]);
        cmd
    };
    for action in ["check", "run"] {
        let output = command("steps4", action).arg(".").output().unwrap();
        let text = result(output, action, false);
        for expected in [
            r#""code":"unsupported""#,
            r#""primary":{"path":"turns.qli""#,
            r#""line":2,"column":5"#,
            "turns::rk[4] at turns.qli:7:16",
            "turns::cphase[4] at fourier.qli:11:13",
            "--ir-profile=hierarchy --paradigm=R_infty",
            "public unitary entry",
            "--basis=N",
            "#727",
        ] {
            assert!(text.contains(expected), "missing {expected} in {text}");
        }
        assert!(!text.contains("rk[3]"), "{text}");
        assert!(!text.contains("`basis` table"), "{text}");
    }
    let direct = result(
        command("direct", "run").arg(".").output().unwrap(),
        "run",
        false,
    );
    assert!(
        direct.contains("main::twist[4] at main.qli:4:42"),
        "{direct}"
    );
    assert!(!direct.contains("#727"), "{direct}");
    result(
        command("steps3", "run").arg(".").output().unwrap(),
        "run",
        true,
    );

    // Check the entry change recommended by the message on the same sources.
    let hierarchy = |args: &[&str], ok| {
        let output = command("steps4", "run")
            .args([
                "--module=main=main.qli",
                "--module=fourier=fourier.qli",
                "--module=turns=turns.qli",
                "--ir-profile=hierarchy",
                "--paradigm=R_infty",
            ])
            .args(args)
            .output()
            .unwrap();
        result(output, "run", ok)
    };
    let measured = hierarchy(&["--entry=main::main"], false);
    assert!(measured.contains("ctrl source access"), "{measured}");
    let pure = hierarchy(&["--entry=fourier::forward4", "--basis=5"], true);
    assert!(pure.contains(r#""quantum_bits":4"#), "{pure}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[doc = include_str!("fixtures/authoring_sessions/shor21-budgets-v034/README.md")]
fn selected_entry_budgets_each_coherent_table_row() {
    let study = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/shor21-budgets-v034");
    let before = |name: &str| std::fs::read_to_string(study.join(name)).unwrap();
    for (name, limit) in [
        ("two-maps-run.json", "basis evaluation exceeds existing"),
        (
            "shor21-t4-raw-run.json",
            "basis evaluation exceeds existing",
        ),
        ("helpers5-run.json", "exceeds 100000 retained value cells"),
    ] {
        assert!(before(name).contains(limit), "{name}");
    }
    let run = |source: &str, options: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .current_dir(study.join("attempt-01"))
            .env("QLEISLI_KERNEL", kernel())
            .args(["run", "--format=json", "--entry=main::run"])
            .arg(format!("--module=main=selected/{source}.qli"))
            .args(options)
            .output()
            .unwrap()
    };
    let tables = "--module=mod21anf=shor21/mod21anf.qli";
    // 1 * 2 * 2 * 2 and 1 * 2 * 4 are 8 modulo 21, so bit 3 of the word is set.
    // The third source swaps the two low bits of 11111 and reads bit 0.
    for (source, options) in [
        ("one_map_thrice", &[tables][..]),
        ("two_maps", &[tables]),
        ("helpers5", &[]),
    ] {
        let text = result(run(source, options), "run", true);
        distribution(&text, &[(&[true], 1.0)]);
    }

    // Three tables and a four-bit transform stop at no capacity.
    let output = run("shor21_t4", &[tables, "--ir-profile=raw"]);
    let fine = String::from_utf8(output.stdout).unwrap();
    assert!(fine.contains(r#""format":"qleisli.result""#), "{fine}");
    assert!(!fine.contains(r#""code":"limit""#), "{fine}");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn project_phase_guidance_names_the_route_of_a_coherent_table() {
    // #1286. The project holds three five-bit tables and a four-bit transform.
    let root = SourceRoot::new("use shor21_t4::run;\n\nfn main() -> Bits<4> {\n    run()\n}\n");
    root.write(
        "mod21anf.qli",
        include_str!(
            "fixtures/authoring_sessions/shor21-budgets-v034/attempt-01/shor21/mod21anf.qli"
        ),
    );
    root.write(
        "shor21_t4.qli",
        include_str!(
            "fixtures/authoring_sessions/shor21-budgets-v034/attempt-01/selected/shor21_t4.qli"
        ),
    );
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .current_dir(&root.0)
        .env("QLEISLI_KERNEL", kernel())
        .args(["run", "--format=json", "."])
        .output()
        .unwrap();
    let text = result(output, "run", false);
    for expected in [
        r#""code":"unsupported""#,
        "std::transform::qft[4] at shor21_t4.qli:19:17",
        "--ir-profile=hierarchy --paradigm=R_infty",
        "The hierarchy route cannot carry a `basis` table over a register",
        "--ir-profile=raw, which also admits only multiples of one eighth (#1286)",
    ] {
        assert!(text.contains(expected), "missing {expected} in {text}");
    }
}

fn result(output: Output, action: &str, success: bool) -> String {
    assert_eq!(output.status.success(), success, "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(
        text.starts_with("{\"format\":\"qleisli.result\",\"version\":1,"),
        "{text}"
    );
    assert!(
        text.contains(&format!("\"command\":\"{action}\"")),
        "{text}"
    );
    assert!(
        text.contains(if success {
            "\"outcome\":\"ok\""
        } else {
            "\"outcome\":\"error\""
        }),
        "{text}"
    );
    if success {
        assert!(text.contains("\"diagnostics\":[]"), "{text}");
        if action == "check" {
            assert!(text.contains("\"checker_path\":"), "{text}");
            assert!(text.contains("\"checker_identity\":\"unpinned\""), "{text}");
            assert!(
                text.contains("\"source_preservation_verified\":false"),
                "{text}"
            );
            assert!(!text.contains("\"verified\":true"), "{text}");
        }
    } else {
        assert!(text.contains("\"result\":null"), "{text}");
    }
    text
}

fn scope(text: &str, entry: &str, target: &str) {
    for expected in [
        format!("\"entry\":\"{entry}\""),
        format!("\"ir_profile\":\"{target}\""),
        "\"source_check_scope\":\"all-supplied-module-declarations\"".into(),
        "\"native_check_scope\":\"selected-specialization\"".into(),
        "\"source_meaning_verified\":false".into(),
    ] {
        assert!(text.contains(&expected), "missing {expected}: {text}");
    }
    if target == "raw" {
        for expected in [
            "\"scope\":\"native-validity\"",
            "\"request_origin\":\"none\"",
            "\"source_steps_checked\":true",
        ] {
            assert!(text.contains(expected), "{text}");
        }
        assert!(!text.contains("producer-consistency"), "{text}");
    } else {
        assert!(!text.contains("\"source_steps_checked\":true"), "{text}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_explicit_raw_checks_a_retained_zero_width_quantum_owner() {
    for relative in [
        "tests/fixtures/authoring_sessions/quantum-unit-v030/attempt-01/id/main.qli",
        "tests/fixtures/frontend_v030/quantum-unit-source/current/scalar-unit.qli",
        "tests/fixtures/frontend_v030/quantum-unit-source/current/scalar-bit.qli",
    ] {
        let path = common::current_namespace_fixture(
            &Path::new(env!("CARGO_MANIFEST_DIR")).join(relative),
        );
        let output = selected("check", &path, "main::f")
            .arg("--ir-profile=raw")
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap();
        let text = result(output, "check", true);
        scope(&text, "main::f", "raw");
        assert!(
            text.contains(&format!("\"checker_path\":\"{}\"", kernel().display())),
            "{text}"
        );
        assert!(text.contains("\"request_checked\":false"), "{text}");
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_named_qif_samples_preserve_branch_order() {
    let source = include_str!("fixtures/authoring_sessions/command-routes-v035/qif-named.qli");
    let files = SourceRoot::new(source);
    for profile in ["raw", "auto"] {
        let output = selected("sample", &files.0.join("main.qli"), "main::main")
            .args(["--shots=16", "--seed=37"])
            .arg(format!("--ir-profile={profile}"))
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap();
        let text = result(output, "sample", true);
        for field in [
            "\"scope\":\"finite-source-qmatch-context-v5\"",
            "\"runtime_result_checked\":true",
            "\"source_steps_checked\":true",
            "\"source_meaning_verified\":false",
        ] {
            assert!(text.contains(field), "{text}");
        }
        assert_eq!(text.matches("\"bits\":[").count(), 16);
        for row in text.split("\"bits\":[").skip(1) {
            assert!(
                row.starts_with("true,false]") || row.starts_with("false,true]"),
                "{text}"
            );
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qmatch_calls_preserve_interference_and_choose_original_runtime_lowering() {
    let source = "pub unitary fn idle(q:Q<Bit>)->Q<Bit>{q}
        pub unitary fn negative(q:Q<Bit>)->Q<Bit>{
            global_phase_eighth(global_phase_eighth(global_phase_eighth(global_phase_eighth(q))))}
        pub unitary fn choose(s:Q<Bit>,q:Q<Bit>)->(Q<Bit>,Q<Bit>){
            qmatch(s,q){1=>negative,0=>idle}}
        pub observe fn route[const n:Nat]()->(Bit,Bit) requires n>=1 {
            let (s,q)=choose(h(init0()),init0()); (measure_z(h(s)),measure_z(q))}
        // The word qmatch in a comment is not a feature request for this root.
        pub unitary fn unrelated(q:Q<Bit>)->Q<Bit>{q}";
    let files = SourceRoot::new(source);
    for profile in ["raw", "auto"] {
        let mut command = selected("run", &files.0.join("main.qli"), "main::route");
        command
            .arg("--nat=n=1")
            .arg(format!("--ir-profile={profile}"));
        #[cfg(unix)]
        let log = {
            let log = LoggedKernel::new();
            log.attach(&mut command, true);
            log
        };
        #[cfg(not(unix))]
        command.arg(format!("--lean-kernel={}", kernel().display()));
        let text = result(command.output().unwrap(), "run", true);
        distribution(&text, &[(&[true, false], 1.0)]);
        assert!(
            text.contains("\"scope\":\"finite-source-qmatch-context-v5\""),
            "{text}"
        );
        assert!(text.contains("\"source_steps_checked\":true"), "{text}");
        assert!(text.contains("\"source_meaning_verified\":false"), "{text}");
        assert!(text.contains("\"ir_profile\":\"raw\""), "{text}");
        #[cfg(unix)]
        {
            let calls = log.calls();
            assert!(
                calls.iter().any(|mode| mode == "--qirf-contract+R_infty"),
                "{calls:?}"
            );
            assert!(
                calls
                    .iter()
                    .any(|mode| mode == "--qmatch-source-v5-check+R_infty"),
                "{calls:?}"
            );
            assert!(
                calls
                    .iter()
                    .all(|mode| !mode.starts_with("--runtime-root-check")),
                "{calls:?}"
            );
        }
    }
    let text = result(
        selected("run", &files.0.join("main.qli"), "main::route")
            .args(["--nat=n=1", "--ir-profile=raw", "--paradigm=R_3"])
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap(),
        "run",
        true,
    );
    distribution(&text, &[(&[true, false], 1.0)]);
    assert!(text.contains("\"coefficient_paradigm\":\"R_3\""), "{text}");
    let text = result(
        selected("check", &files.0.join("main.qli"), "main::unrelated")
            .arg("--ir-profile=raw")
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap(),
        "check",
        true,
    );
    scope(&text, "main::unrelated", "raw");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn named_runtime_branches_and_computed_scopes_check_the_original_entry() {
    let cases = Path::new("tests/fixtures/authoring_sessions/selected-controls-v033/attempt-01");
    for (case, module, entry, scope) in [
        ("argument", "p", "run", "finite-ordinary-root-v2"),
        ("measured", "m", "run", "finite-ordinary-root-v2"),
        (
            "computed",
            "main",
            "deutsch",
            "finite-source-basis-context-v5",
        ),
    ] {
        for profile in ["auto", "raw"] {
            let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
                .current_dir(cases.join(case))
                .args(["run", "--format=json"])
                .arg(format!("--entry={module}::{entry}"))
                .arg(format!("--module={module}={module}.qli"))
                .arg(format!("--ir-profile={profile}"))
                .arg(format!("--lean-kernel={}", kernel().display()))
                .output()
                .unwrap();
            let text = result(output, "run", true);
            distribution(&text, &[(&[true], 1.0)]);
            assert!(text.contains(&format!("\"scope\":\"{scope}\"")), "{text}");
            assert!(text.contains("\"request_checked\":true"), "{text}");
            assert!(
                text.contains("\"source_preservation_verified\":false"),
                "{text}"
            );
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn named_adjoint_has_the_same_result_with_and_without_an_unused_enum() {
    let source = include_str!(
        "fixtures/authoring_sessions/selected-controls-v033/attempt-01/unused-enum/main.qli"
    );
    let (_, plain) = source.split_once('\n').unwrap();
    for code in [source, plain] {
        let root = SourceRoot::new(code);
        let output = selected("run", &root.0.join("main.qli"), "main::main")
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap();
        distribution(&result(output, "run", true), &[(&[false], 1.0)]);
    }
}

fn distribution(text: &str, expected: &[(&[bool], f64)]) {
    // Parse only the documented compact distribution rows. The numerical oracle
    // below is independent of both lowering paths and of the CLI serializer.
    let body = text.split_once("\"distribution\":[").expect(text).1;
    let mut actual = BTreeMap::new();
    for row in body.split("{\"bits\":[").skip(1) {
        let (bits, rest) = row.split_once("],\"probability\":").expect(text);
        let bits: Vec<bool> = if bits.is_empty() {
            vec![]
        } else {
            bits.split(',')
                .map(|bit| match bit {
                    "false" => false,
                    "true" => true,
                    _ => panic!("invalid distribution bit: {text}"),
                })
                .collect()
        };
        let probability = rest.split_once('}').expect(text).0.parse::<f64>().unwrap();
        assert!(
            actual.insert(bits, probability).is_none(),
            "duplicate outcome: {text}"
        );
    }
    // Ordinary H Z H can leave tiny f64 tails on mathematically zero outcomes.
    // Check every row against the independent distribution, including zeros.
    // This numerical simulation oracle supplies no exact acceptance evidence.
    let width = expected
        .first()
        .expect("nonempty expected distribution")
        .0
        .len();
    for (bits, &probability) in &actual {
        assert_eq!(bits.len(), width, "{text}");
        assert!(probability.is_finite() && probability >= 0.0, "{text}");
        let required = expected
            .iter()
            .find_map(|(wanted, value)| (*wanted == bits.as_slice()).then_some(*value))
            .unwrap_or(0.0);
        assert!((probability - required).abs() < 1e-12, "{bits:?}: {text}");
    }
    assert!((actual.values().sum::<f64>() - 1.0).abs() < 1e-12, "{text}");
    for &(bits, probability) in expected {
        let observed = actual.get(bits).expect(text);
        assert!((observed - probability).abs() < 1e-12, "{bits:?}: {text}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_mixed_sources_keep_independent_distributions_and_scope() {
    let hth_zero = (2.0 + 2.0_f64.sqrt()) / 4.0;
    let hth_one = (2.0 - 2.0_f64.sqrt()) / 4.0;
    type Expected<'a> = &'a [(&'a [bool], f64)];
    let cases: &[(&str, Expected<'_>)] = &[
        ("eager-zero", &[(&[false], 1.0)]),
        ("bell-xor", &[(&[false, false], 0.5), (&[true, false], 0.5)]),
        (
            "pending-argument",
            &[(&[false, true], 0.5), (&[true, false], 0.5)],
        ),
        ("repeated-helper", &[(&[true, true], 1.0)]),
        ("unit-effect", &[(&[true], 1.0)]),
        ("static-fold", &[(&[false], 1.0)]),
        ("exact-phase", &[(&[false], hth_zero), (&[true], hth_one)]),
    ];
    for &(name, expected) in cases {
        for action in ["check", "run"] {
            let output = selected(action, &fixture("attempt-01", name), "main::main")
                .arg(format!("--lean-kernel={}", kernel().display()))
                .output()
                .unwrap();
            let text = result(output, action, true);
            scope(&text, "main::main", "raw");
            if action == "run" {
                distribution(&text, expected);
            }
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_static_fold_and_fresh_sampling_use_the_requested_instance() {
    for n in 0..=2 {
        let output = selected("run", &fixture("attempt-01", "static-fold"), "main::f")
            .arg(format!("--nat=n={n}"))
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap();
        let text = result(output, "run", true);
        scope(&text, "main::f", "raw");
        distribution(&text, &[(&[n == 1], 1.0)]);
    }
    for (name, allowed) in [
        ("repeated-helper", vec!["true,true"]),
        ("pending-argument", vec!["false,true", "true,false"]),
    ] {
        let mut observed = Vec::new();
        for _ in 0..2 {
            let output = selected("sample", &fixture("attempt-01", name), "main::main")
                .args(["--shots=16", "--seed=37", "--ir-profile=raw"])
                .arg(format!("--lean-kernel={}", kernel().display()))
                .output()
                .unwrap();
            let text = result(output, "sample", true);
            scope(&text, "main::main", "raw");
            assert!(text.contains("\"rng\":\"splitmix64-v1\""), "{text}");
            let bits: Vec<_> = text
                .split("\"bits\":[")
                .skip(1)
                .map(|part| part.split_once(']').expect(&text).0)
                .collect();
            assert_eq!(bits.len(), 16, "{text}");
            assert!(bits.iter().all(|bits| allowed.contains(bits)), "{text}");
            observed.push(text);
        }
        assert_eq!(observed[0], observed[1], "seed replay: {name}");
    }
}

#[cfg(all(unix, not(feature = "packaged-kernel")))]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn nested_alternating_phases_share_one_transport_per_run_or_batch() {
    use std::os::unix::fs::{PermissionsExt, symlink};

    // Two alternating phases per iteration, eight iterations per shot.
    let files = SourceRoot::new(
        r#"use std::gate::{s, t};
unitary fn body(q: Q<Bit>) -> Q<Bit> { s(t(q)) }
unitary fn a(q: Q<Bit>) -> Q<Bit> { power(body, 4)(q) }
pub unitary fn b(q: Q<Bit>) -> Q<Bit> { power(a, 2)(q) }
pub observe fn draw() -> Bits<1> {
    prepend_bit[0](measure_z(h(b(h(init0())))), empty_bits())
}
"#,
    );
    let checker = files.0.join("count");
    symlink(kernel(), files.0.join("checker")).unwrap();
    files.write(
        "count",
        r#"#!/bin/sh
dir=${0%/*}
echo "$1" >> "$dir/launches"
if [ "$1" = --verify-request-stream ] && [ -f "$dir/fail-close" ]; then
    if [ -f "$dir/probed" ]; then
        "$dir/checker" "$@"
        exit 1
    fi
    : > "$dir/probed"
fi
exec "$dir/checker" "$@"
"#,
    );
    std::fs::set_permissions(&checker, std::fs::Permissions::from_mode(0o700)).unwrap();

    for (action, entry, args, workers) in [
        ("run", "main::b", &["--basis=1"][..], 1),
        ("sample", "main::draw", &["--shots=3", "--seed=1"], 1),
        // 272 requests cross the 256-frame worker limit.
        ("sample", "main::draw", &["--shots=17", "--seed=1"], 2),
    ] {
        files.write("launches", "");
        let output = selected(action, &files.0.join("main.qli"), entry)
            .args(args)
            .args(["--ir-profile=hierarchy", "--paradigm=R_infty"])
            .arg(format!("--lean-kernel={}", checker.display()))
            .output()
            .unwrap();
        let report = result(output, action, true);
        let launches = std::fs::read_to_string(files.0.join("launches")).unwrap();
        // One program check, one empty stream probe, then bounded workers.
        let expected = format!(
            "--verify-request\n{}",
            "--verify-request-stream\n".repeat(1 + workers)
        );
        assert_eq!(launches, expected, "{report}");
    }

    // Valid phase replies cannot authorize output after a failed close.
    files.write("fail-close", "");
    let output = selected("sample", &files.0.join("main.qli"), "main::draw")
        .args(["--ir-profile=hierarchy", "--shots=3", "--seed=1"])
        .arg(format!("--lean-kernel={}", checker.display()))
        .output()
        .unwrap();
    let report = result(output, "sample", false);
    assert!(report.contains("stream did not close cleanly"), "{report}");
    assert!(!report.contains("outcomes"), "{report}");
}

#[cfg(unix)]
struct LoggedKernel {
    files: SourceRoot,
}

#[cfg(unix)]
impl LoggedKernel {
    fn new() -> Self {
        use std::os::unix::fs::PermissionsExt;
        let files = SourceRoot::new("");
        files.write(
            "native",
            r#"#!/usr/bin/env python3
from pathlib import Path
import struct
import subprocess
import sys
request = sys.stdin.buffer.read()
assert sys.argv[1:] == ["--verify-request"] and request[:4] == b"QLR1"
version_size, mode_size = struct.unpack_from("<2I", request, 8)
start = 16 + version_size
mode = request[start:start + mode_size].decode("ascii")
with Path(__file__).with_name("calls").open("a") as log:
    print(mode, file=log)
kernel = Path(__file__).with_name("forward").read_bytes()
sys.exit(subprocess.run([kernel, *sys.argv[1:]], input=request).returncode if kernel else 97)
"#,
        );
        std::fs::set_permissions(
            files.0.join("native"),
            std::fs::Permissions::from_mode(0o700),
        )
        .unwrap();
        Self { files }
    }

    fn attach(&self, command: &mut Command, forward: bool) {
        let path = self.files.0.join("native");
        let target = if forward { kernel() } else { PathBuf::new() };
        std::fs::write(
            self.files.0.join("forward"),
            target.as_os_str().as_encoded_bytes(),
        )
        .unwrap();
        command
            .arg(format!("--lean-kernel={}", path.display()))
            .env("QLEISLI_KERNEL", &path)
            .env("QLEISLI_HIERARCHY_KERNEL", &path);
    }

    fn calls(&self) -> Vec<String> {
        match std::fs::read_to_string(self.files.0.join("calls")) {
            Ok(text) => text.lines().map(str::to_owned).collect(),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => vec![],
            Err(error) => panic!("cannot read native calls: {error}"),
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
#[cfg(unix)]
fn selected_raw_preflight_rejects_open_arguments_and_unsupported_work_before_native() {
    let unit = Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "tests/fixtures/authoring_sessions/selected-source-cli-v030/attempt-01/unit-parameter/main.qli",
    );
    let bit = SourceRoot::new("pub unitary fn f(b: Bit) -> Bit { b }");
    let quantum = SourceRoot::new("pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q }");
    // Q<Unit> is supported by Raw checking but is still an open runtime
    // argument; its zero wire count does not turn it into a closed entry.
    let quantum_unit = SourceRoot::new("pub unitary fn f(q: Q<Unit>) -> Q<Unit> { q }");
    let returned_quantum =
        SourceRoot::new("use std::state::init0; pub isometry fn f() -> Q<Bit> { init0() }");
    let paths = [
        unit,
        bit.0.join("main.qli"),
        quantum.0.join("main.qli"),
        quantum_unit.0.join("main.qli"),
        returned_quantum.0.join("main.qli"),
    ];
    for path in &paths {
        for action in ["run", "sample"] {
            let log = LoggedKernel::new();
            let mut command = selected(action, path, "main::f");
            command.arg("--ir-profile=raw");
            if action == "sample" {
                command.args(["--shots=1", "--seed=0"]);
            }
            log.attach(&mut command, false);
            let text = result(command.output().unwrap(), action, false);
            assert!(text.contains("\"code\":\"unsupported\""), "{text}");
            assert!(log.calls().is_empty(), "{path:?}: {:?}", log.calls());
        }
    }
    {
        let name = "fine-phase";
        let path = fixture("counterexamples", name);
        let log = LoggedKernel::new();
        let mut command = selected("check", &path, "main::main");
        command.arg("--ir-profile=raw");
        log.attach(&mut command, false);
        let text = result(command.output().unwrap(), "check", false);
        assert!(text.contains("\"code\":\"unsupported\""), "{text}");
        assert!(
            text.contains("\"primary\":{")
                && text.contains("\"module\":\"main\"")
                && text.contains(&format!("\"path\":\"{}\"", path.display())),
            "{text}"
        );
        assert!(
            text.contains("requires an exact integral eighth-turn phase"),
            "{text}"
        );
        assert!(log.calls().is_empty(), "{name}: {:?}", log.calls());
    }
    // Closed providers and ordinary empty Bits now preserve their source call
    // graphs. Both historical counterexample sources remain unchanged.
    for (name, expected) in [("provider", &[true][..]), ("packed-bits", &[][..])] {
        for action in ["check", "run"] {
            let log = LoggedKernel::new();
            let mut command = selected(action, &fixture("counterexamples", name), "main::main");
            command.arg("--ir-profile=raw");
            log.attach(&mut command, true);
            let text = result(command.output().unwrap(), action, true);
            scope(&text, "main::main", "raw");
            assert!(!log.calls().is_empty());
            if action == "run" {
                distribution(&text, &[(expected, 1.0)]);
            }
        }
    }
}

#[test]
#[cfg(unix)]
fn selected_basis_and_request_conflicts_reject_before_native_or_request_reads() {
    for action in ["run", "sample"] {
        let log = LoggedKernel::new();
        let mut command = selected(action, &fixture("attempt-01", "eager-zero"), "main::main");
        command.arg("--basis=0");
        if action == "sample" {
            command.args(["--shots=1", "--seed=0"]);
        }
        log.attach(&mut command, false);
        let text = result(command.output().unwrap(), action, false);
        assert!(text.contains("basis"), "{text}");
        assert!(log.calls().is_empty());
    }
    for option in [
        "--request=absent-request.json",
        "--qpe-provider=absent-provider.json",
    ] {
        let log = LoggedKernel::new();
        let mut command = selected("check", &fixture("attempt-01", "exact-phase"), "main::f");
        command.args(["--ir-profile=raw", option]);
        log.attach(&mut command, false);
        let text = result(command.output().unwrap(), "check", false);
        assert!(text.contains("\"code\":\"usage\""), "{text}");
        assert!(log.calls().is_empty());
    }
}

#[test]
#[cfg(unix)]
fn selected_module_checking_and_binding_errors_cannot_start_native() {
    for (unused, code) in [
        ("unitary fn unused() -> Bit { () }", "type"),
        (
            "unitary fn unused(q: Q<Bit>) -> (Q<Bit>,Q<Bit>) { (q,q) }",
            "ownership",
        ),
    ] {
        let source = format!("pub unitary fn f() -> Bit {{ 1 }}\n{unused}\n");
        let files = SourceRoot::new(&source);
        let log = LoggedKernel::new();
        let mut command = selected("check", &files.0.join("main.qli"), "main::f");
        log.attach(&mut command, false);
        let text = result(command.output().unwrap(), "check", false);
        assert!(text.contains(&format!("\"code\":\"{code}\"")), "{text}");
        assert!(
            text.contains("\"primary\":{\"module\":\"main\"") && text.contains("main.qli"),
            "{text}"
        );
        assert!(log.calls().is_empty(), "unused declaration: {text}");
    }
    let files = SourceRoot::new("pub unitary fn f() -> Bit { 1 }");
    for (case, code) in [
        ("project-and-modules", "usage"),
        ("kernel-alias", "usage"),
        ("unknown-natural", "static"),
        ("malformed-natural", "usage"),
    ] {
        let log = LoggedKernel::new();
        let mut command = selected("check", &files.0.join("main.qli"), "main::f");
        match case {
            "project-and-modules" => {
                command.arg(&files.0);
            }
            "kernel-alias" => {
                command.arg("--kernel=another-kernel");
            }
            "unknown-natural" => {
                command.arg("--nat=bad=1");
            }
            "malformed-natural" => {
                command.arg("--nat=n=bad");
            }
            _ => unreachable!(),
        }
        // Also supplies --lean-kernel, so the alias case really is a duplicate.
        log.attach(&mut command, false);
        let text = result(command.output().unwrap(), "check", false);
        assert!(
            text.contains(&format!("\"code\":\"{code}\"")),
            "{case}: {text}"
        );
        assert!(log.calls().is_empty(), "{case}: {text}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_open_signature_checks_and_proposals_do_not_claim_closed_execution() {
    let files =
        SourceRoot::new("pub unitary fn f(b: Bit, q: Q<Bit>) -> (Bit,Q<Bit>) { (not b,q) }");
    let output = selected("check", &files.0.join("main.qli"), "main::f")
        .arg(format!("--lean-kernel={}", kernel().display()))
        .output()
        .unwrap();
    let text = result(output, "check", true);
    scope(&text, "main::f", "raw");
    let path = files.0.join("untrusted.qirf");
    let output = selected("emit-proposal", &files.0.join("main.qli"), "main::f")
        .arg(format!("--output={}", path.display()))
        .env("QLEISLI_KERNEL", files.0.join("absent-kernel"))
        .env("QLEISLI_HIERARCHY_KERNEL", files.0.join("absent-kernel"))
        .output()
        .unwrap();
    let text = result(output, "emit-proposal", true);
    assert!(text.contains("\"status\":\"untrusted-proposal\""), "{text}");
    assert!(!text.contains("\"source_steps_checked\":true"), "{text}");
    assert!(!text.contains("\"scope\":\"native-validity\""), "{text}");
    assert!(path.is_file());
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn refined_proposals_accept_explicit_and_environment_checker_selection() {
    let source = "#![no_implicit_prelude]
        classical fn same(b:Bit)->Bit{b}
        meaning Id:Bit=permutation_by(same);
        unitary fn identity(q:Q<Bit>)->Q<Bit>{q}
        unitary fn apply[const U:Op<Bit,Id>](q:Q<Bit>)->Q<Bit> requires Applicable(U){U(q)}
        pub unitary fn entry(q:Q<Bit>)->Q<Bit>{apply[checked_op(identity,Id)](q)}";
    let files = SourceRoot::new(source);
    let mut proposals = Vec::new();
    for (index, flag) in [None, Some("--kernel"), Some("--lean-kernel")]
        .iter()
        .enumerate()
    {
        let path = files.0.join(format!("proposal-{index}.json"));
        let mut command = selected("emit-proposal", &files.0.join("main.qli"), "main::entry");
        command.arg(format!("--output={}", path.display()));
        if let Some(flag) = flag {
            command
                .env_remove("QLEISLI_KERNEL")
                .env_remove("QLEISLI_HIERARCHY_KERNEL")
                .arg(format!("{flag}={}", kernel().display()));
        } else {
            command.env("QLEISLI_KERNEL", kernel());
        }
        let text = result(command.output().unwrap(), "emit-proposal", true);
        assert!(text.contains("untrusted-proposal"));
        proposals.push(std::fs::read(path).unwrap());
    }
    assert!(proposals.windows(2).all(|pair| pair[0] == pair[1]));
    files.write(
        "main.qli",
        &source.replace("Q<Bit>{q}", "Q<Bit>{phase[1,1](q)}"),
    );
    let path = files.0.join("rejected.json");
    let output = selected("emit-proposal", &files.0.join("main.qli"), "main::entry")
        .arg(format!("--kernel={}", kernel().display()))
        .arg(format!("--output={}", path.display()))
        .output()
        .unwrap();
    let report = result(output, "emit-proposal", false);
    assert!(report.contains("\"code\":\"contract\""), "{report}");
    assert!(!path.exists());
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
#[cfg(unix)]
fn selected_caller_h_request_rejects_x_once_without_a_raw_retry() {
    // Exact phase-fixed Euler words with the same primitive action sequence:
    // H = omega Sdag H Sdag H Sdag; X = omega Tdag H Z H Tdag.
    // The explicit scalar omega removes the common omega^-1 coefficient.
    let h = "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { global_phase_eighth(phase[3,2](h(phase[3,2](h(phase[3,2](q)))))) }";
    let x = "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { global_phase_eighth(phase[7,3](h(phase[1,1](h(phase[7,3](q)))))) }";
    let request_for = |source: &str| {
        ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), source.into())]),
        )
        .unwrap()
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower()
        .unwrap()
        .comparison_request()
        .to_vec()
    };
    // Fix H independently before creating either CLI candidate. The X request
    // is inspected only to establish the complete lowered transport shell;
    // it never replaces the caller-selected H equation supplied below.
    let h_request = request_for(h);
    let x_request = request_for(x);
    let h_text = std::str::from_utf8(&h_request).unwrap();
    let x_text = std::str::from_utf8(&x_request).unwrap();
    // Compact comparison requests use json::encode's BTreeMap key order.
    // Match complete phase bodies and preserve every other serialized field.
    let sdag = r#"{"j":3,"k":2,"tag":"phase"}"#;
    let tdag = r#"{"j":7,"k":3,"tag":"phase"}"#;
    let z = r#"{"j":1,"k":1,"tag":"phase"}"#;
    let marker = r#"{"j":0,"k":0,"tag":"phase"}"#;
    assert_eq!(h_text.matches(sdag).count(), 3);
    assert_eq!(x_text.matches(tdag).count(), 2);
    assert_eq!(x_text.matches(z).count(), 1);
    assert_eq!(
        h_text.replace(sdag, marker),
        x_text.replace(tdag, marker).replace(z, marker),
        "complete owner/axis/child shell differs before native checking"
    );
    let files = SourceRoot::new(h);
    std::fs::write(files.0.join("h.request.json"), h_request).unwrap();
    for (source, supplied, success) in [(h, true, true), (x, false, true), (x, true, false)] {
        files.write("main.qli", source);
        let log = LoggedKernel::new();
        let mut command = selected("check", &files.0.join("main.qli"), "main::f");
        if supplied {
            command.arg(format!(
                "--request={}",
                files.0.join("h.request.json").display()
            ));
        }
        log.attach(&mut command, true);
        let text = result(command.output().unwrap(), "check", success);
        assert_eq!(log.calls(), ["--hierarchy-coefficient-check"], "{text}");
        if success {
            scope(&text, "main::f", "hierarchy");
            let actual_checker = std::fs::canonicalize(log.files.0.join("native")).unwrap();
            assert!(
                text.contains(&format!(
                    "\"checker_path\":\"{}\"",
                    actual_checker.display()
                )),
                "{text}"
            );
            assert!(text.contains("\"request_checked\":true"), "{text}");
            let expected = if supplied {
                "caller-composition"
            } else {
                "producer-consistency"
            };
            assert!(
                text.contains(&format!("\"scope\":\"{expected}\"")),
                "{text}"
            );
        } else {
            assert!(text.contains("\"code\":\"contract\""), "{text}");
            assert!(text.contains("native checker rejected"), "{text}");
        }
    }
}

fn amplitudes(text: &str, expected: &[[f64; 2]]) {
    let rows = text
        .split_once("\"amplitudes\":[")
        .expect(text)
        .1
        .split_once("]]")
        .expect(text)
        .0;
    let actual: Vec<f64> = rows
        .split(['[', ']', ','])
        .map(str::trim)
        .filter(|part| !part.is_empty())
        .map(|part| part.parse().expect(text))
        .collect();
    let expected: Vec<_> = expected.iter().flatten().copied().collect();
    assert_eq!(actual.len(), expected.len(), "{text}");
    for (a, e) in actual.iter().zip(expected) {
        assert!((a - e).abs() < 1e-12, "{text}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_auto_keeps_hierarchy_fine_phase_and_zero_width_bits_axes() {
    let angle = std::f64::consts::PI / 8.0;
    let files = SourceRoot::new(
        "pub unitary fn f(q: Q<Bits<0>>, a: Q<Bit>) -> (Q<Bit>,Q<Bits<0>>) { (a,q) }",
    );
    for (path, expected) in [
        (
            fixture("counterexamples", "fine-phase"),
            [[0.0, 0.0], [angle.cos(), angle.sin()]],
        ),
        (files.0.join("main.qli"), [[0.0, 0.0], [1.0, 0.0]]),
    ] {
        let output = selected("run", &path, "main::f")
            .arg("--basis=1")
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap();
        let text = result(output, "run", true);
        scope(&text, "main::f", "hierarchy");
        assert!(
            text.contains("\"scope\":\"producer-consistency\""),
            "{text}"
        );
        assert!(text.contains("\"quantum_bits\":1"), "{text}");
        amplitudes(&text, &expected);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
#[cfg(unix)]
fn selected_precision_four_qpe_checks_the_ordinary_composition() {
    let modules = [
        ("measurement", "corpus/sized/measured_qpe/measurement.qli"),
        (
            "initialization",
            "corpus/sized/measured_qpe/initialization.qli",
        ),
        ("readout", "corpus/sized/measured_qpe/readout.qli"),
        (
            "preparation",
            "tests/fixtures/frontend_v030/qfor/current/corpus/sized/qualtran_qpe/preparation.qli",
        ),
        ("evolution", "corpus/sized/qualtran_qpe/evolution.qli"),
    ];
    let estimation = common::current_source_text(
        "tests/fixtures/frontend_v030/qfor/current/corpus/sized/qualtran_qpe/estimation.qli",
    );
    assert_eq!(estimation.matches("fourier[m]").count(), 1);
    let estimation = SourceRoot::new(
        &estimation
            .replace("use fourier::fourier;", "use std::transform::qft;")
            .replace("fourier[m]", "qft[m]"),
    );
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for target in [3, 4] {
        let log = LoggedKernel::new();
        let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        command
            .args([
                "--format=json",
                "check",
                "--entry=measurement::qpe",
                "--ir-profile=hierarchy",
                "--nat=m=4",
                "--operation=U=evolution::evolve",
                "--operation-nat=U.j=1",
                "--operation-nat=U.d=3",
            ])
            .arg(format!("--nat=n={target}"))
            .arg(format!("--operation-nat=U.n={target}"))
            .arg(format!(
                "--module=estimation={}",
                estimation.0.join("main.qli").display()
            ));
        for (name, path) in modules {
            let current = common::current_namespace_fixture(&root.join(path));
            command.arg(format!("--module={name}={}", current.display()));
        }
        log.attach(&mut command, true);
        let report = result(command.output().unwrap(), "check", true);
        assert!(
            report.contains("\"scope\":\"producer-consistency\""),
            "{report}"
        );
        assert!(
            report.contains("\"coefficient_paradigm\":\"R_infty\""),
            "{report}"
        );
        assert_eq!(log.calls(), ["--hierarchy-coefficient-check"], "{report}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
#[cfg(unix)]
fn selected_tiny_qpe_keeps_the_fixed_provider_request_after_candidate_changes() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let module_paths = [
        ("measurement", "corpus/sized/measured_qpe/measurement.qli"),
        (
            "initialization",
            "corpus/sized/measured_qpe/initialization.qli",
        ),
        ("readout", "corpus/sized/measured_qpe/readout.qli"),
        ("estimation", "corpus/sized/qualtran_qpe/estimation.qli"),
        ("preparation", "corpus/sized/qualtran_qpe/preparation.qli"),
        ("fourier", "corpus/sized/qualtran_qft/fourier.qli"),
        ("evolution", "corpus/sized/qualtran_qpe/evolution.qli"),
    ];
    // An explicitly authored closed provider: take the low bit, multiply |1>
    // by omega = exp(i*pi/4), preserve the empty rest owner, then put it back.
    // Existing composition requests also fix the identity/body/rename shell and
    // literal interface labels. Labels 118..122 were inspected in the preserved
    // current n=1,m=1 source proposal; the requested phase and equations below
    // remain independently fixed, never read from either candidate's proposed
    // meanings or generated request.
    let port = |owner: u32, basis: &str, axes: &str| {
        format!("{{\"owner\":{owner},\"basis\":[{basis}],\"axes\":{axes}}}")
    };
    let side = |ports: &[&str]| format!("{{\"quantum\":[{}],\"classical\":[]}}", ports.join(","));
    let input = port(118, r#"{"tag":"bits","width":1}"#, "[0]");
    let bit = port(119, r#"{"tag":"bit"}"#, "[0]");
    let rest = port(120, r#"{"tag":"bits","width":0}"#, "[]");
    let phased = port(121, r#"{"tag":"bit"}"#, "[0]");
    let output = port(122, r#"{"tag":"bits","width":1}"#, "[0]");
    let a = side(&[&input]);
    let b = side(&[&bit]);
    let c = side(&[&rest]);
    let d = side(&[&phased]);
    let e = side(&[&output]);
    let bc = side(&[&bit, &rest]);
    let dc = side(&[&phased, &rest]);
    let header = |before: &str, after: &str| format!("{{\"inputs\":{before},\"outputs\":{after}}}");
    let meaning = |before: &str, after: &str, body: &str| {
        format!(
            "{{\"interface\":{},\"body\":{body}}}",
            header(before, after)
        )
    };
    let rename = r#"{"tag":"rewire","permutation":{"owners":[0],"axes":[0],"classical":[]}}"#;
    let meanings = [
        meaning(
            &a,
            &bc,
            r#"{"tag":"structural","operation":{"tag":"take_bit","width":1,"position":0}}"#,
        ),
        meaning(&b, &b, r#"{"tag":"phase","j":1,"k":3}"#),
        meaning(&b, &d, rename),
        meaning(&b, &d, r#"{"tag":"sequence","children":[1,2]}"#),
        meaning(
            &c,
            &c,
            r#"{"tag":"rewire","permutation":{"owners":[0],"axes":[],"classical":[]}}"#,
        ),
        meaning(&bc, &dc, r#"{"tag":"tensor","left":3,"right":4}"#),
        meaning(
            &dc,
            &e,
            r#"{"tag":"structural","operation":{"tag":"put_bit","width":1,"position":0}}"#,
        ),
        meaning(&a, &e, r#"{"tag":"sequence","children":[0,5,6]}"#),
        meaning(&a, &a, rename),
        meaning(&e, &a, rename),
        meaning(&a, &a, r#"{"tag":"sequence","children":[8,7,9]}"#),
    ];
    let provider = format!(
        "{{\"format\":\"qleisli.hierarchy-request\",\"version\":1,\"profile\":\"qpe-dyadic8-v1\",\"kind\":\"equation\",\"effect\":\"unitary\",\"interface\":{},\"meanings\":[{}],\"entry\":10}}",
        header(&a, &a),
        meanings.join(",")
    );
    // This bounded regression retains its historical Fourier implementation.
    // Translate only its retired parameter header for the current parser.
    let fourier_text = common::current_source_text("corpus/sized/qualtran_qft/fourier.qli");
    let old_header = "fourier[static n: Nat]";
    assert_eq!(fourier_text.matches(old_header).count(), 1);
    let fourier = SourceRoot::new(&fourier_text.replacen(old_header, "fourier[const n: Nat]", 1));
    let files = SourceRoot::new("");
    let requested = files.0.join("fixed-provider.request.json");
    std::fs::write(&requested, provider).unwrap();
    for (action, j, success) in [("check", 1, true), ("run", 1, true), ("check", 2, false)] {
        let log = LoggedKernel::new();
        let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        command
            .args([
                "--format=json",
                action,
                "--entry=measurement::qpe",
                "--nat=n=1",
                "--nat=m=1",
                "--operation=U=evolution::evolve",
                "--operation-nat=U.n=1",
                "--operation-nat=U.d=3",
            ])
            .arg(format!("--operation-nat=U.j={j}"))
            .arg(format!("--qpe-provider={}", requested.display()));
        if action == "run" {
            command.arg("--basis=1");
        }
        for (name, path) in module_paths {
            let current = if name == "fourier" {
                fourier.0.join("main.qli")
            } else {
                common::current_namespace_fixture(&root.join(path))
            };
            command.arg(format!("--module={name}={}", current.display()));
        }
        log.attach(&mut command, true);
        let text = result(command.output().unwrap(), action, success);
        // Named QPE checks the original typed circuit in one native decision.
        assert_eq!(log.calls(), &["--qpe-instrument-pending"], "{text}");
        if success {
            scope(&text, "measurement::qpe", "hierarchy");
            assert!(text.contains("\"scope\":\"named-qpe\""), "{text}");
            assert!(
                text.contains("\"request_origin\":\"caller-provider\""),
                "{text}"
            );
            if action == "run" {
                // From H-control(diag(1,omega))-H on phase |0>, target |1>:
                // each residual target-|1> amplitude is (1 +/- omega)/2.
                // Compare the full complex branches without phase alignment.
                let rows = text
                    .split_once("\"branches\":")
                    .expect(&text)
                    .1
                    .split_once(",\"verification\"")
                    .expect(&text)
                    .0;
                let observed: Vec<f64> = rows
                    .split(['[', ']', ','])
                    .map(str::trim)
                    .filter(|value| !value.is_empty())
                    .map(|value| value.parse().expect(&text))
                    .collect();
                let t = std::f64::consts::FRAC_1_SQRT_2;
                let expected = [
                    0.0,
                    0.0,
                    (1.0 + t) / 2.0,
                    t / 2.0,
                    0.0,
                    0.0,
                    (1.0 - t) / 2.0,
                    -t / 2.0,
                ];
                assert_eq!(observed.len(), expected.len(), "{text}");
                for (actual, expected) in observed.iter().zip(expected) {
                    assert!((actual - expected).abs() < 1e-12, "{text}");
                }
            }
        } else {
            assert!(text.contains("\"code\":\"contract\""), "{text}");
            assert!(text.contains("native checker rejected"), "{text}");
        }
    }
}

#[test]
#[cfg(unix)]
fn retired_sized_prefix_reports_migration_without_source_or_native_work() {
    let logger = LoggedKernel::new();
    let files = SourceRoot::new("not valid source syntax");
    let output_path = files.0.join("must-not-be-emitted.json");
    for action in ["check", "run", "sample", "emit-proposal"] {
        for format_position in [None, Some(0), Some(2)] {
            let mut args = vec!["sized".to_string(), action.to_string()];
            if let Some(position) = format_position {
                args.insert(position, "--format=json".into());
            }
            args.extend([
                "--entry=main::main".into(),
                format!("--module=main={}", files.0.join("main.qli").display()),
                format!("--output={}", output_path.display()),
            ]);
            let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
            command.args(args);
            logger.attach(&mut command, false);
            let output = command.output().unwrap();
            assert_eq!(output.status.code(), Some(2), "{output:?}");
            let message = if format_position.is_some() {
                let text = result(output, "sized", false);
                assert!(text.contains("\"code\":\"usage\""), "{text}");
                text
            } else {
                assert!(output.stdout.is_empty(), "{output:?}");
                String::from_utf8(output.stderr).unwrap()
            };
            assert!(message.contains("sized command was removed"), "{message}");
            assert!(message.contains("--entry=MODULE::FUNCTION"), "{message}");
            assert!(message.contains("qleisli help ecosystem"), "{message}");
            assert!(logger.calls().is_empty());
            assert!(!output_path.exists());
        }
    }
    let help = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("--help")
        .output()
        .unwrap();
    assert!(help.status.success());
    assert!(!String::from_utf8_lossy(&help.stdout).contains("qleisli sized"));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn control_access_recovery_keeps_text_json_categories_and_original_spans() {
    for call in ["h(&q)", "h(&mut q)", "h(&ctrl q)", "h(ctrl q)"] {
        let source = format!("// π\r\npub unitary fn main(q:Q<Bit>)->Q<Bit>{{{call};q}}");
        let files = SourceRoot::new(&source);
        for json in [false, true] {
            let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
            command
                .args(["check", "--entry=main::main", "--ir-profile=raw"])
                .arg(format!(
                    "--module=main={}",
                    files.0.join("main.qli").display()
                ))
                .arg(format!("--lean-kernel={}", kernel().display()));
            if json {
                command.arg("--format=json");
            }
            let output = command.output().unwrap();
            assert!(!output.status.success(), "{output:?}");
            let text = if json {
                result(output, "check", false)
            } else {
                assert!(output.stdout.is_empty(), "{output:?}");
                String::from_utf8(output.stderr).unwrap()
            };
            let (code, start, end) = if call.contains('&') {
                assert!(text.contains("for quantum access"), "{text}");
                assert!(
                    text.contains("do not mechanically replace & with ctrl"),
                    "{text}"
                );
                let at = source.rfind('&').unwrap();
                ("parse", at, at + 1)
            } else {
                assert!(text.contains("not read-only access"), "{text}");
                assert!(text.contains("phase kickback is permitted"), "{text}");
                assert!(
                    text.contains("use excl for arbitrary coherent access"),
                    "{text}"
                );
                let at = source.rfind(call).unwrap();
                ("contract", at, at + call.len())
            };
            assert!(!text.contains("https://github.com"), "{text}");
            if json {
                assert!(text.contains(&format!("\"code\":\"{code}\"")), "{text}");
                assert!(
                    text.contains(&format!("\"start\":{start},\"end\":{end}")),
                    "{text}"
                );
            }
        }
    }
}

#[test]
fn selected_diagnostics_locate_retained_parse_and_name_errors() {
    for (body, marker, code) in [
        ("    let answer = ;", ";", "parse"),
        ("    unresolved", "unresolved", "name"),
    ] {
        let source = format!("pub fn route() -> Bit {{\r\n    // β\r\n{body}\r\n}}");
        let files = SourceRoot::new(&source);
        let path = files.0.join("main.qli");
        let start = source.find(marker).unwrap();
        let end = start + marker.len();
        let column = body.find(marker).unwrap() + 1;

        let output = selected("check", &path, "main::route").output().unwrap();
        let report = result(output, "check", false);
        assert!(
            report.contains(&format!(
                "\"start\":{start},\"end\":{end},\"line\":3,\"column\":{column}"
            )),
            "{report}"
        );

        let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .args(["check", "--entry=main::route"])
            .arg(format!("--module=main={}", path.display()))
            .output()
            .unwrap();
        assert!(!output.status.success());
        let text = String::from_utf8(output.stderr).unwrap();
        assert!(
            text.starts_with(&format!("{}:3:{column}: {code}: ", path.display())),
            "{text}"
        );
    }
}

#[test]
fn selected_manifest_refusal_names_the_manifest_that_was_searched() {
    let files = SourceRoot::new("pub fn route() -> Bit { 0 }");
    for name in ["Qlirgo.toml", "Qargo.toml"] {
        let manifest = files.0.join(name);
        if manifest.exists() {
            std::fs::remove_file(manifest).unwrap();
        }
    }
    let output = selected("check", &files.0.join("main.qli"), "main::route")
        .output()
        .unwrap();
    let report = result(output, "check", false);
    assert!(report.contains("\"module\":\"main\""), "{report}");
    assert!(report.contains("Qlirgo.toml\""), "{report}");
    assert!(report.contains("missing Qlirgo.toml"), "{report}");

    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .args(["check", "--entry=main::route"])
        .arg(format!(
            "--module=main={}",
            files.0.join("main.qli").display()
        ))
        .output()
        .unwrap();
    assert!(!output.status.success());
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.contains("Qlirgo.toml:1:1: project:"), "{text}");
}

#[test]
fn selected_parse_reports_a_misplaced_static_fold_yield() {
    for (body, line) in [
        (
            "        let a = if static i < 1 { yield a } else { a };\n        yield a;",
            3,
        ),
        ("        yield a;\n        let a = a;", 3),
    ] {
        let source = format!(
            "pub unitary fn route(q:Q<Bit>) -> Q<Bit> {{\n    qfor static i in 0..1 carry a = q {{\n{body}\n    }}\n}}"
        );
        let files = SourceRoot::new(&source);
        let output = selected("check", &files.0.join("main.qli"), "main::route")
            .output()
            .unwrap();
        let report = result(output, "check", false);
        let start = source.find("yield").unwrap();
        assert!(
            report.contains("`yield` must be the final statement of a static fold body"),
            "{report}"
        );
        assert!(
            report.contains(&format!(
                "\"start\":{start},\"end\":{},\"line\":{line}",
                start + "yield".len()
            )),
            "{report}"
        );
    }
}

#[test]
fn unsupported_method_receivers_keep_text_json_spans_before_native_dispatch() {
    for ty in ["Bit", "Q<Bit>"] {
        let effect = if ty.contains("Q<") { "unitary " } else { "" };
        let source = format!("// 日本語\r\npub {effect}fn main(q:{ty})->{ty}{{q.h();q}}");
        let files = SourceRoot::new(&source);
        let absent = files.0.join("must-not-start-a-native-checker");
        let start = source.rfind('(').unwrap();
        for json in [false, true] {
            let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
            command
                .args(["check", "--entry=main::main", "--ir-profile=raw"])
                .arg(format!(
                    "--module=main={}",
                    files.0.join("main.qli").display()
                ))
                .arg(format!("--lean-kernel={}", absent.display()));
            if json {
                command.arg("--format=json");
            }
            let output = command.output().unwrap();
            assert!(!output.status.success());
            let text = if json {
                result(output, "check", false)
            } else {
                assert!(output.stdout.is_empty());
                String::from_utf8(output.stderr).unwrap()
            };
            assert!(text.contains("method receiver syntax is unsupported"));
            assert!(text.contains("explicit `excl ...` or `ctrl ...`"));
            assert!(!text.contains("https://github.com"));
            if json {
                assert!(text.contains("\"code\":\"parse\""));
                assert!(text.contains(&format!("\"start\":{start},\"end\":{}", start + 1)));
            } else {
                let path = files.0.join("main.qli");
                let (_, line) = source[..start].rsplit_once('\n').unwrap();
                assert!(text.starts_with(&format!(
                    "{}:2:{}: parse: ",
                    path.display(),
                    line.chars().count() + 1
                )));
            }
        }
    }
}

#[test]
fn unrestricted_capture_keeps_text_json_identity_and_original_location() {
    for (ty, body, code, explanation) in [
        (
            "Q<Unit>",
            "|| q",
            "ownership",
            "cannot capture live quantum ownership",
        ),
        (
            "Bit",
            "|| q",
            "unsupported",
            "runtime closure values are unsupported",
        ),
        (
            "Q<Bit>",
            "|q|q",
            "unsupported",
            "runtime closure values are unsupported",
        ),
    ] {
        let effect = if ty.contains("Q<") { "unitary " } else { "" };
        let source = format!("// 日本語\r\npub {effect}fn main(q:{ty})->{ty}{{let f={body};q}}");
        let files = SourceRoot::new(&source);
        let start = source.find("let f=").unwrap() + "let f=".len();
        let (start, end) = if code == "ownership" {
            (start + 3, start + 4)
        } else {
            (start, start + body.len())
        };
        for json in [false, true] {
            let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
            command
                .args(["check", "--entry=main::main", "--ir-profile=raw"])
                .arg(format!(
                    "--module=main={}",
                    files.0.join("main.qli").display()
                ))
                .arg(format!(
                    "--lean-kernel={}",
                    files.0.join("must-not-start-a-checker").display()
                ));
            if json {
                command.arg("--format=json");
            }
            let output = command.output().unwrap();
            assert!(!output.status.success());
            let text = if json {
                result(output, "check", false)
            } else {
                assert!(output.stdout.is_empty());
                String::from_utf8(output.stderr).unwrap()
            };
            assert!(text.contains(explanation), "{text}");
            assert!(!text.contains("https://github.com"));
            if json {
                assert!(text.contains(&format!("\"code\":\"{code}\"")), "{text}");
                assert!(
                    text.contains(&format!("\"start\":{start},\"end\":{end}")),
                    "{text}"
                );
            }
        }
    }
}

#[test]
fn binding_refusals_precede_native_dispatch_in_text_and_json() {
    for (body, code, marker, length, explanation) in [
        (
            "borrow q;0",
            "parse",
            "borrow q",
            6,
            "Qleisli has no builtin `borrow` resource form",
        ),
        (
            "let q=init0();q=h(q);measure_z(q)",
            "ownership",
            "q=h",
            1,
            "assignment would replace a live quantum owner",
        ),
        (
            "let mut q=init0();measure_z(q)",
            "ownership",
            "mut q",
            3,
            "'mut' does not grant quantum access",
        ),
        (
            "let q=0;q=1;q",
            "unsupported",
            "q=1",
            1,
            "ordinary place assignment is unsupported",
        ),
        (
            "let mut q=0;q",
            "unsupported",
            "mut q",
            3,
            "ordinary mutable bindings are unsupported",
        ),
    ] {
        let source = format!(
            "// 日本語\r\nuse std::state::init0;
            pub observe fn main()->Bit{{{body}}}"
        );
        let files = SourceRoot::new(&source);
        let absent = files.0.join("must-not-start-a-native-checker");
        let start = source.rfind(marker).unwrap();
        for json in [false, true] {
            let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
            command
                .args(["check", "--entry=main::main", "--ir-profile=raw"])
                .arg(format!(
                    "--module=main={}",
                    files.0.join("main.qli").display()
                ))
                .arg(format!("--lean-kernel={}", absent.display()));
            if json {
                command.arg("--format=json");
            }
            let output = command.output().unwrap();
            assert!(!output.status.success(), "{output:?}");
            let text = if json {
                result(output, "check", false)
            } else {
                assert!(output.stdout.is_empty(), "{output:?}");
                String::from_utf8(output.stderr).unwrap()
            };
            assert!(text.contains(explanation), "{text}");
            assert!(!text.contains("https://github.com"), "{text}");
            if json {
                assert!(text.contains(&format!("\"code\":\"{code}\"")), "{text}");
                assert!(
                    text.contains(&format!("\"start\":{start},\"end\":{}", start + length)),
                    "{text}"
                );
            }
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_static_places_route_to_supported_profiles_before_native_acceptance() {
    for call in [
        "x(excl q[1]);",
        "z(ctrl q[1]);",
        "global_phase_eighth(ctrl q[0..0]);",
    ] {
        let files = SourceRoot::new(&format!(
            "use std::gate::x; use std::gate::z;pub unitary fn main(q:Q<Bits<3>>)->Q<Bits<3>>{{{call}q}}"
        ));
        for explicit in [false, true] {
            let mut command = selected("check", &files.0.join("main.qli"), "main::main");
            command.arg(format!("--lean-kernel={}", kernel().display()));
            if explicit {
                command.arg("--ir-profile=raw");
            }
            let text = result(command.output().unwrap(), "check", true);
            let profile = if explicit { "raw" } else { "hierarchy" };
            scope(&text, "main::main", profile);
            assert_eq!(
                text.contains("\"source_control_checked\":true"),
                !explicit && call.contains("ctrl"),
                "{text}"
            );
        }
        let text = result(
            selected("check", &files.0.join("main.qli"), "main::main")
                .arg("--ir-profile=hierarchy")
                .arg(format!("--lean-kernel={}", kernel().display()))
                .output()
                .unwrap(),
            "check",
            true,
        );
        scope(&text, "main::main", "hierarchy");
        assert_eq!(
            text.contains("\"source_control_checked\":true"),
            call.contains("ctrl")
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_hierarchy_checks_the_original_control_roles_on_the_executed_graph() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/hierarchy-ctrl-v030/attempt-01");
    let positive = directory.join("main.qli");
    let negative = directory.join("wrong.qli");

    let mut command = selected("check", &negative, "main::route");
    command.arg("--ir-profile=hierarchy");
    #[cfg(unix)]
    let log = {
        let log = LoggedKernel::new();
        log.attach(&mut command, true);
        log
    };
    #[cfg(not(unix))]
    command.arg(format!("--lean-kernel={}", kernel().display()));
    let text = result(command.output().unwrap(), "check", false);
    assert!(text.contains("\"code\":\"contract\""), "{text}");
    #[cfg(unix)]
    assert_eq!(log.calls(), ["--hierarchy-coefficient-check"]);

    let text = result(
        selected("run", &positive, "main::route")
            .arg("--ir-profile=hierarchy")
            .arg("--basis=2")
            .arg(format!("--lean-kernel={}", kernel().display()))
            .output()
            .unwrap(),
        "run",
        true,
    );
    scope(&text, "main::route", "hierarchy");
    assert!(text.contains("\"source_control_checked\":true"), "{text}");
    amplitudes(&text, &[[0., 0.], [0., 0.], [0., 0.], [1., 0.]]);

    let text = result(
        selected("check", &positive, "main::route")
            .arg("--ir-profile=hierarchy")
            .arg("--lean-kernel=/missing/hierarchy-control-checker")
            .output()
            .unwrap(),
        "check",
        false,
    );
    assert!(text.contains("\"code\":\"io\""), "{text}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_raw_control_checks_without_weakening_emission() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/quantum-access-v030/attempt-04");
    for name in ["entangled", "kickback", "overlap"] {
        let source = common::current_namespace_fixture(&path.join(name).join("main.qli"));
        let mut command = selected("check", &source, "main::main");
        command
            .arg("--ir-profile=raw")
            .arg(format!("--lean-kernel={}", kernel().display()));
        let text = result(command.output().unwrap(), "check", name != "overlap");
        if name != "overlap" {
            scope(&text, "main::main", "raw");
        } else {
            assert!(text.contains("ownership"), "{text}");
        }
    }
    // Emitting a proposal is explicitly checker-free. It cannot hide the
    // original control obligation or acquire acceptance from another action.
    let output = std::env::temp_dir().join(format!(
        "qleisli-control-emission-{}.json",
        std::process::id()
    ));
    let mut command = selected(
        "emit-proposal",
        &common::current_namespace_fixture(&path.join("entangled/main.qli")),
        "main::main",
    );
    command
        .arg("--ir-profile=raw")
        .arg(format!("--output={}", output.display()))
        .env_remove("QLEISLI_KERNEL");
    let text = result(command.output().unwrap(), "emit-proposal", false);
    assert!(text.contains("unsupported"), "{text}");
    assert!(!output.exists());
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_hierarchy_uses_reduced_phase_membership() {
    let checker = format!("--lean-kernel={}", kernel().display());
    for (source, r3) in [
        (
            "pub unitary fn turn(q: Q<Bit>) -> Q<Bit> { phase[1,3](q) }",
            true,
        ),
        (
            "pub unitary fn turn(q: Q<Bit>) -> Q<Bit> { phase[2,4](q) }",
            true,
        ),
        (
            "pub unitary fn turn(q: Q<Bit>) -> Q<Bit> { phase[1,4](q) }",
            false,
        ),
        (
            "pub unitary fn turn(q: Q<Bit>) -> Q<Bit> { phase[1,4096](q) }",
            false,
        ),
        (
            "pub unitary fn turn(q: Q<Bit>) -> Q<Bit> { phase[0,4096](q) }",
            true,
        ),
    ] {
        let files = SourceRoot::new(source);
        for (paradigm, accepted) in [("R_3", r3), ("R_infty", true)] {
            let output = selected("check", &files.0.join("main.qli"), "main::turn")
                .args(["--ir-profile=hierarchy", &checker])
                .arg(format!("--paradigm={paradigm}"))
                .output()
                .unwrap();
            let report = result(output, "check", accepted);
            if accepted {
                assert!(
                    report.contains(&format!("\"coefficient_paradigm\":\"{paradigm}\"")),
                    "{report}"
                );
            } else {
                assert!(
                    report.contains("\"code\":\"coefficient_domain\""),
                    "{report}"
                );
            }
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_hierarchy_checks_sparse_control_sectors_and_the_selected_domain() {
    let source =
        include_str!("fixtures/authoring_sessions/rinf-control-sectors-v031/attempt-01/main.qli");
    let checker = format!("--lean-kernel={}", kernel().display());
    for (body, paradigm, expected_error) in [
        ("phase[1,4](q)", "R_infty", None),
        ("phase[1,4](q)", "R_3", Some("coefficient_domain")),
        ("phase[1,4096](q)", "R_infty", None),
        ("phase[0,4096](q)", "R_3", None),
        ("phase[1,3](q)", "R_3", None),
        ("phase[1,3](q)", "R_infty", None),
        ("let q = phase[1,4](q); h(h(q))", "R_infty", None),
        ("h(phase[1,4](q))", "R_infty", Some("contract")),
    ] {
        let files = SourceRoot::new(&source.replace("phase[1,4](q)", body));
        let output = selected("check", &files.0.join("main.qli"), "main::route")
            .args(["--ir-profile=hierarchy", &checker])
            .arg(format!("--paradigm={paradigm}"))
            .output()
            .unwrap();
        let report = result(output, "check", expected_error.is_none());
        match expected_error {
            Some(code) => assert!(report.contains(&format!("\"code\":\"{code}\"")), "{report}"),
            None => {
                assert!(
                    report.contains("\"source_control_checked\":true"),
                    "{report}"
                );
                assert!(
                    report.contains(&format!("\"coefficient_paradigm\":\"{paradigm}\"")),
                    "{report}"
                );
            }
        }
    }

    let files = SourceRoot::new(source);
    let report = result(
        selected("run", &files.0.join("main.qli"), "main::route")
            .args([
                "--ir-profile=hierarchy",
                "--paradigm=R_infty",
                "--basis=1",
                &checker,
            ])
            .output()
            .unwrap(),
        "run",
        true,
    );
    let angle = std::f64::consts::TAU / 16.0;
    amplitudes(&report, &[[0.0, 0.0], [angle.cos(), angle.sin()]]);

    let directory = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/authoring_sessions/hierarchy-ctrl-v030/attempt-01");
    for (file, accepted) in [("main.qli", true), ("wrong.qli", false)] {
        let report = result(
            selected("check", &directory.join(file), "main::route")
                .args(["--ir-profile=hierarchy", "--paradigm=R_infty", &checker])
                .output()
                .unwrap(),
            "check",
            accepted,
        );
        if accepted {
            assert!(
                report.contains("\"source_control_checked\":true"),
                "{report}"
            );
        } else {
            assert!(report.contains("\"code\":\"contract\""), "{report}");
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_hierarchy_admits_the_same_textbook_qft_under_two_domains() {
    let fourier = common::current_source_text("corpus/sized/qualtran_qft/fourier.qli");
    let original_header = "fourier[static n: Nat]";
    assert_eq!(fourier.matches(original_header).count(), 1);
    let files = SourceRoot::new(&fourier.replacen(original_header, "fourier[const n: Nat]", 1));
    let checker = format!("--lean-kernel={}", kernel().display());
    for (width, paradigm, accepted) in [
        (2, Some("R_3"), true),
        (3, Some("R_3"), true),
        (4, Some("R_3"), false),
        (4, Some("R_infty"), true),
        (4, None, true),
        (7, None, true),
        (8, None, true),
    ] {
        let mut command = selected("check", &files.0.join("main.qli"), "main::fourier");
        command
            .args(["--ir-profile=hierarchy", &checker])
            .arg(format!("--nat=n={width}"));
        if let Some(paradigm) = paradigm {
            command.arg(format!("--paradigm={paradigm}"));
        }
        let report = result(command.output().unwrap(), "check", accepted);
        let paradigm = paradigm.unwrap_or("R_infty");
        if accepted {
            assert!(
                report.contains(&format!("\"coefficient_paradigm\":\"{paradigm}\"")),
                "{report}"
            );
        } else {
            assert!(
                report.contains("\"code\":\"coefficient_domain\""),
                "{report}"
            );
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_instrument_keeps_native_domain_through_run_and_sampling() {
    let source = include_str!(
        "fixtures/authoring_sessions/explicit-instrument-coefficients-v031/attempt-02/main.qli"
    );
    let files = SourceRoot::new(source);
    let path = files.0.join("main.qli");
    let checker = format!("--lean-kernel={}", kernel().display());
    for (action, flags, expected) in [
        ("check", &[][..], "\"profile\":\"sized-instrument\""),
        ("run", &[][..], "\"branches\":[[["),
        ("sample", &["--shots=8", "--seed=5"][..], "\"outcomes\":["),
    ] {
        let output = selected(action, &path, "main::route")
            .args(["--ir-profile=hierarchy", "--paradigm=R_infty", &checker])
            .args(flags)
            .output()
            .unwrap();
        let report = result(output, action, true);
        assert!(
            report.contains("\"coefficient_paradigm\":\"R_infty\""),
            "{report}"
        );
        assert!(report.contains(expected), "{report}");
    }

    let compatible = result(
        selected("check", &path, "main::route")
            .args(["--ir-profile=hierarchy", "--paradigm=R_infinity", &checker])
            .output()
            .unwrap(),
        "check",
        true,
    );
    assert!(
        compatible.contains("\"coefficient_paradigm\":\"R_infty\""),
        "{compatible}"
    );

    let rejected = result(
        selected("check", &path, "main::route")
            .args(["--ir-profile=hierarchy", "--paradigm=R_3", &checker])
            .output()
            .unwrap(),
        "check",
        false,
    );
    assert!(
        rejected.contains("\"code\":\"coefficient_domain\""),
        "{rejected}"
    );

    let fine = SourceRoot::new(&source.replace("phase[1,4]", "phase[1,4096]"));
    let checked = result(
        selected("check", &fine.0.join("main.qli"), "main::route")
            .args(["--ir-profile=hierarchy", "--paradigm=R_infty", &checker])
            .output()
            .unwrap(),
        "check",
        true,
    );
    assert!(
        checked.contains("\"coefficient_paradigm\":\"R_infty\""),
        "{checked}"
    );

    let isometry = SourceRoot::new("pub isometry fn route() -> Q<Bit> { phase[1,4](h(init0())) }");
    let checked = result(
        selected("run", &isometry.0.join("main.qli"), "main::route")
            .args(["--ir-profile=hierarchy", "--paradigm=R_infty", &checker])
            .output()
            .unwrap(),
        "run",
        true,
    );
    let half_root = std::f64::consts::FRAC_1_SQRT_2;
    let phase = std::f64::consts::TAU / 16.0;
    amplitudes(
        &checked,
        &[
            [half_root, 0.0],
            [half_root * phase.cos(), half_root * phase.sin()],
        ],
    );
    assert!(
        checked.contains("\"coefficient_paradigm\":\"R_infty\""),
        "{checked}"
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn selected_raw_uses_the_native_coefficient_selection_through_execution() {
    let source = include_str!(
        "fixtures/authoring_sessions/finite-coefficient-selection-v031/attempt-01/main.qli"
    );
    let files = SourceRoot::new(source);
    let path = files.0.join("main.qli");
    let checker = format!("--lean-kernel={}", kernel().display());
    for (action, args) in [
        ("check", &[][..]),
        ("run", &[][..]),
        ("sample", &["--shots=8", "--seed=4"][..]),
    ] {
        let invoke = |paradigm: Option<&str>| {
            let mut command = selected(action, &path, "main::route");
            command.args(["--ir-profile=raw", &checker]).args(args);
            if let Some(paradigm) = paradigm {
                command.arg(format!("--paradigm={paradigm}"));
            }
            result(command.output().unwrap(), action, true)
        };
        let baseline = invoke(None);
        assert_eq!(baseline, invoke(Some("R_infty")));
        let default_field = ",\"coefficient_paradigm\":\"R_infty\"";
        assert_eq!(baseline.matches(default_field).count(), 1);
        let baseline = baseline.replacen(default_field, "", 1);
        for paradigm in ["R_3", "R_infty"] {
            let explicit = invoke(Some(paradigm));
            let field = format!(",\"coefficient_paradigm\":\"{paradigm}\"");
            assert_eq!(explicit.matches(&field).count(), 1);
            assert_eq!(explicit.replacen(&field, "", 1), baseline);
        }
    }
}
