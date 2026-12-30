//! Exercise actual source commands and their checked counters, including errors.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{Command, Path, SourceRoot, common::run_cli_report};

fn cli() -> Command {
    Command::new(env!("CARGO_BIN_EXE_qleisli"))
}

fn selected(root: &Path, name: &str) -> Command {
    let mut command = cli();
    command
        .arg("check")
        .arg(format!("--module=main={}", root.join("main.qli").display()))
        .arg(format!("--entry=main::{name}"));
    command
}

fn report(command: &mut Command, status: i32) -> String {
    run_cli_report(command.args(["--work", "--format=json"]), status)
}

fn checked(command: &mut Command, status: i32) -> String {
    let plain = run_cli_report(command.arg("--format=json"), status);
    let measured = run_cli_report(command.arg("--work"), status);
    let (prefix, work) = measured.split_once(",\"work\":").unwrap();
    assert_eq!(plain, format!("{prefix}}}\n"));
    work.to_owned()
}

fn field(row: &str, key: &str) -> usize {
    let after = row.split_once(&format!("\"{key}\":")).unwrap().1;
    after
        .split(|c: char| !c.is_ascii_digit())
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

fn rows<'a>(report: &'a str, name: &str) -> impl Iterator<Item = &'a str> {
    let label = format!("\"name\":\"{name}\"");
    report
        .split("],\"limit\":")
        .skip(1)
        .map(|rest| rest.split_once('}').unwrap().0)
        .filter(move |row| row.contains(&label))
}

fn row<'a>(report: &'a str, name: &str) -> &'a str {
    rows(report, name)
        .next()
        .unwrap_or_else(|| panic!("no {name} in {report}"))
}

fn budget(report: &str, name: &str) -> (usize, usize, usize, Option<usize>) {
    amounts(row(report, name))
}

fn amounts(row: &str) -> (usize, usize, usize, Option<usize>) {
    let limit = row.split_once(',').unwrap().0.parse::<usize>().unwrap();
    let used = field(row, "used");
    let remaining = field(row, "remaining");
    let next = (!row.contains("\"next_requested\":null")).then(|| field(row, "next_requested"));
    assert_eq!(limit, used + remaining);
    if let Some(n) = next {
        assert!(row.contains("\"state\":\"refused\""));
        assert!(n > remaining);
    }
    (limit, used, remaining, next)
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn checks_measure_repeated_expansion_without_execution() {
    let chapter = include_str!("../../docs/src/reference/work.md");
    let listing = chapter
        .split_once("```qli\n")
        .unwrap()
        .1
        .split_once("```")
        .unwrap()
        .0;
    let source = SourceRoot::new(listing);
    let mut prior = [0; 4];
    for rounds in 1..=3 {
        let mut command = selected(&source.0, "rounds");
        command
            .arg("--ir-profile=raw")
            .arg(format!("--nat=r={rounds}"));
        let work = checked(&mut command, 0);
        assert!(work.contains("\"execution\":\"unavailable_before_execution\""));
        assert!(work.contains("\"function\":\"main::x2\",\"line\":2"));
        let (limit, used, left, next) = budget(&work, "raw_lowering");
        assert_eq!(
            (limit, used, next),
            (100_000, [490, 970, 1450][rounds - 1], None)
        );
        let row = format!("| {rounds} | {used} | {left} |");
        assert!(chapter.replace(',', "").contains(&row), "{row}");
        let before = work.split_once("\"name\":\"raw_lowering\"").unwrap().0;
        let top = before.rsplit_once("\"contributors\":[").unwrap().1;
        let x2 = top.split_once("\"function\":\"main::x2\"").unwrap().1;
        assert_eq!(field(x2, "visits"), rounds);
        assert_eq!(
            budget(&work, "fold_iterations"),
            (1024, rounds, 1024 - rounds, None)
        );
        for (previous, name) in prior.iter_mut().zip([
            "source_expansion",
            "raw_lowering",
            "raw_replay",
            "exact_work",
        ]) {
            let (_, used, remaining, next) = budget(&work, name);
            assert!(
                used > *previous && remaining > 0 && next.is_none(),
                "{name}: {work}"
            );
            *previous = used;
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn fold_precharge_boundary_is_identical_in_text_and_json() {
    let root = SourceRoot::new(
        "pub unitary fn idle[const r:Nat](input:Q<Bit>)->Q<Bit>{
        qfor static k in 0..r carry q = input { yield q; }
    }",
    );
    for (n, status) in [(1023, 0), (1024, 0), (1025, 1)] {
        let invoke = || {
            let mut cmd = selected(&root.0, "idle");
            cmd.arg("--ir-profile=raw").arg(format!("--nat=r={n}"));
            cmd
        };
        let work = checked(&mut invoke(), status);
        let expected = if n <= 1024 {
            (1024, n, 1024 - n, None)
        } else {
            (1024, 0, 1024, Some(1025))
        };
        assert_eq!(budget(&work, "fold_iterations"), expected);
        let output = invoke().arg("--work").output().unwrap();
        assert_eq!(output.status.code(), Some(status));
        let text = String::from_utf8(output.stderr).unwrap();
        assert!(text.contains(&format!(
            "used {} of 1024 iterations, remaining {}",
            expected.1, expected.2
        )));
        assert_eq!(text.contains("next requested 1025"), status == 1);
        if status == 1 {
            assert!(text.contains("main.qli:2:"));
            assert!(text.contains("next requested 1025 by main::idle"));
            assert!(work.contains("\"requested_by\":\"main::idle at main:1:"));
        }
    }
}

fn same_work(left: &str, right: &str) {
    for name in ["source_expansion", "exact_work", "native_exact"] {
        assert_eq!(budget(left, name), budget(right, name), "{name}");
        assert_eq!(
            field(row(left, name), "request_total"),
            field(row(right, name), "request_total"),
            "{name}"
        );
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn analysis_work_matches_the_checked_comparison_and_target_profiles() {
    let source = SourceRoot::new("pub unitary fn echo(q: Q<Bit>) -> Q<Bit> { h(h(q)) }");
    std::fs::create_dir(source.0.join("tests")).unwrap();
    let assertion = "assert_eq!(denote(echo), permutation([0,1]));";
    let cases =
        |count| {
            source.write("tests/basic.qlt", &format!(
        "use qli::main::echo; use qlt::math::permutation; #[test] fn echo_test(){{ {} }}",
        assertion.repeat(count)
    ))
        };
    cases(1);
    let suite = report(cli().arg("test").arg(&source.0), 0);
    assert_eq!(
        budget(&suite, "qlt_comparison").1,
        field(&suite, "work_used")
    );
    assert_eq!(budget(&suite, "suite_assertions"), (256, 1, 255, None));
    cases(257);
    let refused = report(cli().arg("test").arg(&source.0), 1);
    assert_eq!(budget(&refused, "suite_assertions"), (256, 256, 0, Some(1)));
    let mapped = report(
        cli()
            .arg("profile")
            .arg("tests/fixtures/authoring_sessions/analysis-v035/first-source")
            .args(["--entry=main::hct", "--target=clifford-t"]),
        0,
    );
    assert_eq!(
        budget(&mapped, "qcp_logical").1,
        field(&mapped, "work_used")
    );
    assert_eq!(budget(&mapped, "target_gates").0, 8192);
    assert!(budget(&mapped, "target_expansion").1 > 0);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_qcp_profile_and_work_report_measure_the_same_subject() {
    let source = SourceRoot::new(include_str!(
        "../fixtures/authoring_sessions/command-routes-v035/basis.qli"
    ));
    for (flags, profile) in [
        (&[][..], "finite-logical-v1"),
        (&["--paradigm=R_infty"][..], "finite-logical-v1"),
        (&["--lifetimes"][..], "raw-workspace-v1"),
    ] {
        let mut command = cli();
        command
            .arg("profile")
            .arg(&source.0)
            .args(["--entry=main::apply", "--format=json"])
            .args(flags);
        let plain = run_cli_report(&mut command, 0);
        let measured = run_cli_report(command.arg("--work"), 0);
        let (result, work) = measured.split_once(",\"work\":").unwrap();
        assert_eq!(plain.trim_end(), format!("{result}}}"));
        let expected = format!("\"profile\":\"{profile}\"");
        assert!(
            result.contains(&expected) && work.contains(&expected),
            "{measured}"
        );
        let used = field(result, "work_used");
        assert_eq!(used, 4);
        assert_eq!(budget(work, "qcp_logical"), (8192, used, 8192 - used, None));
        let finite = profile == "finite-logical-v1";
        let expansions: Vec<_> = rows(work, "source_expansion").collect();
        assert_eq!(expansions.len(), if finite { 2 } else { 1 });
        let amount = |unit: &str| {
            let key = format!("\"unit\":\"{unit}\"");
            let mut found = expansions.iter().filter(|s| s.contains(&key));
            let amount = amounts(found.next().unwrap());
            assert!(found.next().is_none());
            amount
        };
        assert_eq!(amount("work_units"), (100_000, 1_696, 98_304, None));
        if finite {
            assert_eq!(amount("retained_cells"), (100_000, 502, 99_498, None));
        }
        assert_eq!(rows(work, "selected_calls").count(), 1);
        assert_eq!(budget(work, "selected_calls").1, if finite { 2 } else { 1 });
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn run_and_sample_count_actual_steps_across_all_shots() {
    let source = SourceRoot::new("observe fn main()->Bit { measure_z(h(init0())) }");
    let run = checked(cli().arg("run").arg(&source.0), 0);
    assert!(run.contains("\"execution\":\"observed\""));
    assert!(budget(&run, "simulation").1 > 0);
    let sample = || {
        let mut cmd = cli();
        cmd.arg("sample")
            .arg(&source.0)
            .args(["--shots=3", "--seed=7"]);
        cmd
    };
    let shots = checked(&mut sample(), 0);
    let execution = run_cli_report(sample().arg("--format=json"), 0);
    let steps = field(&execution, "execution_steps");
    assert_eq!(budget(&shots, "simulation_per_shot").1, steps);
    assert_eq!(budget(&shots, "simulation").1, 3 * steps);
    assert!(execution.contains(&format!("],\"execution_steps\":{}", 3 * steps)));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn reporting_never_changes_the_bytes_emitted_for_either_route() {
    let source = SourceRoot::new(
        "pub unitary fn apply(q:Q<Bit>)->Q<Bit>{h(q)}
        observe fn main()->Bit{measure_z(apply(init0()))}",
    );
    for command in ["emit-ir", "emit-proposal"] {
        let emit = |measured| {
            let output = source.0.join(format!("{command}-{measured}.qirf"));
            let mut cmd = cli();
            cmd.arg(command)
                .arg(format!("--output={}", output.display()));
            if command == "emit-ir" {
                cmd.arg(&source.0);
            } else {
                cmd.args(["--entry=main::apply", "--ir-profile=raw"])
                    .arg(format!(
                        "--module=main={}",
                        source.0.join("main.qli").display()
                    ));
            }
            if measured {
                let work = report(&mut cmd, 0);
                assert!(budget(&work, "source_expansion").1 > 0);
                if command == "emit-proposal" {
                    assert!(work.contains("\"native_check_scope\":\"none\""));
                }
            } else {
                run_cli_report(cmd.arg("--format=json"), 0);
            }
            std::fs::read(output).unwrap()
        };
        assert_eq!(emit(false), emit(true));
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn an_indirect_dependency_is_charged_to_its_caller() {
    let source = SourceRoot::new("");
    let check = |body: &str| {
        source.write(
            "main.qli",
            &format!(
                "unitary fn helper(q:Q<Bit>)->Q<Bit>{{ h(h(h(q))) }}
             unitary fn call(q:Q<Bit>)->Q<Bit>{{ helper(q) }}
             observe fn main()->Bit {{ measure_z({body}) }}"
            ),
        );
        report(cli().arg("check").arg(&source.0).arg("--entry-only"), 0)
    };
    let root = check("init0()");
    let indirect = check("call(init0())");
    assert!(!root.contains("main::helper"));
    assert!(indirect.contains("main::helper"), "{indirect}");
    let roots = indirect
        .split_once("\"roots\":[")
        .unwrap()
        .1
        .split_once(']')
        .unwrap()
        .0;
    for name in ["helper", "call", "main"] {
        let body = roots
            .split("},{")
            .find(|body| body.contains(&format!("\"function\":\"main::{name}\"")))
            .unwrap();
        assert!(field(body, "source_used") > 0);
        assert!(field(body, "exact_used") > 0);
    }
    assert!(budget(&root, "source_expansion").1 < budget(&indirect, "source_expansion").1);
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn a_final_transformed_call_counts_during_raw_replay() {
    let source = SourceRoot::new(
        "unitary fn turn(q:Q<Bit>)->Q<Bit>{h(q)}
        pub unitary fn caller(q:Q<Bit>)->Q<Bit>{adjoint(turn)(q)}",
    );
    let work = checked(selected(&source.0, "caller").arg("--ir-profile=raw"), 0);
    let calls = budget(&work, "raw_calls").1;
    assert!(calls >= 2);
    assert_eq!(budget(&work, "raw_replay_calls").1, calls);
    assert!(budget(&work, "raw_access_steps").1 > 0);
    // The temporary transform emitter reserves one operation. The caller
    // later reserves two, so only the caller contributed to the peak pass.
    source.write(
        "main.qli",
        "unitary fn turn(q:Q<Bit>)->Q<Bit>{h(q)}
        pub unitary fn caller(q:Q<Bit>)->Q<Bit>{h(adjoint(turn)(q))}",
    );
    let work = report(selected(&source.0, "caller").arg("--ir-profile=raw"), 0);
    assert_eq!(budget(&work, "raw_operations").1, 2);
    let before = work.split_once("\"name\":\"raw_operations\"").unwrap().0;
    let top = before.rsplit_once("\"contributors\":[").unwrap().1;
    assert!(top.contains("\"function\":\"main::caller\""));
    assert!(!top.contains("main::turn"));
    assert_eq!(field(top, "used"), 2);
}

const EQUALITY: &str = "unitary fn probe(q:Q<Bit>)->Q<Bit>{h(q)} pub unitary fn client(q:Q<Bit>)->Q<Bit>{apply_contract(probe,probe,q)}";

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn source_bound_ports_and_contracts_keep_every_entry_counter_unchanged() {
    const READ: &str = "observe fn read(q:Q<Bit>)->Bit{measure_z(q)}
        pub observe fn main()->Bit{apply_contract(read,read,init0())}";
    const NAMED: &str = include_str!(
        "../fixtures/authoring_sessions/nominal-meaning-ports-v030/attempt-01/selected/main.qli"
    );
    const PROJECT: &str = include_str!(
        "../fixtures/authoring_sessions/nominal-meaning-ports-v030/attempt-01/project/main.qli"
    );
    fn entries(report: &str) -> &str {
        report
            .split_once("\"work\":{\"entries\":")
            .unwrap()
            .1
            .split_once(",\"shared\":")
            .unwrap()
            .0
    }
    for (source, name, profile, mutable) in [
        (NAMED, Some("undo"), "raw", "source_snapshot_with_evidence"),
        (PROJECT, None, "", "source_snapshot"),
        (EQUALITY, Some("client"), "raw", "contract_artifacts"),
        (EQUALITY, Some("client"), "hierarchy", "hierarchy_proposal"),
        (READ, Some("main"), "raw", "source_identity"),
        (READ, None, "", "source_identity"),
    ] {
        let root = SourceRoot::new(source);
        let extra = root.0.join("extra.qli");
        let check = || {
            let Some(name) = name else {
                return report(cli().arg("check").arg(&root.0).arg("--entry-only"), 0);
            };
            let mut command = selected(&root.0, name);
            if extra.exists() {
                command.arg(format!("--module=extra={}", extra.display()));
            }
            report(command.arg(format!("--ir-profile={profile}")), 0)
        };
        let original = check();
        root.write("extra.qli", "pub fn unused()->Bit{1}");
        root.write(
            "main.qli",
            &format!("{source}\n// \"quoted\"\nunitary fn unused(q:Q<Bit>)->Q<Bit>{{q}}"),
        );
        let extended = check();
        assert_eq!(entries(&original), entries(&extended), "{name:?} {profile}");
        assert!(row(&extended, mutable).contains("\"scope\":\"project\""));
        assert!(budget(&extended, mutable).1 > budget(&original, mutable).1);
        assert!(row(&extended, "native_source").contains("\"scope\":\"per_request\""));
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn serialized_contract_retains_the_inclusive_aggregate_byte_limit() {
    let root = SourceRoot::new(EQUALITY);
    let check = |padding: &str, status| {
        root.write("main.qli", &format!("{EQUALITY}\n//{padding}"));
        checked(selected(&root.0, "client").arg("--ir-profile=raw"), status)
    };
    let original = check("", 0);
    let (limit, _, remaining, _) = budget(&original, "contract_artifacts");
    assert_eq!(limit, 100_000);
    // JSON escapes a quote to two bytes. Fit the serialized evidence ceiling
    // inside the smaller file-size ceiling without changing the circuit.
    let padding = "\"".repeat(remaining / 2) + &"x".repeat(remaining % 2);
    let full = check(&padding, 0);
    same_work(&original, &full);
    assert_eq!(budget(&full, "contract_artifacts"), (limit, limit, 0, None));
    let refused = check(&(padding + "x"), 1);
    let (_, used, _, next) = budget(&refused, "contract_artifacts");
    assert_eq!(used + next.unwrap(), limit + 1);
    assert!(budget(&refused, "exact_work").3.is_none());
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn original_nominal_and_provider_bytes_are_checked_separately() {
    const COIN: &str =
        include_str!("../fixtures/authoring_sessions/named-coin-v033/attempt-01/named/main.qli");
    const QIF: &str = "use std::gate::x;
        observe fn helper() -> (Bit, Bit) {
            let target = init0();
            let (c, t) = qif(h(init0()), target) { 0 => { x(target) }, 1 => x };
            (measure_z(c), measure_z(t))
        }
        observe fn main() -> (Bit, Bit) { helper() }";
    let provider = super::common::current_source_text(
        "tests/fixtures/authoring_sessions/meaning-enforcement-v030/forward-helper-attempt-01/main.qli",
    ) + "observe fn main()->Bit { measure_z(client(init0())) }";
    for (source, addition) in [
        (COIN, "classical fn unused(c:Coin)->Bit { code(c) }"),
        (QIF, ""),
        (
            provider.as_str(),
            "unitary fn unused(q:Q<Bit>)->Q<Bit>{h(q)}",
        ),
    ] {
        let root = SourceRoot::new(source);
        let check = || report(cli().arg("check").arg(&root.0).arg("--entry-only"), 0);
        let single = check();
        let extra = format!("use std::structure::empty;\n{source}\n{addition}");
        root.write("main.qli", &extra);
        let together = check();
        same_work(&single, &together);
        let original = field(row(&single, "native_source"), "request_total");
        assert!(field(row(&together, "native_source"), "request_total") > original);
        if addition.is_empty() {
            checked(cli().arg("check").arg(&root.0), 0);
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn original_source_limit_is_reported_separately_on_the_first_excess_byte() {
    let coin =
        include_str!("../fixtures/authoring_sessions/named-coin-v033/attempt-01/named/main.qli");
    let source = SourceRoot::new(coin);
    let check = |count, status| {
        source.write("main.qli", &format!("// {}\n{coin}", "a".repeat(count)));
        checked(
            cli().arg("check").arg(&source.0).arg("--entry-only"),
            status,
        )
    };
    let below = check(611, 0);
    assert_eq!(
        budget(&below, "native_source"),
        (20_000_000, 19_986_705, 13_295, None)
    );
    let over = check(612, 1);
    assert_eq!(
        budget(&over, "native_source"),
        (20_000_000, 19_999_695, 305, Some(384))
    );
    assert!(budget(&over, "exact_work").3.is_none());
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn unused_import_sibling_module_and_reordered_roots_do_not_spend_the_entry_budget() {
    let entry = "pub unitary fn apply(q:Q<Bit>)->Q<Bit>{h(q)}
        pub observe fn main()->Bit{measure_z(apply(init0()))}";
    let unrelated = "pub unitary fn cx_reg(q:Q<Bits<2>>)->Q<Bits<2>>{
        cnot(ctrl q[0],excl q[1]); q
    }";
    let source = SourceRoot::new(entry);
    let project = || report(cli().arg("check").arg(&source.0).arg("--entry-only"), 0);
    let named = || report(selected(&source.0, "apply").arg("--ir-profile=raw"), 0);
    let profile = || {
        report(
            cli()
                .arg("profile")
                .arg(&source.0)
                .arg("--entry=main::apply"),
            0,
        )
    };
    let lifetime = || {
        report(
            cli()
                .arg("profile")
                .arg(&source.0)
                .args(["--entry=main::apply", "--lifetimes"]),
            0,
        )
    };
    std::fs::create_dir(source.0.join("tests")).unwrap();
    source.write(
        "tests/coin.qlt",
        "use qli::main::main; use qlt::sim::distribution;
        #[test] fn readout() { assert_close!(probabilities(main), distribution([1,1],2)); }",
    );
    let qlt = || report(cli().arg("test").arg(&source.0), 0);
    let (main, raw, logical, workspace, assertion) =
        (project(), named(), profile(), lifetime(), qlt());
    source.write(
        "another.qli",
        "pub unitary fn other(q:Q<Bit>)->Q<Bit>{h(h(q))}",
    );
    for variant in [
        format!("{entry}\n{unrelated}"),
        format!("{unrelated}\n{entry}"),
    ] {
        source.write(
            "main.qli",
            &format!("use std::structure::empty;\n{variant}"),
        );
        same_work(&main, &project());
        same_work(&raw, &named());
        same_work(&workspace, &lifetime());
        same_work(&assertion, &qlt());
        let together = profile();
        same_work(&logical, &together);
        for name in ["qcp_logical", "hierarchy_structural", "hierarchy_proposal"] {
            assert_eq!(budget(&logical, name), budget(&together, name), "{name}");
        }
    }
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn selected_exact_refusal_identifies_the_request_and_its_scope() {
    let root = SourceRoot::new("");
    let check = |body: &str, status| {
        root.write(
            "main.qli",
            &format!(
                "unitary fn helper(q:Q<Bit>)->Q<Bit>{{
                qfor static i in 0..1000 carry q = q {{ yield {body}; }}
            }}
            observe fn main()->Bit{{ measure_z(helper(init0())) }}"
            ),
        );
        report(cli().arg("check").arg(&root.0).arg("--entry-only"), status)
    };
    let fits = check("h(h(h(q)))", 0);
    assert!(budget(&fits, "exact_work").1 > 18_000_000);
    let refused = check("h(h(h(h(q))))", 1);
    let (limit, used, remaining, next) = budget(&refused, "exact_work");
    assert_eq!(limit, 20_000_000);
    let requested = next.unwrap();
    assert!(refused.contains(&format!("The selected entry was charged {used} of {limit}")));
    assert!(refused.contains(&format!(
        "requested {requested} units with {remaining} remaining"
    )));
    assert!(row(&refused, "exact_work").contains("\"requested_by\":\"main::main at main:"));
    assert!(budget(&refused, "native_exact").3.is_none());
    assert!(refused.contains("main::helper at main:1:1"));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn expensive_expansion_is_scoped_even_near_the_project_ceiling() {
    let source = SourceRoot::new("use live::run; fn main()->Bit{run()}");
    let live = include_str!(
        "../fixtures/authoring_sessions/expansion-roots-v033/attempt-01/one-8/live.qli"
    );
    source.write("live.qli", live);
    let project = || report(cli().arg("check").arg(&source.0).arg("--entry-only"), 0);
    let initial = project();
    let (limit, used, _, next) = budget(&initial, "source_expansion");
    assert_eq!(limit, 1_000_000);
    assert!(used > 900_000 && next.is_none());
    source.write("spare.qli", live);
    same_work(&initial, &project());
    let all = checked(cli().arg("check").arg(&source.0), 1);
    assert!(budget(&all, "source_expansion").3.is_some());
    source.write(
        "main.qli",
        "observe fn call()->Bit{spare::run()}
        fn main()->(Bit,Bit){(live::run(),call())}",
    );
    let reachable = report(cli().arg("check").arg(&source.0).arg("--entry-only"), 1);
    assert!(budget(&reachable, "source_expansion").3.is_some());
    assert!(reachable.contains("spare::") || reachable.contains("live::"));
    assert!(!reachable.contains("outside main::main's source dependencies"));
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn contract_requests_and_work_refusals_belong_to_the_original_caller() {
    use std::fmt::Write as _;
    let mut gates = String::new();
    for i in 0..12 {
        write!(&mut gates, "h(excl q[{}]); ", i % 6).unwrap();
    }
    let root = SourceRoot::new(&format!(
        "unitary fn one(q: Q<Bits<6>>) -> Q<Bits<6>> {{ {gates}q }}
unitary fn two(q: Q<Bits<6>>) -> Q<Bits<6>> {{ {gates}q }}
pub unitary fn caller(q: Q<Bits<6>>) -> Q<Bits<6>> {{ apply_contract(one, two, q) }}
fn main() -> Bit {{ 0 }}"
    ));
    for (result, refused) in [
        (
            report(selected(&root.0, "caller").arg("--ir-profile=raw"), 1),
            "native_exact",
        ),
        (report(cli().arg("check").arg(&root.0), 1), "exact_work"),
    ] {
        let native = row(&result, "native_exact");
        let total = field(native, "request_total");
        let preceding = result.split_once(native).unwrap().0;
        let contributors = preceding.rsplit_once(r#""contributors":["#).unwrap().1;
        let mut sum = 0;
        for record in contributors.split("},{") {
            let used = field(record, "used");
            sum += used;
            if record.contains(r#""function":"main::caller""#) {
                assert!(used > total / 2, "{record}");
            }
        }
        assert!(contributors.contains(r#""function":"main::caller""#));
        assert_eq!(sum, total);
        assert!(row(&result, refused).contains(r#""requested_by":"main::caller at main:3:1""#));
    }
}
