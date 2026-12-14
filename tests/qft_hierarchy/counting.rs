//! Finite examples from the second half of the Intermediate lessons.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use super::{check, check_distribution, listings};
use std::f64::consts::{FRAC_1_SQRT_2, PI};

const PRECISION: &str = include_str!("../../docs/src/learn/precision.md");
const AMPLIFICATION: &str = include_str!("../../docs/src/learn/amplification.md");
const COUNTING: &str = include_str!("../../docs/src/learn/counting.md");
const ESTIMATION: &str = include_str!("../../docs/src/learn/amplitude-estimation.md");

#[cfg_attr(not(qleisli_native_tests), ignore = "requires QLEISLI_KERNEL")]
#[test]
fn eighth_turn_between_marks_and_on_a_mark() {
    let [s, two, meter, three] = listings(PRECISION);
    check(two, &[("evolution.qli", s)], &["101"]);
    let t = s.replace("::s;", "::t;").replace("s(q)", "t(q)");
    let gate = ("evolution.qli", t.as_str());
    let near = (1.0 + FRAC_1_SQRT_2) / 4.0;
    let far = (1.0 - FRAC_1_SQRT_2) / 4.0;
    check_distribution(
        two,
        &[gate],
        &[("001", near), ("101", near), ("011", far), ("111", far)],
    );
    check(three, &[gate, ("meter.qli", meter)], &["1001"]);
}

#[cfg_attr(not(qleisli_native_tests), ignore = "requires QLEISLI_KERNEL")]
#[test]
fn a_second_step_overshoots_the_mark() {
    let [grover, main] = listings(AMPLIFICATION);
    let modules = [("grover.qli", grover)];
    let all = ["00", "01", "10", "11"];
    check(main, &modules, &all);
    for (input, words) in [
        ("mark(prepared)", &all[..]),
        ("step(prepared)", &["11"][..]),
        ("step(step(prepared))", &all),
        ("power(step, 2)(prepared)", &all),
    ] {
        let client = main.replace("measure_z2(prepared)", &format!("measure_z2({input})"));
        check(&client, &modules, words);
    }
}

// The squared geometric sum for eight marks, averaged over the two
// eigenphases. Neither phase in these trials falls on a mark.
fn off_grid(phase: f64) -> Vec<(&'static str, f64)> {
    let words = ["000", "100", "010", "110", "001", "101", "011", "111"];
    words
        .into_iter()
        .enumerate()
        .map(|(y, word)| {
            let probability = |turn: f64| {
                let d = PI * (turn - y as f64 / 8.0);
                ((8.0 * d).sin() / (8.0 * d.sin())).powi(2)
            };
            (word, (probability(phase) + probability(-phase)) / 2.0)
        })
        .collect()
}

#[cfg_attr(not(qleisli_native_tests), ignore = "requires QLEISLI_KERNEL")]
#[test]
fn count_two_pairs_then_one_with_both_precisions() {
    let [grover, _] = listings(AMPLIFICATION);
    let [two, three] = listings(COUNTING);
    let both = grover.replace("a and b", "not a");
    check(two, &[("grover.qli", &both)], &["10", "11"]);

    let one = both.replace("not a", "not a and b");
    let modules = [("grover.qli", one.as_str())];
    check_distribution(
        two,
        &modules,
        &[
            ("00", 3.0 / 16.0),
            ("10", 6.0 / 16.0),
            ("01", 1.0 / 16.0),
            ("11", 6.0 / 16.0),
        ],
    );
    check_distribution(three, &modules, &off_grid(1.0 / 6.0));

    // Complementing the predicate negates the entire Grover step. This
    // shifts the phases by half a turn; two marks alone would hide it.
    let complement = one.replace("not a and b", "not (not a and b)");
    check_distribution(three, &[("grover.qli", &complement)], &off_grid(1.0 / 3.0));
}

#[cfg_attr(not(qleisli_native_tests), ignore = "requires QLEISLI_KERNEL")]
#[test]
fn estimate_both_preparations_and_compare_with_direct_measurements() {
    let [_, _, meter, _] = listings(PRECISION);
    let [prepare, direct, step, estimate] = listings(ESTIMATION);
    let p = (1.0 - FRAC_1_SQRT_2) / 2.0;
    let outcomes = |success: f64| [("0", 1.0 - success), ("1", success)];
    // The meter imports evolve. Copy it only after the direct experiment.
    check_distribution(direct, &[("evolution.qli", prepare)], &outcomes(p));
    let gate = format!("use std::gate::z;\n{prepare}\n{step}");
    check_distribution(direct, &[("evolution.qli", &gate)], &outcomes(p));
    for (j, success, words) in [(1, p, ["100", "111"]), (3, 1.0 - p, ["110", "101"])] {
        let evolution = gate.replace("phase[1, 3]", &format!("phase[{j}, 3]"));
        let module = ("evolution.qli", evolution.as_str());
        let files = [module, ("meter.qli", meter)];
        check(estimate, &files, &words);
        check_distribution(direct, &files, &outcomes(success));

        // The two phase peaks alone can survive a missing preparation.
        // Select the single-step branch before the inverse QFT. For
        // A = H P H, G A|0> = A^3|0> up to phase. Unprepare it and
        // measure the target instead of discarding it.
        let branch = meter
            .replacen("h(init0())", "x(init0())", 1)
            .replace("h(init0())", "init0()");
        let probe = estimate.replace("-> ((Bit, Bit), Bit)", "-> Bit").replace(
            "discard(target);\n    reading",
            "measure_z(adjoint(power(prepare, 3))(target))",
        );
        check(&probe, &[module, ("meter.qli", &branch)], &["0"]);
    }
}
