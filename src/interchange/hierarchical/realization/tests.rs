// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use super::*;
use crate::edition::Edition;
use crate::frontend::compile::ParsedProgram;
use crate::interchange::verification_trace;

#[test]
fn realization_response_rejects_relabeling_and_out_of_budget_counts() {
    let paradigm = CoefficientParadigm::RInfinity;
    let limits = GateCounts {
        gates: 2,
        t_gates: 1,
    };
    let fields = ["R_infty", TARGET_PROFILE, "123", "1", "2", "1"];
    assert_eq!(
        parse_counts(&fields, paradigm, limits).unwrap(),
        (123, 1, limits)
    );
    for (index, value) in [
        (0, "R_3"),
        (1, "other-profile"),
        (2, "0123"),
        (3, "0"),
        (4, "3"),
        (5, "2"),
    ] {
        let mut changed = fields;
        changed[index] = value;
        assert_eq!(
            parse_counts(&changed, paradigm, limits).unwrap_err().code,
            "format"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn exact_openqasm_realization_binds_the_actual_gate_word_and_counts() {
    let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
    let admit = |text: &str, paradigm| {
        let proposed = ParsedProgram::parse(Edition::E2026, [("main".into(), text.into())].into())
            .unwrap()
            .instantiate("main::turn", Default::default(), Default::default())
            .unwrap()
            .elaborate_with_sparse_phases()
            .unwrap()
            .lower()
            .unwrap();
        kernel
            .check_against_native_in_paradigm(
                proposed.payload(),
                proposed.comparison_request(),
                paradigm,
            )
            .unwrap()
    };
    let phase = include_str!(
        "../../../../tests/fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/phase.qli"
    );
    let one = include_bytes!(
        "../../../../tests/fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/s.qasm"
    );
    let two = include_bytes!(
        "../../../../tests/fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/tt.qasm"
    );
    let small = GateCounts {
        gates: 1,
        t_gates: 0,
    };
    let larger = GateCounts {
        gates: 2,
        t_gates: 2,
    };
    let mut source = admit(phase, CoefficientParadigm::RInfinity);
    let (result, trace) = verification_trace::capture(|| {
        kernel.check_openqasm_gate_realization_native(&source, one, small)
    });
    let checked = result.unwrap();
    assert!(std::ptr::eq(checked.source(), &source));
    assert_eq!(checked.target(), one);
    assert_eq!(checked.target_profile(), TARGET_PROFILE);
    assert_eq!(checked.paradigm(), CoefficientParadigm::RInfinity);
    assert_eq!(checked.limits(), small);
    assert_eq!(checked.counts(), small);
    assert_eq!(checked.wires(), 1);
    assert_eq!(trace.requests.len(), 1);
    assert_eq!(trace.requests[0].obligation, "--hierarchy-openqasm-check");
    assert_eq!(trace.requests[0].decision, "realization-checked");
    assert_eq!(
        kernel
            .check_openqasm_gate_realization_native(&source, two, small)
            .unwrap_err()
            .code,
        "contract"
    );
    assert_eq!(
        kernel
            .check_openqasm_gate_realization_native(
                &source,
                two,
                GateCounts {
                    gates: 2,
                    t_gates: 1
                }
            )
            .unwrap_err()
            .code,
        "contract"
    );
    let replacement = kernel
        .check_openqasm_gate_realization_native(&source, two, larger)
        .unwrap();
    assert_eq!(replacement.target(), two);
    assert_eq!(replacement.counts(), larger);

    let restricted = admit(phase, CoefficientParadigm::R3);
    let result = kernel
        .check_openqasm_gate_realization_native(&restricted, one, small)
        .unwrap();
    assert_eq!(result.counts(), small);
    assert_eq!(result.paradigm(), CoefficientParadigm::R3);

    let shifted = include_bytes!(
        "../../../../tests/fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/global-shift.qasm"
    );
    assert_eq!(
        kernel
            .check_openqasm_gate_realization_native(
                &source,
                shifted,
                GateCounts {
                    gates: 5,
                    t_gates: 0
                }
            )
            .unwrap_err()
            .code,
        "contract"
    );

    let controlled = include_str!(
        "../../../../tests/fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/controlled.qli"
    );
    let pair = admit(controlled, CoefficientParadigm::R3);
    let forward = include_bytes!(
        "../../../../tests/fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/cx.qasm"
    );
    let reversed = include_bytes!(
        "../../../../tests/fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/reversed.qasm"
    );
    assert_eq!(
        kernel
            .check_openqasm_gate_realization_native(&pair, forward, small)
            .unwrap()
            .wires(),
        2
    );
    assert_eq!(
        kernel
            .check_openqasm_gate_realization_native(&pair, reversed, small)
            .unwrap_err()
            .code,
        "contract"
    );

    let wide = include_str!(
        "../../../../tests/fixtures/authoring_sessions/openqasm-exact-realization-v031/attempt-01/wide.qli"
    );
    let wide = admit(wide, CoefficientParadigm::RInfinity);
    assert_eq!(
        kernel
            .check_openqasm_gate_realization_native(&wide, one, small)
            .unwrap_err()
            .code,
        "contract"
    );
    source.execution = wide.execution;
    assert_eq!(
        kernel
            .check_openqasm_gate_realization_native(&source, one, small)
            .unwrap_err()
            .code,
        "decoded_view"
    );
}
