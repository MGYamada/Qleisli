// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use qleisli::edition::Edition;
use qleisli::frontend::compile::ParsedProgram;
use qleisli::interchange::{hierarchical::Kernel, native::CoefficientParadigm};
use std::{env, fs, path::PathBuf};

fn main() {
    let out = PathBuf::from(env::args_os().nth(1).unwrap());
    let kernel = Kernel::new(env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
    let source = include_str!(
        "../../tests/fixtures/authoring_sessions/qft-phase-gradient-v031/attempt-06/forward.qli"
    );
    for n in 1..=5 {
        let p = ParsedProgram::parse(Edition::E2026, [("main".into(), source.into())].into())
            .unwrap()
            .instantiate(
                "main::forward",
                [("n".into(), n)].into(),
                Default::default(),
            )
            .unwrap()
            .elaborate_with_sparse_phases()
            .unwrap()
            .lower_composition_hierarchy(false)
            .unwrap();
        let receipt = kernel
            .check_against_native_in_paradigm(
                p.payload(),
                p.comparison_request(),
                CoefficientParadigm::RInfinity,
            )
            .unwrap();
        assert_eq!(receipt.payload(), p.pure_graph());
        fs::write(out.join(format!("{n}.json")), p.pure_graph()).unwrap();
        println!(
            "n={n} native structural check, {} bytes",
            p.pure_graph().len()
        );
    }
}
