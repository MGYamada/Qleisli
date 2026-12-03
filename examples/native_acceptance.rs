//! Replay the native artifact-to-handle route and emit a versioned outcome.
//! Usage: native_acceptance [--paradigm=R_3|--paradigm=R_infty|--r3-inclusion] KERNEL ARTIFACT [REQUEST]
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use qleisli::interchange::native::{AdmissionFailure, CoefficientParadigm, Kernel, Proposal};
use std::process::ExitCode;

const OUTCOME: &str = "qleisli.native-acceptance-outcome 1\t4";

fn infrastructure(code: &str, error: impl std::fmt::Display) -> ExitCode {
    println!("{OUTCOME}\tinfrastructure\t{code}");
    eprintln!("{error}");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let (args, paradigm, inclusion) = match args.first().and_then(|argument| argument.to_str()) {
        Some("--paradigm=R_3") => (&args[1..], Some(CoefficientParadigm::R3), false),
        Some("--paradigm=R_infty") => (&args[1..], Some(CoefficientParadigm::RInfinity), false),
        Some("--r3-inclusion") => (&args[1..], Some(CoefficientParadigm::R3), true),
        _ => (&args[..], None, false),
    };
    if !(2..=3).contains(&args.len()) {
        return infrastructure(
            "usage",
            "usage: native_acceptance [--paradigm=R_3|--paradigm=R_infty|--r3-inclusion] KERNEL ARTIFACT [REQUEST]",
        );
    }
    let bytes = match std::fs::read(&args[1]) {
        Ok(bytes) => bytes,
        Err(error) => return infrastructure("io", error),
    };
    let request = match args.get(2).map(std::fs::read).transpose() {
        Ok(bytes) => bytes,
        Err(error) => return infrastructure("io", error),
    };
    let proposal = match Proposal::new(&bytes, request.as_deref()) {
        Ok(proposal) => proposal,
        Err(error) if bytes.is_empty() || request.as_deref().is_some_and(<[u8]>::is_empty) => {
            println!("{OUTCOME}\tproposal-bound\t{}", error.code);
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
        Err(error) => return infrastructure(error.code, &error),
    };
    let kernel = Kernel::new(&args[0], qleisli::edition::Edition::E2026);
    let admission = match paradigm {
        Some(domain) => kernel.clone().with_coefficient_paradigm(domain),
        None => kernel.clone(),
    };
    match admission.accept_with_provenance(&proposal) {
        Ok(source) => {
            if source.artifact() != proposal.artifact() || source.request() != proposal.request() {
                return infrastructure(
                    "kernel",
                    "admission changed the original artifact or request",
                );
            }
            if paradigm.is_some() && source.coefficient_paradigm() != paradigm {
                return infrastructure(
                    "kernel",
                    "admission returned a different coefficient domain",
                );
            }
            if inclusion {
                let checked = match kernel.check_r3_inclusion(&source) {
                    Ok(checked) => checked,
                    Err(error) => return infrastructure(error.code, &error),
                };
                let target = checked.program();
                if target.coefficient_paradigm() != Some(CoefficientParadigm::RInfinity)
                    || target.coefficient_inclusion_source() != Some(CoefficientParadigm::R3)
                    || source.artifact() != target.artifact()
                    || source.request() != target.request()
                    || !std::ptr::eq(source.raw(), target.raw())
                {
                    return infrastructure(
                        "kernel",
                        "inclusion changed the binding of the accepted program",
                    );
                }
            }
            println!("{OUTCOME}\tnative-accept");
            ExitCode::SUCCESS
        }
        Err(AdmissionFailure::NativeRejection { code, diagnostic }) => {
            println!("{OUTCOME}\tnative-rejection\t{code}\t{}", diagnostic.code);
            eprintln!("{diagnostic}");
            ExitCode::FAILURE
        }
        Err(AdmissionFailure::Infrastructure(error)) => infrastructure(error.code, &error),
    }
}
