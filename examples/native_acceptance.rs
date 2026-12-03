//! Replay the native artifact-to-handle route and emit a versioned outcome.
//! Usage: native_acceptance KERNEL ARTIFACT [REQUEST]
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use qleisli::interchange::native::{AdmissionFailure, Kernel, Proposal};
use std::process::ExitCode;

const OUTCOME: &str = "qleisli.native-acceptance-outcome 1\t4";

fn infrastructure(code: &str, error: impl std::fmt::Display) -> ExitCode {
    println!("{OUTCOME}\tinfrastructure\t{code}");
    eprintln!("{error}");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if !(2..=3).contains(&args.len()) {
        return infrastructure(
            "usage",
            "usage: native_acceptance KERNEL ARTIFACT [REQUEST]",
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
    match Kernel::new(&args[0], qleisli::edition::Edition::E2026).accept_with_provenance(&proposal)
    {
        Ok(_) => {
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
