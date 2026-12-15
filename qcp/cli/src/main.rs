// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

fn main() -> std::process::ExitCode {
    let mut args = std::env::args_os().skip(1).collect::<Vec<_>>();
    if args.is_empty() {
        args.push("--help".into());
    }
    qleisli::analysis::commands::profile(&args)
}
