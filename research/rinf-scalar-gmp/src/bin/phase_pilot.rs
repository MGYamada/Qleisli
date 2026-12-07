// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use qleisli_rinf_gmp_pilot::{Error, MAX_WIRE_BYTES, PhaseScalar};
use std::io::{self, Read, Write};
use std::process::ExitCode;

fn phase(args: &[String]) -> Result<PhaseScalar, Error> {
    match args {
        [op, exponent, digits] if op == "construct" => PhaseScalar::from_signed_decimal(
            digits,
            exponent.parse().map_err(|_| Error::InvalidWire)?,
        ),
        [op] if matches!(op.as_str(), "round-trip" | "conjugate") => {
            let mut bytes = Vec::new();
            io::stdin()
                .take((MAX_WIRE_BYTES + 1) as u64)
                .read_to_end(&mut bytes)
                .map_err(|_| Error::InvalidWire)?;
            let phase = PhaseScalar::decode_bytes(&bytes)?;
            if op == "conjugate" {
                phase.conjugate()
            } else {
                Ok(phase)
            }
        }
        _ => Err(Error::InvalidWire),
    }
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match phase(&args).and_then(|value| value.encode_bytes()) {
        Ok(bytes) if io::stdout().write_all(&bytes).is_ok() => ExitCode::SUCCESS,
        Ok(_) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error:?}");
            ExitCode::FAILURE
        }
    }
}
