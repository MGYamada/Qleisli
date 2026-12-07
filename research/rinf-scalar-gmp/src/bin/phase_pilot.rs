// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use qleisli_rinf_gmp_pilot::{Error, MAX_WIRE_BYTES, PhaseScalar, SparseScalar};
use std::fs::File;
use std::io::{self, Read, Write};
use std::process::ExitCode;

fn decode(input: impl Read) -> Result<SparseScalar, Error> {
    let mut bytes = Vec::new();
    input
        .take((MAX_WIRE_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|_| Error::InvalidWire)?;
    SparseScalar::decode_bytes(&bytes)
}

fn phase(args: &[String]) -> Result<Vec<u8>, Error> {
    match args {
        [op, exponent, digits] if op == "construct" => PhaseScalar::from_signed_decimal(
            digits,
            exponent.parse().map_err(|_| Error::InvalidWire)?,
        )?
        .encode_bytes(),
        [op] if op == "wire-profile" => {
            let scalar = decode(io::stdin())?;
            let profile = if scalar.requires_wide_phase() {
                b"wide\n"
            } else {
                b"word\n"
            };
            Ok(profile.to_vec())
        }
        [op] if matches!(op.as_str(), "round-trip" | "conjugate") => {
            let phase = decode(io::stdin())?;
            if op == "conjugate" {
                phase.checked_conj()?.encode_bytes()
            } else {
                phase.encode_bytes()
            }
        }
        [op, left, right] => {
            let operation = match op.as_str() {
                "add" => SparseScalar::checked_add,
                "subtract" => SparseScalar::checked_sub,
                "multiply" => SparseScalar::checked_mul,
                _ => return Err(Error::InvalidWire),
            };
            let left = decode(File::open(left).map_err(|_| Error::InvalidWire)?)?;
            let right = decode(File::open(right).map_err(|_| Error::InvalidWire)?)?;
            operation(&left, &right)?.encode_bytes()
        }
        _ => Err(Error::InvalidWire),
    }
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match phase(&args) {
        Ok(bytes) if io::stdout().write_all(&bytes).is_ok() => ExitCode::SUCCESS,
        Ok(_) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error:?}");
            ExitCode::FAILURE
        }
    }
}
