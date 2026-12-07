// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
#[path = "phase_pilot/checked.rs"]
mod checked;
#[path = "../../../../src/bin/qleisli/digest.rs"]
mod digest;

use qleisli_rinf_gmp_pilot::{Error, MAX_WIRE_BYTES, PhaseScalar, SparseScalar};
use std::fs::File;
use std::io::{self, Read, Write};
use std::process::ExitCode;

fn read_wire(input: impl Read) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::new();
    input
        .take((MAX_WIRE_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|_| Error::InvalidWire)?;
    if bytes.len() > MAX_WIRE_BYTES {
        return Err(Error::Capacity);
    }
    Ok(bytes)
}

struct Operand {
    wire: Vec<u8>,
    scalar: SparseScalar,
}

impl Operand {
    fn read(input: impl Read) -> Result<Self, Error> {
        let wire = read_wire(input)?;
        let scalar = SparseScalar::decode_bytes(&wire)?;
        Ok(Self { wire, scalar })
    }
}

#[derive(Clone, Copy)]
#[repr(u8)]
enum BinaryOperation {
    Add = 2,
    Subtract = 3,
    Multiply = 4,
}

enum Request {
    Construct { digits: String, exponent: u32 },
    Conjugate(Operand),
    Binary(BinaryOperation, Operand, Operand),
}

impl Request {
    fn read(args: &[String]) -> Result<Self, Error> {
        match args {
            [op, exponent, digits] if op == "construct" => {
                let exponent = exponent.parse::<u32>().map_err(|_| Error::InvalidWire)?;
                if digits.len() > MAX_WIRE_BYTES {
                    return Err(Error::Capacity);
                }
                Ok(Self::Construct {
                    digits: digits.clone(),
                    exponent,
                })
            }
            [op] if op == "conjugate" => Ok(Self::Conjugate(Operand::read(io::stdin())?)),
            [op, left, right] => {
                let operation = match op.as_str() {
                    "add" => BinaryOperation::Add,
                    "subtract" => BinaryOperation::Subtract,
                    "multiply" => BinaryOperation::Multiply,
                    _ => return Err(Error::InvalidWire),
                };
                let left = Operand::read(File::open(left).map_err(|_| Error::InvalidWire)?)?;
                let right = Operand::read(File::open(right).map_err(|_| Error::InvalidWire)?)?;
                Ok(Self::Binary(operation, left, right))
            }
            _ => Err(Error::InvalidWire),
        }
    }

    fn compute(&self) -> Result<Vec<u8>, Error> {
        match self {
            Self::Construct { digits, exponent } => {
                PhaseScalar::from_signed_decimal(digits, *exponent)?.encode_bytes()
            }
            Self::Conjugate(input) => input.scalar.checked_conj()?.encode_bytes(),
            Self::Binary(operation, left, right) => {
                let operation = match operation {
                    BinaryOperation::Add => SparseScalar::checked_add,
                    BinaryOperation::Subtract => SparseScalar::checked_sub,
                    BinaryOperation::Multiply => SparseScalar::checked_mul,
                };
                operation(&left.scalar, &right.scalar)?.encode_bytes()
            }
        }
    }

    fn frame(&self, proposed: &[u8]) -> Vec<u8> {
        let exponent_bytes;
        let (operation, left, right) = match self {
            Self::Construct { digits, exponent } => {
                exponent_bytes = exponent.to_le_bytes();
                (0, digits.as_bytes(), exponent_bytes.as_slice())
            }
            Self::Conjugate(input) => (1, input.wire.as_slice(), &[][..]),
            Self::Binary(operation, left, right) => (
                *operation as u8,
                left.wire.as_slice(),
                right.wire.as_slice(),
            ),
        };
        let mut frame = Vec::with_capacity(13 + left.len() + right.len() + proposed.len());
        frame.push(operation);
        for field in [left, right, proposed] {
            frame.extend_from_slice(&(field.len() as u32).to_le_bytes());
        }
        for field in [left, right, proposed] {
            frame.extend_from_slice(field);
        }
        frame
    }
}

fn error_name(error: Error) -> &'static str {
    match error {
        Error::InvalidWire => "InvalidWire",
        Error::Capacity => "Capacity",
    }
}

fn phase(args: &[String]) -> Result<Vec<u8>, &'static str> {
    match args {
        [op, checker, checksum, product, operation @ ..] if op == "--checked" => {
            let request = Request::read(operation).map_err(error_name)?;
            checked::verify(&request, checker, checksum, product)
        }
        [op] if op == "round-trip" || op == "wire-profile" => {
            let input = read_wire(io::stdin()).map_err(error_name)?;
            let scalar = SparseScalar::decode_bytes(&input).map_err(error_name)?;
            if op == "round-trip" {
                return scalar.encode_bytes().map_err(error_name);
            }
            let profile = if scalar.requires_wide_phase() {
                b"wide\n"
            } else {
                b"word\n"
            };
            Ok(profile.to_vec())
        }
        _ => Request::read(args)
            .and_then(|request| request.compute())
            .map_err(error_name),
    }
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match phase(&args) {
        Ok(bytes) if io::stdout().write_all(&bytes).is_ok() => ExitCode::SUCCESS,
        Ok(_) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
