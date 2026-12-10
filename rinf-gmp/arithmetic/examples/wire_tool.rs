// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
//! Line-oriented access to the wide codec for `scripts/check_wide_phase_cross.py`.
//!
//! Each input line is one request; wires are hexadecimal. Each output line is
//! `ok <hex>` or `error capacity` / `error invalid`:
//!
//! - `rotation <numerator> <exponent> <0|1>`: a dyadic gate or its adjoint;
//! - `decode <wire>`: decode and re-encode;
//! - `conj <wire>`; `add|sub|mul <left> <right>`.

use qleisli_rinf_gmp::{DyadicRotation, Error, SparseScalar};
use std::io::{self, BufRead, Write};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn unhex(text: &str) -> Result<Vec<u8>, Error> {
    if !text.is_ascii() || text.len() % 2 != 0 {
        return Err(Error::InvalidWire);
    }
    (0..text.len())
        .step_by(2)
        .map(|index| {
            u8::from_str_radix(&text[index..index + 2], 16).map_err(|_| Error::InvalidWire)
        })
        .collect()
}

fn scalar(text: &str) -> Result<SparseScalar, Error> {
    SparseScalar::decode_bytes(&unhex(text)?)
}

fn number<T: std::str::FromStr>(text: &str) -> Result<T, Error> {
    text.parse().map_err(|_| Error::InvalidWire)
}

fn answer(fields: &[&str]) -> Result<Vec<u8>, Error> {
    match fields {
        ["rotation", numerator, exponent, inverse] => {
            let inverse = match *inverse {
                "0" => false,
                "1" => true,
                _ => return Err(Error::InvalidWire),
            };
            DyadicRotation::new(number(numerator)?, number(exponent)?, inverse)?.encode_bytes()
        }
        ["decode", wire] => scalar(wire)?.encode_bytes(),
        ["conj", wire] => scalar(wire)?.checked_conj()?.encode_bytes(),
        ["add", left, right] => scalar(left)?.checked_add(&scalar(right)?)?.encode_bytes(),
        ["sub", left, right] => scalar(left)?.checked_sub(&scalar(right)?)?.encode_bytes(),
        ["mul", left, right] => scalar(left)?.checked_mul(&scalar(right)?)?.encode_bytes(),
        _ => Err(Error::InvalidWire),
    }
}

fn main() -> io::Result<()> {
    let mut output = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line?;
        let fields: Vec<&str> = line.split_whitespace().collect();
        match answer(&fields) {
            Ok(wire) => writeln!(output, "ok {}", hex(&wire))?,
            Err(Error::Capacity) => writeln!(output, "error capacity")?,
            Err(Error::InvalidWire) => writeln!(output, "error invalid")?,
        }
    }
    output.flush()
}
