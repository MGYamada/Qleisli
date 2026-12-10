// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
//! Owned GMP 6.3.0 integers behind a private C ABI.

// The crate's only `unsafe` allowance (`scripts/check_gmp_boundary.py`).
#[allow(unsafe_code)]
mod ffi;

pub use ffi::{CanonicalDigits, Integer};
#[cfg(feature = "allocation-counts")]
pub use ffi::{counts, reset_counts};
