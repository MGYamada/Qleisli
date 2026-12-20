// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
//! Shared Qleisli frontend and native-client interfaces for the qlirgo toolchain.
//!
//! Parsing, documentation and formatting operate on source syntax. Accepted
//! programs come from the matching native Lean checker selected by the caller.
//! Reference simulation consumes an accepted program.

pub mod contract;
pub mod edition;
pub mod frontend;
pub mod interchange;
pub mod ir;
pub mod qrate_graph;
pub mod sim;

// Shared runtime implementation needed by the checked frontend and native
// client. These modules are outside the companion's supported interface.
#[doc(hidden)]
pub mod exact_scalar;
#[doc(hidden)]
pub mod interop;

#[path = "bin/qleisli/digest.rs"]
mod digest;

pub use interchange::native::AcceptedProgram;
