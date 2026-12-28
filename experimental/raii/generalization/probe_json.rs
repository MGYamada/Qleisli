// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::Error;
type Result<T> = std::result::Result<T, Error>;
#[allow(dead_code)]
#[path = "../../../src/interchange/json.rs"]
pub(super) mod json;
