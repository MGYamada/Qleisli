// Local probe of the repository's unchanged search functions. No execution or acceptance path.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use std::io::Write;

// Standalone adapters for the private JSON reader and proposal constructor.
// Match the 8-bit dense bound used to size its parse allowance.
mod contract {
    pub mod exact {
        pub const MAX_MATRIX_DIMENSION: usize = 1 << 8;
    }
}
struct Error {
    message: String,
}
impl Error {
    fn format(msg: impl Into<String>) -> Self {
        Error {
            message: msg.into(),
        }
    }
    fn limit(msg: impl Into<String>) -> Self {
        Error {
            message: msg.into(),
        }
    }
}
type Result<T> = std::result::Result<T, String>;
#[path = "probe_json.rs"]
mod interchange;
use interchange::json;
use json::Value;

fn string(s: impl Into<String>) -> Value {
    Value::String(s.into())
}
fn number(n: usize) -> Value {
    Value::Number(n as u64)
}
fn proposal(index: usize, step: Value) -> Value {
    Value::object([
        ("action", string("inverse")),
        ("occurrence", number(index)),
        ("operation", step),
    ])
}
#[path = "../../../src/analysis/uncompute/search.rs"]
mod search;
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [method, name] = args.as_slice() else {
        return Err("expected --method=baseline or --method=codex and one case".into());
    };
    let bytes: &[u8] = match name.as_str() {
        "phase_first" => include_bytes!("phase_first.json"),
        "reverse" => include_bytes!("reverse.json"),
        "masked" => include_bytes!("masked.json"),
        _ => return Err("unknown probe".into()),
    };
    let goal = json::parse(bytes).map_err(|e| e.message)?;
    let (candidate, api) = match method.as_str() {
        "--method=baseline" => (search::baseline(&goal)?, Value::Null),
        "--method=codex" => search::codex(&goal)?,
        _ => return Err("unknown method".into()),
    };
    let result = Value::object([("candidate", candidate), ("api", api)]);
    std::io::stdout()
        .write_all(&search::encode(&result)?)
        .map_err(|e| e.to_string())
}
