//! Experimental, untrusted local-exit proposals. Only fresh native decisions execute.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
mod capture;
mod search;
mod verify;

use super::{CheckedSubject, Identity};
use crate::{
    AcceptedProgram,
    digest::sha256,
    frontend::project::{Project, SourcePolicy},
    interchange::{
        json::{self, Value},
        native::Kernel,
    },
    sim::{SimulationLimits, run_closed},
};
use search::encode;
use std::{
    ffi::OsString,
    io::{Read, Write},
    path::Path,
    process::ExitCode,
};
type Result<T> = std::result::Result<T, String>;
fn string(s: impl Into<String>) -> Value {
    Value::String(s.into())
}

fn number(n: usize) -> Value {
    Value::Number(n as u64)
}

fn compute(n: usize) -> &'static str {
    if n == 1 { "cnot" } else { "toffoli" }
}

fn goal(n: usize) -> Value {
    Value::object([
        ("width", number(n)),
        ("scratch", number(n)),
        ("initial", number(0)),
        (
            "word",
            Value::Array(vec![operation(compute(n), 0..=n), operation("z", n..=n)]),
        ),
        ("logical", string(if n == 1 { "Z" } else { "CZ" })),
    ])
}

fn operation(gate: &str, axes: impl Iterator<Item = usize>) -> Value {
    Value::object([
        ("gate", string(gate)),
        ("axes", Value::Array(axes.map(number).collect())),
    ])
}

fn proposal(index: usize, step: Value) -> Value {
    Value::object([
        ("action", string("inverse")),
        ("occurrence", number(index)),
        ("operation", step),
    ])
}

/// Run explicit, experimental local-exit search or offline replay.
pub fn uncompute(args: &[OsString]) -> ExitCode {
    match command(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("qRAII unresolved: {}", e.escape_debug());
            ExitCode::FAILURE
        }
    }
}
const FORMAT: &str = "qleisli.qraii.v1";
const LIMIT: u64 = 16384;
const USAGE: &str = "Experimental qRAII (one fresh local, explicit apply_contract)
  qleisli think uncompute ROOT --method=baseline --out=PATH
  qleisli think uncompute ROOT --method=codex --codex=/opt/homebrew/bin/codex --model=gpt-6-luna --out=PATH
  qleisli run ROOT --qraii=PATH
Only the explicit Codex command launches the pinned online provider once.
Outputs must be new files. Replay always rechecks the original project offline.";

fn read_plan(path: &str, problem: &Value) -> Result<Value> {
    let mut bytes = vec![];
    if !std::fs::metadata(path)
        .map_err(|e| e.to_string())?
        .is_file()
    {
        return Err("expected a regular proposal file".into());
    }
    let file = std::fs::File::open(path).map_err(|e| e.to_string())?;
    if !file.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err("expected a regular proposal file".into());
    }
    file.take(LIMIT + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 > LIMIT {
        return Err("oversize proposal".into());
    }
    let file = json::parse(&bytes).map_err(|e| e.message)?;
    file.fields(&["format", "problem", "candidate", "evidence"])
        .map_err(|e| e.message)?;
    if file.field("format").map_err(|e| e.message)? != &string(FORMAT) {
        return Err("unsupported qRAII version".into());
    }
    let prior = file.field("problem").map_err(|e| e.message)?;
    for key in [
        "dependencies_sha256",
        "specification",
        "specification_sha256",
        "implementation",
        "goal",
        "allocation",
        "compute",
        "phase",
        "local",
        "data",
        "exit",
        "contract",
        "source_sha256",
    ] {
        if prior.field(key).ok() != problem.field(key).ok() {
            return Err(format!("stale problem field {key}"));
        }
    }
    if prior != problem {
        return Err("stale or malformed problem".into());
    }
    Ok(file)
}

fn command(args: &[OsString]) -> Result<()> {
    let args = args
        .iter()
        .map(|s| s.to_str().ok_or("expected UTF-8 arguments"))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let (root, method, path) = match args.as_slice() {
        ["think", "--help"] | ["think", "uncompute", "--help"] => {
            return writeln!(std::io::stdout(), "{USAGE}").map_err(|e| e.to_string());
        }
        ["think", "uncompute", root, "--method=baseline", out] => {
            (*root, Some("baseline"), out.strip_prefix("--out="))
        }
        [
            "think",
            "uncompute",
            root,
            "--method=codex",
            "--codex=/opt/homebrew/bin/codex",
            "--model=gpt-6-luna",
            out,
        ] => (*root, Some("codex"), out.strip_prefix("--out=")),
        ["run", root, file] => (*root, None, file.strip_prefix("--qraii=")),
        _ => return Err(USAGE.into()),
    };
    let path = path.filter(|s| !s.is_empty()).ok_or(USAGE)?;
    if method.is_some() && Path::new(path).try_exists().map_err(|e| e.to_string())? {
        return Err("output already exists".into());
    }
    let start = std::time::Instant::now();
    let project = Project::load_with_policy(Path::new(root), SourcePolicy::default())
        .map_err(|e| e.message)?;
    let k = Kernel::selected(project.edition()).map_err(|e| e.message)?;
    let capture = capture::capture(project, &k)?;
    let replay = if method.is_none() {
        Some(read_plan(path, &capture.problem)?)
    } else {
        None
    };
    let plan = verify::prepare(&capture, &k)?;
    let goal = capture.problem.field("goal").map_err(|e| e.message)?;
    let (candidate, api) = match (method, &replay) {
        (None, Some(file)) => (
            file.field("candidate").map_err(|e| e.message)?.clone(),
            Value::Null,
        ),
        (Some("baseline"), None) => (
            search::baseline(goal)?,
            Value::object([("launches", number(0)), ("estimated_nanousd", number(0))]),
        ),
        (Some("codex"), None) => search::codex(goal)?,
        _ => return Err(USAGE.into()),
    };
    let (program, evidence) = plan.check(&capture, &k, &candidate).map_err(|e| {
        format!(
            "{e}, attempts=1, usage={}",
            String::from_utf8_lossy(&encode(&api).unwrap_or_default())
        )
    })?;
    if let Some(file) = replay {
        if file.field("evidence").map_err(|e| e.message)? != &evidence {
            return Err("stale evidence for completed circuit".into());
        }
        for (bits, p) in
            run_closed(&program, SimulationLimits::default()).map_err(|e| format!("{e:?}"))?
        {
            let label: String = bits
                .into_iter()
                .map(|b| if b { '1' } else { '0' })
                .collect();
            let label = if label.is_empty() { "()" } else { &label };
            writeln!(std::io::stdout(), "{label}: {p:.12e}").map_err(|e| e.to_string())?;
        }
    } else {
        let result = Value::object([
            ("format", string(FORMAT)),
            ("problem", capture.problem),
            ("candidate", candidate),
            ("evidence", evidence),
        ]);
        let bytes = encode(&result)?;
        if bytes.len() as u64 > LIMIT {
            return Err("oversize proposal".into());
        }
        std::fs::File::create_new(path)
            .and_then(|mut f| f.write_all(&bytes))
            .map_err(|e| e.to_string())?;
        let report = Value::object([
            ("method", string(method.ok_or(USAGE)?)),
            ("status", string("verified")),
            ("attempts", number(1)),
            ("api", api),
            ("elapsed_ms", number(start.elapsed().as_millis() as usize)),
            ("plan_sha256", string(sha256(&bytes))),
        ]);
        std::io::stdout()
            .write_all(&encode(&report)?)
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
