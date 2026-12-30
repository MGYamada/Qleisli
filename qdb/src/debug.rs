//! QDB binds a finite claim to the actual checked implementation. The model
//! receives only a bounded word. It never supplies the goal or a proof term.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::{
    commands::{Failure, Report, identity, string},
    hierarchy,
    straight::{Circuit, Kind, Profile},
};
use crate::{
    digest::sha256,
    edition::Edition,
    frontend::{
        compile::ParsedProgram,
        project::{Project, RootCommand, SourcePolicy},
    },
    interchange::{
        hierarchical,
        json::{self, Value},
        native::{CoefficientParadigm, Kernel},
    },
};
use std::{
    collections::BTreeMap,
    ffi::OsString,
    io::{Read, Write},
    path::Path,
    process::{Command, Stdio},
};

#[path = "obligation.rs"]
mod obligation;

pub(super) fn usage() -> &'static str {
    "Usage: qleisli debug <source-root> --entry=MODULE::FUNCTION [--nat=NAME=N]... --claim=I|Z [options]
       qleisli debug <source-root> --qlt-report=FILE --case=ID [--qrate] [--doc] [--format=json]
       qleisli debug --artifact=FILE --request=FILE --edition=2026 --claim=I|Z [options]
Experimental QDB. Options: --format=json --lean-kernel=PATH --qptl=DIR --expect-obligation=SHA256
  --exact [--replay=REPORT] compares ordered entries offline. Add --qptl=DIR for Lean replay.
  --method=direct|enumerate | --replay=REPORT | --thinking --codex=ABSOLUTE_PATH
Only --thinking starts live gpt-6-luna proposal search. Without --exact or --qptl, report the reconstructed obligation only."
}
fn invalid() -> Failure {
    Failure("usage", usage().into())
}
fn io(_: std::io::Error) -> Failure {
    Failure(
        "io",
        "could not read bounded QDB input or run proof worker".into(),
    )
}
fn read(path: &Path) -> Result<Vec<u8>, Failure> {
    let mut bytes = vec![];
    std::fs::File::open(path)
        .map_err(io)?
        .take(json::MAX_BYTES as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(io)?;
    if bytes.len() > json::MAX_BYTES {
        return Err(super::Error::WorkLimit.into());
    }
    Ok(bytes)
}

fn word(c: &Circuit) -> Result<Vec<String>, Failure> {
    let width = c.layout.len();
    let mut out = vec![];
    let mut pending = vec!["I"; width];
    for g in &c.gates {
        if !matches!(g.kind, Kind::H | Kind::X | Kind::Z) {
            return Err(Failure(
                "unsupported",
                "QPTL profile requires I, H, X or Z".into(),
            ));
        }
        if pending[g.wire] != "I" {
            out.push(pending.concat());
            pending.fill("I");
        }
        pending[g.wire] = g.kind.name();
        if g.end || !pending.contains(&"I") {
            out.push(pending.concat());
            pending.fill("I");
        }
    }
    if out.is_empty() || pending.iter().any(|v| *v != "I") {
        out.push(pending.concat());
    }
    // Matrix products put the first operation at the right.
    out.reverse();
    if out.len() * 2 * width > 8192 {
        return Err(super::Error::WorkLimit.into());
    }
    Ok(out)
}

fn numerical(args: &[OsString]) -> Result<Report, Failure> {
    let mut forwarded = vec![];
    let mut case = None;
    let mut report = None;
    for arg in args {
        let text = arg.to_str().ok_or_else(invalid)?;
        if let Some(v) = text.strip_prefix("--case=") {
            if case.replace(v).is_some() {
                return Err(invalid());
            }
        } else if let Some(v) = text.strip_prefix("--qlt-report=") {
            if report.replace(v).is_some() {
                return Err(invalid());
            }
        } else {
            forwarded.push(arg.clone());
        }
    }
    let id = case.ok_or_else(invalid)?;
    let previous = json::parse(&read(Path::new(report.ok_or_else(invalid)?))?)?;
    if previous.field("tool")?.text()? != "qlt" {
        return Err(invalid());
    }
    let select = |data: &Value| -> Result<Option<Value>, Failure> {
        let mut found = None;
        for row in data.field("cases")?.array()? {
            if row.field("case_id")?.text()? == id {
                if found.is_some() {
                    return Err(Failure(
                        "invalid_case",
                        "duplicate case ID in the QLT report".into(),
                    ));
                }
                found = Some(row.clone());
            }
        }
        Ok(found)
    };
    let expected = select(previous.field("result")?)?.ok_or_else(|| {
        Failure(
            "invalid_case",
            "the selected case is not in this QLT report".into(),
        )
    })?;
    if expected.field("outcome")?.text()? != "mismatch" {
        return Err(Failure(
            "invalid_case",
            "the selected case is not a mismatch".into(),
        ));
    }
    if expected.field("assurance")?.text()? == "exact_comparison" {
        return Err(Failure("unsupported",
            "an exact mismatch has no numerical replay. Use `debug --entry=MODULE::FUNCTION --claim=I|Z` for supported exact claims.".into()));
    }
    if expected.field("qdb_handoff")? == &Value::Null {
        return Err(Failure(
            "invalid_case",
            "the selected case has no numerical handoff".into(),
        ));
    }
    let actual = select(&super::commands::rerun_tests(&forwarded)?.data)?
        .ok_or(super::Error::StaleSubject)?;
    if expected != actual {
        return Err(super::Error::StaleSubject.into());
    }
    Ok(Report {
        ok: true,
        summary: format!(
            "Reproduced numerical mismatch {id}: {}\n",
            actual.field("message")?.text()?
        ),
        data: Value::object([
            ("status", string("reproduced_numerical_mismatch")),
            ("case", actual),
        ]),
    })
}

pub(super) fn execute(args: &[OsString]) -> Result<Report, Failure> {
    if args
        .iter()
        .any(|a| a.to_str().is_some_and(|s| s.starts_with("--qlt-report=")))
    {
        return numerical(args);
    }
    let mut options = BTreeMap::new();
    let mut flags = std::collections::BTreeSet::new();
    let mut nat = BTreeMap::new();
    let mut root = None;
    for arg in args {
        let arg = arg.to_str().ok_or_else(invalid)?;
        if let Some(pair) = arg.strip_prefix("--nat=") {
            let (k, v) = pair.split_once('=').ok_or_else(invalid)?;
            if k.is_empty()
                || nat
                    .insert(k.to_owned(), v.parse().map_err(|_| invalid())?)
                    .is_some()
            {
                return Err(invalid());
            }
        } else if matches!(arg, "--thinking" | "--exact" | "--format=json") {
            if !flags.insert(arg) {
                return Err(invalid());
            }
        } else if let Some((k, v)) = arg.strip_prefix("--").and_then(|a| a.split_once('=')) {
            if v.is_empty() || options.insert(k, v).is_some() {
                return Err(invalid());
            }
        } else if arg.starts_with('-') || root.replace(Path::new(arg)).is_some() {
            return Err(invalid());
        }
    }
    let claim = options
        .remove("claim")
        .filter(|v| matches!(*v, "I" | "Z"))
        .ok_or_else(invalid)?;
    let exact = flags.contains("--exact");
    let live = flags.contains("--thinking");
    let qptl = options.remove("qptl");
    let codex = options.remove("codex");
    let expected = options.remove("expect-obligation");
    let replay = options.remove("replay");
    let method = options.remove("method");
    if live != codex.is_some()
        || (live as usize + replay.is_some() as usize + method.is_some() as usize) > 1
        || (exact && (live || method.is_some()))
        || (!exact && (live || replay.is_some() || method.is_some()) && qptl.is_none())
        || method.is_some_and(|m| !matches!(m, "direct" | "enumerate"))
    {
        return Err(invalid());
    }
    let path = Kernel::select_executable(options.remove("lean-kernel").map(Path::new))?;
    let paradigm = CoefficientParadigm::R3;
    let (checked, subject, source_map) = if let Some(dir) = root {
        let entry = options.remove("entry").ok_or_else(invalid)?;
        let project =
            Project::load_detailed_with_policy(dir, SourcePolicy::default()).map_err(|e| {
                Failure::load(
                    e.into_diagnostic_for(RootCommand::Entry {
                        entry,
                        claim: Some(claim),
                    }),
                    dir,
                )
            })?;
        let program = ParsedProgram::from_project(&project)?.for_entry_checks();
        let selection = program
            .instantiate(entry, nat, BTreeMap::new())
            .map_err(|e| Failure::selection(e, &program, &project, entry, Some(claim)))?;
        let ((checked, id, ..), source) =
            hierarchy::checked_source(&selection, &path, &project.root, paradigm)?;
        let source_map = if exact {
            obligation::source_map(&source, &project.root)?
        } else {
            Value::Null
        };
        (checked, identity(&id), source_map)
    } else {
        if !nat.is_empty() || options.remove("edition") != Some("2026") {
            return Err(invalid());
        }
        let bytes = read(Path::new(options.remove("artifact").ok_or_else(invalid)?))?;
        let request = read(Path::new(options.remove("request").ok_or_else(invalid)?))?;
        let checked = hierarchical::Kernel::new(&path, Edition::E2026)
            .check_against_native_in_paradigm(&bytes, &request, paradigm)?;
        let subject = Value::object([
            ("artifact_sha256", string(sha256(checked.payload()))),
            ("native_request_sha256", string(sha256(&request))),
            ("edition", string("2026")),
            ("compiler_release", string(env!("CARGO_PKG_VERSION"))),
            ("coefficient_paradigm", string("R_3")),
            ("source_map", Value::Null),
        ]);
        (checked, subject, Value::Null)
    };
    if !options.is_empty() {
        return Err(invalid());
    }
    let profile = if exact {
        Profile::OrderedOutputs
    } else {
        Profile::FixedOutputs
    };
    let c = Circuit::decode(&checked, profile)?;
    let width = c.layout.len();
    if width != 1 && claim != "I" {
        return Err(invalid());
    }
    let layers = word(&c)?;
    if exact {
        let job = obligation::Job {
            native: &path,
            qptl,
            expected,
            replay,
        };
        return job.run(&checked, subject, source_map, claim, &c.layout, &layers);
    }
    let nodes = layers.len() * 2 * width;
    let obligation = Value::object([
        ("subject", subject),
        ("claim", string(claim)),
        ("width", Value::Number(width as u64)),
        ("assumptions", Value::Array(vec![])),
        ("phase", string("exact")),
        ("axis_order", string("low_first")),
        (
            "matrix_product",
            Value::Array(layers.into_iter().map(string).collect()),
        ),
        ("nodes", Value::Number(nodes as u64)),
        ("binding", string("qdb.hierarchy.v1")),
    ]);
    let digest = sha256(&json::encode(&obligation)?);
    // A comparison must stop before invoking a provider if a checked input,
    // request, specialization, or requested equality changed since its control.
    if expected.is_some_and(|value| value != digest) {
        return Err(super::Error::StaleSubject.into());
    }
    let Some(dir) = qptl else {
        return Ok(Report {
            ok: true,
            summary: format!(
                "Experimental QDB: {digest} ({nodes} nodes), proof environment unavailable; inconclusive\n"
            ),
            data: Value::object([
                ("status", string("inconclusive")),
                ("obligation", obligation),
                ("obligation_sha256", string(digest)),
            ]),
        });
    };
    let mode = if live {
        "live"
    } else if replay.is_some() {
        "replay"
    } else {
        method.unwrap_or("direct")
    };
    let input = Value::object([
        ("native", string(path.to_str().ok_or_else(invalid)?)),
        ("pin", json::parse(include_bytes!("../macos-arm64.json"))?),
        ("worker_sha256", string(sha256(WORKER.as_bytes()))),
        ("obligation", obligation),
        ("obligation_sha256", string(&digest)),
        ("mode", string(mode)),
        ("qptl", string(dir)),
        ("codex", string(codex.unwrap_or(""))),
        (
            "replay",
            match replay {
                None => Value::Null,
                Some(p) => json::parse(&read(Path::new(p))?)?,
            },
        ),
    ]);
    let data = worker(&input, WORKER)?;
    if data.field("obligation_sha256")?.text()? != digest {
        return Err(super::Error::StaleSubject.into());
    }
    let status = data.field("status")?.text()?;
    let reason = data.field("reason")?.text()?;
    let ok = matches!(status, "proved" | "counterexample");
    // The independent entry check can find a witness even after the
    // proposal decoder refused a malformed selection. It cannot certify
    // that the requested replay took place.
    if ok && mode == "replay" && !reproduced(input.field("replay")?, &data) {
        return Err(Failure(
            "invalid_replay",
            format!("could not reproduce the recorded evidence ({reason})"),
        ));
    }
    let mut summary = format!("Experimental QDB {mode}: {status} ({reason}, {digest})\n");
    if let Ok(w) = data.field("witness") {
        summary.push_str(&format!(
            "entry ({},{}): {} versus {}\n",
            w.field("row")?.number()?,
            w.field("column")?.number()?,
            w.field("actual")?.text()?,
            w.field("expected")?.text()?
        ));
    }
    Ok(Report { ok, summary, data })
}

fn reproduced(prior: &Value, result: &Value) -> bool {
    let Ok(expected) = prior.field("result") else {
        return false;
    };
    matches!(expected.field("evidence"), Ok(Value::Object(_)))
        && ["status", "reason", "evidence", "axioms", "witness"]
            .iter()
            .all(|key| result.field(key).ok() == expected.field(key).ok())
}

const WORKER: &str = concat!(
    include_str!("../environment.py"),
    "\n",
    include_str!("../search.py"),
    "\n",
    include_str!("../proof.py"),
    "\n",
    include_str!("../provider.py"),
    "\n",
    include_str!("../worker.py")
);
fn worker(input: &Value, script: &str) -> Result<Value, Failure> {
    let mut child = Command::new("python3")
        .args(["-I", "-S", "-c", script])
        .env_remove("CODEX_API_KEY")
        .env_remove("OPENAI_API_KEY")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(io)?;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(&json::encode(input)?)
        .map_err(io)?;
    let result = child.wait_with_output().map_err(io)?;
    if !result.status.success() {
        return Err(Failure(
            "worker",
            "QPTL worker unavailable or failed".into(),
        ));
    }
    Ok(json::parse(&result.stdout)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_independent_counterexample_cannot_complete_a_rejected_replay() {
        let prior = json::parse(br#"{"result":{"evidence":{"proposal":"abstain"}}}"#).unwrap();
        let rejected = json::parse(
            br#"{"status":"counterexample","reason":"invalid_proposal","witness":{"row":0}}"#,
        )
        .unwrap();
        let changed = json::parse(br#"{"evidence":{"proposal":"unitary_equiv"}}"#).unwrap();
        assert!(!reproduced(&prior, &rejected));
        assert!(!reproduced(&prior, &changed));
        assert!(reproduced(&prior, prior.field("result").unwrap()));
    }

    #[test]
    fn a_matching_proposal_cannot_certify_a_different_conclusion() {
        let original = json::parse(
            br#"{"status":"counterexample","reason":"abstained","witness":{"row":0},"evidence":{"proposal":"abstain"}}"#,
        )
        .unwrap();
        let prior = Value::object([("result", original.clone())]);
        assert!(reproduced(&prior, &original));
        for change in [
            r#"{"status":"proved","reason":"kernel_checked","evidence":{"proposal":"abstain"}}"#,
            r#"{"status":"counterexample","reason":"abstained","witness":{"row":1},"evidence":{"proposal":"abstain"}}"#,
            r#"{"status":"counterexample","reason":"proof_failed","witness":{"row":0},"evidence":{"proposal":"abstain"}}"#,
            r#"{"status":"counterexample","reason":"abstained","witness":{"row":0},"evidence":{"proposal":"abstain"},"axioms":[]}"#,
        ] {
            assert!(!reproduced(
                &prior,
                &json::parse(change.as_bytes()).unwrap()
            ));
        }
    }
}
