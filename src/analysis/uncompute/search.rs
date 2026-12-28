//! Untrusted producers. The live worker sees only a small, fixed-alphabet problem.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::*;
use std::process::{Command, Stdio};

// Supply qRAII's schema and prompt to the existing single-launch transport.
// Keep QDB and its archived worker identities unchanged.
const WORKER: &str = concat!(
    include_str!("../../../qdb/environment.py"),
    "\n",
    include_str!("../../../qdb/provider.py"),
    "\n",
    include_str!("provider.py")
);

pub(super) fn encode(v: &Value) -> Result<Vec<u8>> {
    json::encode(v).map_err(|e| e.message)
}

pub(super) fn baseline(goal: &Value) -> Result<Value> {
    let scratch = goal.field("scratch").map_err(|e| e.message)?;
    let word = goal
        .field("word")
        .and_then(Value::array)
        .map_err(|e| e.message)?;
    // Reverse the most recent basis update of this specific owner. Phase
    // operations consume and return it but preserve its computational label.
    for (i, step) in word.iter().enumerate().rev() {
        let gate = step
            .field("gate")
            .and_then(Value::text)
            .map_err(|e| e.message)?;
        let axes = step
            .field("axes")
            .and_then(Value::array)
            .map_err(|e| e.message)?;
        if matches!(gate, "cnot" | "toffoli") && axes.last() == Some(scratch) {
            return Ok(proposal(i, step.clone()));
        }
    }
    Err("no reversible update of this local".into())
}

pub(super) fn codex(goal: &Value) -> Result<(Value, Value)> {
    let mut child = Command::new("python3")
        .args(["-I", "-S", "-c", WORKER])
        .env_remove("CODEX_API_KEY")
        .env_remove("OPENAI_API_KEY")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|_| "Codex worker unavailable")?;
    child
        .stdin
        .take()
        .ok_or("missing worker input")?
        .write_all(&encode(goal)?)
        .map_err(|_| "provider input failed")?;
    let output = child
        .wait_with_output()
        .map_err(|_| "provider unavailable")?;
    if !output.status.success() || output.stdout.len() > 8192 {
        return Err("provider failed or exceeded output limit".into());
    }
    decode(&output.stdout)
}
fn decode(bytes: &[u8]) -> Result<(Value, Value)> {
    let answer = json::parse(bytes).map_err(|_| "invalid provider response")?;
    let status = answer
        .field("status")
        .and_then(Value::text)
        .map_err(|_| "missing provider status")?;
    let api = answer.field("api").map_err(|_| "missing usage report")?;
    if status != "proposed" {
        return Err(format!(
            "Codex {status} {}",
            String::from_utf8_lossy(&encode(api)?)
        ));
    }
    answer
        .fields(&["status", "api", "candidate"])
        .map_err(|_| "invalid response")?;
    let candidate = answer.field("candidate").map_err(|_| "no candidate")?;
    Ok((candidate.clone(), api.clone()))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn proposal_failures_do_not_trigger_a_fallback() {
        for reason in [
            "abstained",
            "usage_limit",
            "invalid_proposal",
            "credential_unavailable",
            "provider_timeout",
        ] {
            let msg = encode(&Value::object([
                ("status", string(reason)),
                ("api", Value::object([("launches", number(1))])),
            ]))
            .unwrap();
            assert!(decode(&msg).unwrap_err().contains(reason));
        }
        assert!(
            decode(br#"{"status":"proposed","api":{},"candidate":{},"candidate":{}}"#).is_err()
        );
    }
}
