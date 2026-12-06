//! Private named-QPE framing; candidate structure is never acceptance evidence.
//! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0

use std::collections::BTreeSet;

use super::request::BoundDecoded;
use super::{Error, Result, Value, Writer, decode_request, json, number};

pub(crate) struct QpeDecoded {
    pub provider: BoundDecoded,
    pub bridge: Vec<u8>,
    pub hadamards: BTreeSet<usize>,
}

fn definition_body(definitions: &[Value], index: usize) -> Result<&Value> {
    definitions
        .get(index)
        .ok_or_else(|| Error::format("QPE candidate definition outside table"))?
        .field("body")
}

fn body_of_kind<'a>(definitions: &'a [Value], index: usize, tag: &str) -> Result<&'a Value> {
    let value = definition_body(definitions, index)?;
    if value.field("tag")?.text()? != tag {
        return Err(Error::new(
            "contract",
            "QPE candidate has a different body shape",
        ));
    }
    Ok(value)
}

/// Collect leaf obligations from actual definitions so the host can compare
/// the native response with the packet. Lean checks the complete Fourier word
/// and each leaf's exact action.
fn expected_hadamards(graph: &Value, candidate: &Value, width: usize) -> Result<BTreeSet<usize>> {
    if !(1..=8).contains(&width) {
        return Err(Error::limit("QPE precision requires 1..=8 bits"));
    }
    let phase = candidate.field("hadamards")?.array()?;
    if phase.len() != width {
        return Err(Error::new("contract", "QPE phase Hadamard arity differs"));
    }
    let definitions = graph.field("definitions")?.array()?;
    let mut expected = BTreeSet::new();
    for atom in phase {
        atom.fields(&["index", "interface"])?;
        let index = number(atom.field("index")?)? as usize;
        body_of_kind(definitions, index, "leaf")?;
        expected.insert(index);
    }
    let inverse = candidate.field("inverse_fourier")?;
    inverse.fields(&["index", "interface"])?;
    let inverse = body_of_kind(
        definitions,
        number(inverse.field("index")?)? as usize,
        "inverse",
    )?;
    let mut pending = vec![number(inverse.field("definition")?)? as usize];
    let mut seen = vec![false; definitions.len()];
    while let Some(index) = pending.pop() {
        let body = definition_body(definitions, index)?;
        if std::mem::replace(&mut seen[index], true) {
            continue;
        }
        match body.field("tag")?.text()? {
            "leaf" => {
                expected.insert(index);
            }
            "sequence" => {
                for child in body.field("children")?.array()? {
                    pending.push(number(child)? as usize);
                }
            }
            "tensor" => {
                pending.push(number(body.field("left")?)? as usize);
                pending.push(number(body.field("right")?)? as usize);
            }
            "control" | "repeat" => pending.push(number(body.field("definition")?)? as usize),
            "structural" | "rewire" | "dyadic_phase" => {}
            _ => {
                return Err(Error::new(
                    "contract",
                    "unexpected definition in the QPE Fourier operand",
                ));
            }
        }
    }
    Ok(expected)
}

pub(crate) fn decode_qpe_instrument(
    payload: &[u8],
    request: &[u8],
    candidate: &[u8],
) -> Result<QpeDecoded> {
    let actual = json::parse(payload)?;
    let required = json::parse(request)?;
    let candidate = json::parse(candidate)?;
    actual.fields(&[
        "format",
        "version",
        "profile",
        "preparation",
        "circuit",
        "readout",
    ])?;
    required.fields(&[
        "format",
        "version",
        "profile",
        "preparation",
        "circuit",
        "provider",
        "readout",
        "outputs",
    ])?;
    candidate.fields(&[
        "format",
        "version",
        "profile",
        "provider_proof",
        "hadamards",
        "powers",
        "inverse_fourier",
        "trace_order",
        "power_orders",
        "fourier_order",
    ])?;
    if actual.field("format")?.text()? != "qleisli.instrument-ir"
        || actual.field("version")?.number()? != 1
        || actual.field("profile")?.text()? != "initialize-unitary-readout-v1"
        || required.field("format")?.text()? != "qleisli.qpe-instrument-request"
        || required.field("version")?.number()? != 1
        || required.field("profile")?.text()? != "qpe-dyadic8-v1"
        || candidate.field("format")?.text()? != "qleisli.qpe-instrument-candidate"
        || candidate.field("profile")?.text()? != "qpe-dyadic8-v1"
        || candidate.field("version")?.number()? != 1
    {
        return Err(Error::format(
            "unsupported named QPE format, version or profile",
        ));
    }
    let circuit = required.field("circuit")?;
    circuit.fields(&["interface", "phase", "target", "route", "provider"])?;
    let original = actual.field("circuit")?;
    let original_entry = original.field("entry")?;
    original_entry.fields(&["implementation", "proof"])?;
    let Value::Object(mut provider_graph) = original.clone() else {
        return Err(Error::format("QPE circuit must be an object"));
    };
    provider_graph.insert(
        "entry".into(),
        Value::object([
            ("implementation", circuit.field("provider")?.clone()),
            ("proof", candidate.field("provider_proof")?.clone()),
        ]),
    );
    let provider = decode_request(
        &json::encode(&Value::Object(provider_graph))?,
        &json::encode(required.field("provider")?)?,
    )?;
    if provider.fourier_width.is_some() {
        return Err(Error::format(
            "QPE provider requires an ordinary equation request",
        ));
    }
    let width = circuit.field("phase")?.array()?.len();
    let hadamards = expected_hadamards(original, &candidate, width)?;
    let preparation = actual.field("preparation")?;
    preparation.fields(&["initializations", "outputs"])?;
    let prepare_request = required.field("preparation")?;
    prepare_request.fields(&["inputs", "fresh"])?;
    let readout = actual.field("readout")?;
    readout.fields(&["measurements", "pack", "outputs"])?;
    let readout_request = required.field("readout")?;
    readout_request.fields(&["inputs", "owners", "result"])?;
    let mut w = Writer {
        bytes: b"QLQ1".to_vec(),
        reads: provider.word_count,
        current: 0,
        counts: [0; 4],
        edges: vec![],
        payload_bytes: 0,
    };
    w.word(
        u32::try_from(provider.bridge.len()).map_err(|_| Error::limit("QPE frame exceeds u32"))?,
    )?;
    if w.bytes.len() + provider.bridge.len() > 64 << 20 {
        return Err(Error::limit("combined QPE framing exceeds 64 MiB"));
    }
    w.bytes.extend_from_slice(&provider.bridge);
    w.field(original_entry, "implementation")?;
    w.field(original_entry, "proof")?;
    w.interface(circuit.field("interface")?)?;
    for field in ["phase", "target", "route"] {
        w.numbers(circuit.field(field)?)?;
    }
    w.field(circuit, "provider")?;
    let atom = |w: &mut Writer, v: &Value| -> Result<()> {
        v.fields(&["index", "interface"])?;
        w.field(v, "index")?;
        w.interface(v.field("interface")?)
    };
    w.array(candidate.field("hadamards")?, atom)?;
    w.array(candidate.field("powers")?, atom)?;
    atom(&mut w, candidate.field("inverse_fourier")?)?;
    w.numbers(candidate.field("trace_order")?)?;
    w.array(candidate.field("power_orders")?, Writer::numbers)?;
    w.numbers(candidate.field("fourier_order")?)?;
    w.side(prepare_request.field("inputs")?)?;
    w.side(&Value::object([
        ("quantum", prepare_request.field("fresh")?.clone()),
        ("classical", Value::Array(vec![])),
    ]))?;
    w.array(preparation.field("initializations")?, Writer::definition)?;
    w.side(preparation.field("outputs")?)?;
    w.side(readout_request.field("inputs")?)?;
    w.numbers(readout_request.field("owners")?)?;
    w.field(readout_request, "result")?;
    w.array(readout.field("measurements")?, Writer::definition)?;
    w.numbers(readout.field("pack")?)?;
    w.side(readout.field("outputs")?)?;
    w.side(required.field("outputs")?)?;
    Ok(QpeDecoded {
        provider,
        bridge: w.bytes,
        hadamards,
    })
}
