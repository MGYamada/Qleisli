//! Walk the actual retained mixed type/storage forest, without JSON replay.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::interchange::runtime_root::{Atom, Request, Storage};

const EVIDENCE_PROFILE: &str = "finite-runtime-root-evidence-v2";

fn atom(view: &mut View<'_>, value: &Atom) -> Result<()> {
    match value {
        Atom::Finite(node) => view.record("finite", 1, |w| carrier::atom(w, node)),
        Atom::Quantum => view.record("quantum", 0, |_| Ok(())),
    }
}

fn storage(view: &mut View<'_>, value: &Storage) -> Result<()> {
    match value {
        Storage::Ordinary(basis, stored) => view.record("ordinary", 2, |w| {
            w.list(basis, carrier::atom)?;
            ordinary_root::storage(w, stored)
        }),
        Storage::Quantum(owner) => view.record("quantum", 1, |w| carrier::owner(w, owner)),
        Storage::Tuple(arity) => view.record("tuple", 1, |w| w.n(*arity as usize)),
    }
}

/// Keep the actual source table, dependency graph and selected instance from
/// the typed view, and bind them to both original encoded subjects.
pub(in crate::interchange) fn complete_bound(
    graph: Graph<'_>,
    request: &Request,
    artifact_bytes: &[u8],
    request_bytes: &[u8],
) -> Result<Vec<u8>> {
    request.preflight()?;
    let mut writer = Writer {
        bytes: b"QDV1".to_vec(),
        limit: MAX_BYTES,
        depth: 0,
    };
    writer.sized(5, 16)?;
    writer.depth += 1;
    writer.text(EVIDENCE_PROFILE)?;
    write_subject_fields(&mut writer, artifact_bytes, request_bytes)?;
    graph.write(&mut writer)?;
    let mut view = View {
        writer: &mut writer,
        dependencies: &BTreeMap::new(),
    };
    fields(&mut view, request)?;
    graph.write_source_evidence_dag(&mut writer)?;
    writer.depth -= 1;
    Ok(writer.bytes)
}

/// The existing eleven typed fields, shared with the paired qmatch envelope.
/// This walks the retained request directly and never replays encoded JSON.
pub(super) fn fields(view: &mut View<'_>, request: &Request) -> Result<()> {
    request.preflight()?;
    view.writer.text(request.selection.name())?;
    view.writer.text(&request.module)?;
    view.writer.text(&request.declaration)?;
    view.list(&request.static_bases, |w, (name, basis)| {
        w.writer.sized(5, 2)?;
        w.writer.depth += 1;
        w.writer.text(name)?;
        w.list(basis, carrier::atom)?;
        w.writer.depth -= 1;
        Ok(())
    })?;
    view.list(&request.static_naturals, |w, (name, value)| {
        w.writer.sized(5, 2)?;
        w.writer.depth += 1;
        w.writer.text(name)?;
        w.n(*value as usize)?;
        w.writer.depth -= 1;
        Ok(())
    })?;
    view.list(&request.parameters, |w, tree| w.list(tree, atom))?;
    view.list(&request.input_storage, |w, tree| w.list(tree, storage))?;
    view.list(&request.input_rows, |w, row| {
        w.list(row, |w, bit| w.boolean(*bit))
    })?;
    view.list(&request.result, atom)?;
    view.list(&request.storage, storage)?;
    view.effect(request.public_effect)?;
    Ok(())
}
