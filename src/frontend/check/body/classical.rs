//! Whole-value moves on the resolved source, before inlining or layout.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::*;

#[cfg(test)]
mod tests;

/// Only names and direct chains of field projections preserve a place.
/// In `forward(t).valid` the argument of `forward` moves independently.
pub(super) struct ClassicalPlace {
    identity: usize,
    span: Span,
}

impl Checker<'_, '_> {
    pub(super) fn classical_place(
        &self,
        scope: &Scope,
        binding: &Binding,
        name: &Ident,
    ) -> Result<ClassicalPlace> {
        if let Some(&first) = scope.classical_moves.get(&binding.identity) {
            let mut message = format!("use of moved classical value `{}`", name.text);
            if first.field {
                message.push_str(". Taking a noncopyable field consumed the entire record. To move several fields separately, store them in a tuple and destructure it once.");
            }
            let mut error = SourceError::new("ownership", name.span, message);
            error.related_declaration = Some(Box::new((
                self.program.module(self.definition).to_owned(),
                first.span,
            )));
            return Err(error);
        }
        Ok(ClassicalPlace {
            identity: binding.identity,
            span: name.span,
        })
    }

    /// Check visibility and the final projected type before deciding the move.
    /// Reading a Copy field leaves its enclosing record available. Extracting
    /// any other field consumes the whole binding (no partial moves).
    pub(super) fn by_value(
        &self,
        scope: &mut Scope,
        place: Option<ClassicalPlace>,
        result: Ty,
        field: bool,
    ) -> Result<Ty> {
        if let Some(place) = place.filter(|_| !result.copyable()) {
            self.tick(place.span)?;
            scope.classical_moves.insert(
                place.identity,
                ClassicalMove {
                    span: place.span,
                    field,
                },
            );
        }
        Ok(result)
    }

    /// A binding is available at a join only if every arm kept it. Keep the
    /// first source-order witness when several arms moved the same binding.
    pub(super) fn join_classical_moves(
        &self,
        joined: &mut Scope,
        branch: Scope,
        span: Span,
    ) -> Result<()> {
        self.program
            .budget
            .charge(span, branch.classical_moves.len())?;
        for (identity, first) in branch.classical_moves {
            joined.classical_moves.entry(identity).or_insert(first);
        }
        Ok(())
    }

    /// The carry is rebound on every iteration. An outer binding is shared
    /// by all iterations. Check the original body even for an empty interval.
    pub(super) fn fold_classical_moves(
        &self,
        scope: &mut Scope,
        inner: Scope,
        start: &Linear,
        end: &Linear,
        span: Span,
    ) -> Result<()> {
        // The inner scope inherited every earlier move and has already
        // removed its locals. Only new captures need a trip-count proof.
        if inner.classical_moves.len() == scope.classical_moves.len() {
            return Ok(());
        }
        let mut charge = |span, cells| self.program.budget.preparation_charge(span, cells);
        let obligation = "while checking the number of moves of a static fold capture";
        if scope
            .context
            .proves_le_budgeted(end, start, span, obligation, &mut charge)?
        {
            return Ok(());
        }
        let one = Linear::constant_budgeted(1, span, &mut charge)?;
        let next = start.add_budgeted(&one, span, &mut charge)?;
        if scope
            .context
            .proves_le_budgeted(end, &next, span, obligation, &mut charge)?
        {
            scope.classical_moves = inner.classical_moves;
            return Ok(());
        }
        for (key, binding) in &scope.values {
            self.tick(span)?;
            if scope.classical_moves.contains_key(&binding.identity) {
                continue;
            }
            if let Some(&site) = inner.classical_moves.get(&binding.identity) {
                return Err(SourceError::new(
                    "ownership",
                    site.span,
                    format!(
                        "static fold may move classical value `{}` more than once. Pass it through the carry",
                        key.name
                    ),
                ));
            }
        }
        Err(SourceError::new(
            "ownership",
            span,
            "cannot identify the classical capture moved by a repeated static fold",
        ))
    }
}
