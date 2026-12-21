//! Summarize source and exact work after a limit refusal. This is diagnostic state only.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::*;
use crate::frontend::project::ModuleOrigin;
use std::fmt::Write;

#[derive(Clone, Copy, Default)]
pub(super) struct BodyWork {
    pub(super) active: Option<(Key, usize)>,
    largest: [Option<(usize, Key)>; 3],
    bundled: usize,
    computed: [Option<ComputedCharge>; 3],
}

#[derive(Clone, Copy)]
struct ComputedCharge {
    root: Key,
    owner: Key,
    span: Span,
    units: usize,
}

impl BodyWork {
    pub(super) fn finish(
        &mut self,
        source: &check::CheckedProgram,
        originals: Originals<'_>,
        used: usize,
    ) {
        let (Some((key, start)), Originals::Project(project)) = (self.active.take(), originals)
        else {
            return;
        };
        self.record(source, project, key, used.saturating_sub(start));
    }

    pub(super) fn record_exact(&mut self, compiler: &Compiler<'_>, key: Key, before: usize) {
        if let Originals::Project(project) = compiler.originals {
            let units = before.saturating_sub(compiler.exact_work.remaining());
            self.record(&compiler.source, project, key, units);
        }
    }

    fn record(
        &mut self,
        source: &check::CheckedProgram,
        project: &Project,
        key: Key,
        units: usize,
    ) {
        let module = &source.resolution.declaration(key).name.0;
        if project.modules[module].origin == ModuleOrigin::Bundled {
            self.bundled += units;
            return;
        }
        // Insertion into a fixed number of slots keeps the successful path
        // independent of the number of declarations already visited.
        let mut row = (units > 0).then_some((units, key));
        for slot in &mut self.largest {
            if row > *slot {
                std::mem::swap(&mut row, slot);
            }
        }
    }

    // Enrich only a specific work refusal after checking has stopped. A bare
    // native limit could also be capacity, and carries no consumption report.
    pub(super) fn describe_exact_limit(&self, compiler: &Compiler<'_>, error: &mut CompileError) {
        let Originals::Project(project) = compiler.originals else {
            return;
        };
        let exhausted = crate::contract::exact::ExactError::WorkLimit.to_string();
        let message = error
            .message
            .strip_prefix("native ")
            .unwrap_or(&error.message);
        if !message.starts_with(&exhausted) {
            return;
        }
        let Some((_, largest)) = self.largest[0] else {
            return;
        };
        let resolution = &compiler.source.resolution;
        let remaining = compiler.exact_work.remaining();
        let used = crate::contract::DEFAULT_EXACT_WORK.saturating_sub(remaining);
        write!(
            error.message,
            ". The project was charged {used} of {} exact work units before refusal. \
             The largest local charges, including nested calls, were ",
            crate::contract::DEFAULT_EXACT_WORK
        )
        .unwrap();
        for (index, (units, key)) in self.largest.into_iter().flatten().enumerate() {
            if index != 0 {
                error.message.push_str(", ");
            }
            let module = &resolution.declaration(key).name.0;
            let source = &project.modules[module].source;
            write!(error.message, "{units} for {}", resolution.path(key)).unwrap();
            if let Some((line, column)) = coordinates(source, compiler.declarations[&key].span) {
                write!(error.message, " at {module}:{line}:{column}").unwrap();
            }
        }
        write!(
            error.message,
            ". Bundled declaration checks were charged {} units.",
            self.bundled
        )
        .unwrap();

        let sites = compiler.concrete_context.body_work.computed;
        if sites[0].is_some() {
            error.message.push_str(
                " Root totals include with_computed lowering. Nested charges can overlap.",
            );
            for site in sites.into_iter().flatten() {
                let module = &resolution.declaration(site.owner).name.0;
                let source = &project.modules[module].source;
                if let Some((line, column)) = coordinates(source, site.span) {
                    write!(
                        error.message,
                        " Lowering at {module}:{line}:{column} used {} units in root {}.",
                        site.units,
                        resolution.path(site.root)
                    )
                    .unwrap();
                }
            }
            error
                .message
                .push_str(" Native root checks cover the whole body and are not split by site.");
        }

        // Retain a local operation if the verifier could identify one.
        // Otherwise preserve the bundled location in the message and make
        // the largest local contributor directly navigable.
        if let Some(bundled) = project
            .modules
            .values()
            .find(|source| source.origin == ModuleOrigin::Bundled && error.path == source.path)
        {
            let name = &resolution.declaration(largest).name.0;
            let local = &project.modules[name];
            let span = compiler.declarations[&largest].span;
            if let Some(at) = SourceLocation::from_span(&local.path, &local.source, span) {
                write!(
                    error.message,
                    " The limit was reached in {}:{}:{}. Showing the largest local check.",
                    bundled.name, error.line, error.column
                )
                .unwrap();
                error.path = at.path;
                error.span = at.span;
                error.line = at.line;
                error.column = at.column;
            }
        }
    }
}

impl Compiler<'_> {
    // Record the source expression separately for each enclosing project root.
    // A helper can be checked directly and then expanded again in its caller.
    pub(super) fn record_computed_work(&mut self, owner: Option<Key>, span: Span, before: usize) {
        let work = &mut self.concrete_context.body_work;
        let (Originals::Project(project), Some((root, _)), Some(owner)) =
            (self.originals, work.active, owner)
        else {
            return;
        };
        let units = before.saturating_sub(self.exact_work.remaining());
        let module = &self.source.resolution.declaration(root).name.0;
        if units == 0 || project.modules[module].origin == ModuleOrigin::Bundled {
            return;
        }
        let mut candidate = Some(ComputedCharge {
            root,
            owner,
            span,
            units,
        });
        for slot in &mut work.computed {
            if candidate.map(|site| site.units) > slot.map(|site| site.units) {
                std::mem::swap(&mut candidate, slot);
            }
        }
    }

    pub(super) fn charge_native_root(
        &mut self,
        units: usize,
    ) -> Result<(), crate::interchange::Error> {
        let remaining = self.exact_work.remaining();
        self.exact_work.charge(units).map_err(|error| {
            crate::interchange::Error::new("limit", format!(
                "{error}. The native root check requested {units} units with {remaining} remaining"
            ))
        })
    }

    // Traverse the existing bounded lexical tables only after refusal. Include
    // inactive regions. A source dependency need not be executed at runtime.
    fn referenced_modules(&self) -> Option<BTreeSet<super::super::resolve::ModuleId>> {
        let entry = self.source.resolution.qualified("main::main").ok()?;
        let mut pending = vec![entry];
        let mut seen = BTreeSet::from([entry]);
        let mut modules = BTreeSet::new();
        while let Some(key) = pending.pop() {
            modules.insert(self.source.resolution.declaration(key).module);
            for usage in self.source.lexical.get(&key)?.resolved_uses() {
                if let ResolvedUse::Global(Target::Declaration(callee)) = usage.target {
                    if seen.insert(callee) {
                        pending.push(callee);
                    }
                }
            }
        }
        Some(modules)
    }

    pub(super) fn work_diagnostic(&self, used: usize, root: Option<Key>) -> (Option<Key>, String) {
        let Originals::Project(project) = self.originals else {
            return (root, String::new());
        };
        let mut work = self.concrete_context.body_work;
        work.finish(&self.source, self.originals, used);
        let Some((_, largest)) = work.largest[0] else {
            return (root, String::new());
        };
        let resolution = &self.source.resolution;
        let primary = root
            .filter(|&key| {
                let module = &resolution.declaration(key).name.0;
                project.modules[module].origin == ModuleOrigin::Local
            })
            .unwrap_or(largest);
        let modules = self.referenced_modules();
        let mut details = String::from(". The largest local checks, including nested calls, used");
        let mut outside = false;
        for (units, key) in work.largest.into_iter().flatten() {
            let declaration = resolution.declaration(key);
            write!(details, " {units} while checking {}", resolution.path(key)).unwrap();
            if modules
                .as_ref()
                .is_some_and(|m| !m.contains(&declaration.module))
            {
                details.push_str(" (module outside main::main's function dependencies)");
                outside = true;
            }
            details.push(';');
        }
        write!(
            details,
            " bundled declaration bodies used {} units",
            work.bundled
        )
        .unwrap();
        if outside {
            details.push_str("; move unused modules to a separate qrate to exclude their work");
        }
        (Some(primary), details)
    }
}
