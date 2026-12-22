//! Summarize source and exact work after a limit refusal. This is diagnostic state only.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::*;
use crate::frontend::project::ModuleOrigin;
use std::fmt::Write;

#[derive(Default)]
pub(super) struct SourceWork {
    pub(super) active: Option<(Key, usize)>,
    // One row per visited project declaration. Its charge includes nested calls.
    finished: Vec<(Key, usize)>,
    computed: [Option<ComputedCharge>; 3],
}

impl SourceWork {
    pub(super) fn finish(&mut self, used: usize) {
        if let Some((key, start)) = self.active.take() {
            self.finished.push((key, used.saturating_sub(start)));
        }
    }

    fn charges(&self, used: usize) -> impl Iterator<Item = (Key, usize)> + '_ {
        self.finished.iter().copied().chain(
            self.active
                .map(|(key, start)| (key, used.saturating_sub(start))),
        )
    }
}

#[derive(Default)]
pub(super) struct BodyWork {
    largest: [Option<(usize, Key)>; 3],
    bundled: usize,
}

#[derive(Clone, Copy)]
struct ComputedCharge {
    root: Key,
    owner: Key,
    span: Span,
    units: usize,
}

impl BodyWork {
    pub(super) fn record_exact(
        &mut self,
        compiler: &Compiler<'_>,
        key: Key,
        before: usize,
        complete: bool,
    ) {
        if let Originals::Project(project) = compiler.originals {
            let units = before.saturating_sub(compiler.exact_work.remaining());
            if let Some((owner, start)) = compiler.concrete_context.body_work.active {
                debug_assert_eq!(owner, key);
                crate::frontend::work::root(
                    key,
                    compiler.work.saturating_sub(start),
                    units,
                    complete,
                );
            }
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
        let source_limit = message.starts_with("project source work budget exhausted");
        if !source_limit && !message.starts_with(&exhausted) {
            return;
        }
        let Some((_, largest)) = self.largest[0] else {
            return;
        };
        let resolution = &compiler.source.resolution;
        let remaining = compiler.exact_work.remaining();
        let used = crate::contract::DEFAULT_EXACT_WORK.saturating_sub(remaining);
        if source_limit {
            error
                .message
                .push_str(". The entry's exact allowance is separate");
        }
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

        if source_limit {
            return;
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
    fn referenced_declarations(&self) -> Option<BTreeSet<Key>> {
        let entry = self.source.resolution.qualified("main::main").ok()?;
        let mut pending = vec![entry];
        let mut seen = BTreeSet::from([entry]);
        while let Some(key) = pending.pop() {
            for usage in self.source.lexical.get(&key)?.resolved_uses() {
                if let ResolvedUse::Global(Target::Declaration(callee)) = usage.target {
                    if seen.insert(callee) {
                        pending.push(callee);
                    }
                }
            }
        }
        Some(seen)
    }

    pub(super) fn work_diagnostic(
        &self,
        used: usize,
        root: Option<Key>,
        module: &str,
    ) -> (Option<Key>, String, bool) {
        let Originals::Project(project) = self.originals else {
            return (root, String::new(), true);
        };
        let resolution = &self.source.resolution;
        let reachable = self.referenced_declarations();
        let reached_modules = reachable.as_ref().map(|keys| {
            keys.iter()
                .map(|&key| resolution.declaration(key).module)
                .collect::<BTreeSet<_>>()
        });
        let is_reached = |key| reachable.as_ref().is_none_or(|set| set.contains(&key));
        let is_reached_module = |id| reached_modules.as_ref().is_none_or(|set| set.contains(&id));
        let show_site = match self.checking.or(root) {
            Some(key) => is_reached(key),
            None => resolution.module(module).is_none_or(is_reached_module),
        } && root.is_none_or(is_reached);

        let mut totals = BodyWork::default();
        let mut body_units = 0;
        let mut unused_bundled = 0;
        let mut unused_local = BTreeMap::new();
        for (key, units) in self.concrete_context.body_work.charges(used) {
            totals.record(&self.source, project, key, units);
            body_units += units;
            if units != 0 && !is_reached(key) {
                let declaration = resolution.declaration(key);
                if project.modules[&declaration.name.0].origin == ModuleOrigin::Bundled {
                    unused_bundled += units;
                } else {
                    *unused_local.entry(declaration.module).or_insert(0) += units;
                }
            }
        }
        let primary = root
            .filter(|&key| {
                let module = &resolution.declaration(key).name.0;
                project.modules[module].origin == ModuleOrigin::Local
            })
            .or_else(|| totals.largest[0].map(|(_, key)| key))
            .or(root);

        let mut details = String::new();
        if totals.largest[0].is_some() {
            details.push_str(". The largest local checks, including nested calls, used");
            for (units, key) in totals.largest.into_iter().flatten() {
                let declaration = resolution.declaration(key);
                write!(details, " {units} while checking {}", resolution.path(key)).unwrap();
                if !is_reached_module(declaration.module) {
                    details.push_str(" (module outside main::main's function dependencies)");
                } else if !is_reached(key) {
                    details.push_str(" (declaration outside main::main's function dependencies)");
                }
                details.push(';');
            }
            details.push(' ');
        } else {
            details.push_str(". ");
        }
        write!(
            details,
            "local declaration bodies used {} units; bundled declaration bodies used {} units; work outside declaration bodies used {} units",
            body_units.saturating_sub(totals.bundled),
            totals.bundled,
            used.saturating_sub(body_units)
        )
        .unwrap();

        if reachable.is_some() {
            let unused_local_total: usize = unused_local.values().sum();
            write!(
                details,
                ". Declarations outside main::main's source dependencies used {unused_local_total} local and {unused_bundled} bundled units"
            )
            .unwrap();
            if !unused_local.is_empty() {
                let wholly_unused = unused_local.keys().any(|&id| !is_reached_module(id));
                let mut modules = unused_local.into_iter().collect::<Vec<_>>();
                modules.sort_unstable_by_key(|&(id, units)| (std::cmp::Reverse(units), id));
                details.push_str("; largest local module charges:");
                for (i, (id, units)) in modules.into_iter().take(3).enumerate() {
                    if i > 0 {
                        details.push(',');
                    }
                    write!(details, " {} ({units})", resolution.module_name(id)).unwrap();
                }
                if wholly_unused {
                    details.push_str(
                        "; move unused modules to a separate qrate to exclude their work",
                    );
                }
            }
        }
        (primary, details, show_site)
    }
}
