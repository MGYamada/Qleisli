//! Summarize source work after a limit refusal. This is diagnostic state only.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::*;
use crate::frontend::project::ModuleOrigin;
use std::fmt::Write;

#[derive(Clone, Copy, Default)]
pub(super) struct BodyWork {
    pub(super) active: Option<(Key, usize)>,
    largest: [Option<(usize, Key)>; 3],
    bundled: usize,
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
        let units = used.saturating_sub(start);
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
}

impl Compiler<'_> {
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
