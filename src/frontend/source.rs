//! Immutable original source and common syntax, outside semantic acceptance.
//!
//! Adapters retain their own loading, capacity and diagnostic order. Building
//! this collection does not type-check a body or confer a native accepted handle.

use std::collections::BTreeMap;
use std::path::PathBuf;

use super::ast::{Module, Span};
use super::parser::{
    BOUNDED_MODULE_LEX_LIMITS, ImportPrefixBudget, ParseError, parse_module_with_import_budget,
};

/// Existing parser capacities, independently of downstream lowering eligibility.
#[derive(Clone, Copy)]
pub(super) enum ParsePolicy {
    Project,
    ExplicitModules,
}

pub(super) struct BundledSource {
    name: &'static str,
    path: &'static str,
    text: &'static str,
}

impl BundledSource {
    pub fn name(&self) -> &'static str {
        self.name
    }
    pub fn path(&self) -> &'static str {
        self.path
    }
    pub fn text(&self) -> &'static str {
        self.text
    }
}

/// The only construction source for bundled provenance. No external registry
/// or name-based semantic exception exists; these remain ordinary source bodies.
pub(super) struct BundledRegistry;
impl BundledRegistry {
    pub fn manifest() -> &'static str {
        include_str!("../../stdlib/Qlirgo.toml")
    }
    pub fn manifest_path() -> &'static str {
        "<bundled>/std/Qlirgo.toml"
    }
    pub fn sources() -> &'static [BundledSource] {
        static SOURCES: &[BundledSource] = &[
            BundledSource {
                name: "std::classical",
                path: "<bundled>/std/classical.qli",
                text: include_str!("../../stdlib/src/classical.qli"),
            },
            BundledSource {
                name: "std::gate",
                path: "<bundled>/std/gate.qli",
                text: include_str!("../../stdlib/src/gate.qli"),
            },
            BundledSource {
                name: "std::measurement",
                path: "<bundled>/std/measurement.qli",
                text: include_str!("../../stdlib/src/measurement.qli"),
            },
            BundledSource {
                name: "std::prelude",
                path: "<bundled>/std/prelude.qli",
                text: include_str!("../../stdlib/src/prelude.qli"),
            },
            BundledSource {
                name: "std::reflection",
                path: "<bundled>/std/reflection.qli",
                text: include_str!("../../stdlib/src/reflection.qli"),
            },
            BundledSource {
                name: "std::state",
                path: "<bundled>/std/state.qli",
                text: include_str!("../../stdlib/src/state.qli"),
            },
            BundledSource {
                name: "std::structure",
                path: "<bundled>/std/structure.qli",
                text: include_str!("../../stdlib/src/structure.qli"),
            },
            BundledSource {
                name: "std::transform",
                path: "<bundled>/std/transform.qli",
                text: include_str!("../../stdlib/src/transform.qli"),
            },
        ];
        SOURCES
    }
}

#[derive(Clone, Debug)]
pub(super) struct Source {
    name: String,
    path: Option<PathBuf>,
    text: String,
    syntax: Module,
    bundled: bool,
}

pub(super) enum FailureKind {
    ReservedModule,
    ExternalAlias(Span, String),
    Parse(ParseError),
}

pub(super) struct Failure {
    pub name: String,
    pub path: Option<PathBuf>,
    pub text: String,
    pub kind: FailureKind,
}

impl Failure {
    pub fn span(&self) -> Span {
        match &self.kind {
            FailureKind::ReservedModule => Span::default(),
            FailureKind::ExternalAlias(span, _) => *span,
            FailureKind::Parse(error) => error.span,
        }
    }
}

impl Source {
    fn parse(
        name: String,
        path: Option<PathBuf>,
        text: String,
        bundled: bool,
        policy: ParsePolicy,
        import_prefix: &mut ImportPrefixBudget,
    ) -> Result<Self, Failure> {
        let limits = match policy {
            ParsePolicy::Project => None,
            ParsePolicy::ExplicitModules => Some(BOUNDED_MODULE_LEX_LIMITS),
        };
        let (syntax, tokens) = match parse_module_with_import_budget(&text, limits, import_prefix) {
            Ok(syntax) => syntax,
            Err(error) => {
                return Err(Failure {
                    name,
                    path,
                    text,
                    kind: FailureKind::Parse(error),
                });
            }
        };
        // Syntax tools and graph loading share the grammar. Ordinary
        // checking has no dependency bindings, even for unused imports.
        for token in tokens {
            if let Some(alias) = token.kind.external_alias() {
                return Err(Failure {
                    name,
                    path,
                    text,
                    kind: FailureKind::ExternalAlias(
                        token.span,
                        format!("external reference `@{alias}` needs a qrate graph"),
                    ),
                });
            }
        }
        Ok(Self {
            name,
            path,
            text,
            syntax,
            bundled,
        })
    }

    pub fn text(&self) -> &str {
        &self.text
    }
    pub fn syntax(&self) -> &Module {
        &self.syntax
    }
    pub fn path(&self) -> Option<&std::path::Path> {
        self.path.as_deref()
    }
    /// Consumed only for the mutable public Project compatibility view. Do not
    /// retain this collection beside that view or recover provenance from it.
    pub fn into_parts(self) -> (String, Option<PathBuf>, String, Module, bool) {
        (self.name, self.path, self.text, self.syntax, self.bundled)
    }
}

#[derive(Default)]
pub(super) struct Builder {
    entries: BTreeMap<String, Source>,
    import_prefix: ImportPrefixBudget,
}
impl Builder {
    pub fn parse_local(
        &mut self,
        name: String,
        path: Option<PathBuf>,
        text: String,
        policy: ParsePolicy,
    ) -> Result<Source, Failure> {
        if name == "std" || name.starts_with("std::") {
            return Err(Failure {
                name,
                path,
                text,
                kind: FailureKind::ReservedModule,
            });
        }
        Source::parse(name, path, text, false, policy, &mut self.import_prefix)
    }

    pub fn parse_bundled(
        &mut self,
        source: &'static BundledSource,
        policy: ParsePolicy,
    ) -> Result<Source, Failure> {
        Source::parse(
            source.name.into(),
            Some(source.path.into()),
            source.text.into(),
            true,
            policy,
            &mut self.import_prefix,
        )
    }

    /// Reject a collision without replacing the earlier original source.
    pub fn insert(&mut self, source: Source) -> Result<(), String> {
        use std::collections::btree_map::Entry;
        match self.entries.entry(source.name.clone()) {
            Entry::Occupied(entry) => Err(entry.key().clone()),
            Entry::Vacant(entry) => {
                entry.insert(source);
                Ok(())
            }
        }
    }
    pub fn finish(self) -> SourceCollection {
        SourceCollection {
            entries: self.entries,
        }
    }
}

/// Original text and the complete common AST share one immutable owner. Every
/// body remains present; profile checking takes place in downstream adapters.
#[derive(Clone, Debug)]
pub(super) struct SourceCollection {
    entries: BTreeMap<String, Source>,
}
impl SourceCollection {
    pub fn get(&self, name: &str) -> Option<&Source> {
        self.entries.get(name)
    }
    pub fn iter(&self) -> impl Iterator<Item = (&str, &Source)> {
        self.entries
            .iter()
            .map(|(name, source)| (name.as_str(), source))
    }
    pub fn into_entries(self) -> impl Iterator<Item = Source> {
        self.entries.into_values()
    }
}
