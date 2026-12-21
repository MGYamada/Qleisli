//! Additive host configuration. Legacy Project::load still uses its explicit
//! caller root; qrate root selection is opt-in and grants no acceptance evidence.

use super::{Diagnostic, Project, SourcePolicy, Span, edition, error, io_error, located_error};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use toml_edit::ImDocument;

/// A selected qrate root whose path is never re-canonicalized during loading.
/// On Unix, discovery and reads are relative to the held directory identity;
/// replacing a pathname cannot redirect them into the replacement tree.
/// File contents may still change concurrently; this is not a filesystem snapshot.
pub struct QrateSource {
    root: PathBuf,
    directory: fs::File,
    manifest: Arc<super::EditionManifest>,
    warnings: Vec<Diagnostic>,
}

impl QrateSource {
    /// Select a qrate root and acquire it without following replacement links.
    pub fn select(directory: &Path) -> Result<Self, Diagnostic> {
        let (root, manifest) = qrate_source_selection(directory)?;
        let warnings = warnings_for(&manifest);
        Self::open(root, Arc::new(manifest.manifest), warnings)
    }

    fn open(
        root: PathBuf,
        manifest: Arc<super::EditionManifest>,
        warnings: Vec<Diagnostic>,
    ) -> Result<Self, Diagnostic> {
        let directory = super::source_file::open_directory(&root)
            .map_err(|e| io_error(&root, e).into_diagnostic())?;
        Ok(Self {
            root,
            directory,
            warnings,
            manifest,
        })
    }

    /// Both roots come from the same captured manifest. Keep both handles
    /// until all source and suite reads have finished.
    pub(crate) fn load_with_tests(
        directory: &Path,
    ) -> Result<(Project, BTreeMap<String, String>), Diagnostic> {
        let (source, suite) = Self::select_with_tests(directory)?;
        source
            .read_suite(&suite)
            .map_err(super::LoadFailure::into_diagnostic)
    }

    fn select_with_tests(directory: &Path) -> Result<(Self, Self), Diagnostic> {
        let (root, captured) = qrate_source_selection(directory)?;
        let base = captured
            .manifest
            .path()
            .parent()
            .expect("validated qrate directory");
        let suite = selected_root(base, &captured, "tests")?;
        let manifest = Arc::new(captured.manifest);
        let source = Self::open(root, Arc::clone(&manifest), Vec::new())?;
        let suite = Self::open(suite, manifest, Vec::new())?;
        Ok((source, suite))
    }

    fn read_suite(
        &self,
        suite: &Self,
    ) -> Result<(Project, BTreeMap<String, String>), super::LoadFailure> {
        let base = self
            .manifest
            .path()
            .parent()
            .expect("validated qrate directory");
        self.unchanged()?;
        suite.unchanged()?;
        if self.contains(suite, base)? || suite.contains(self, base)? {
            return Err(error(
                self.manifest.path(),
                Span::default(),
                "[source].root and [tests].root must not overlap",
            ));
        }
        let project = Project::load_anchored_with_manifest(
            &self.root,
            &self.directory,
            SourcePolicy::default(),
            Some(Arc::clone(&self.manifest)),
            None,
            None,
        )?;
        let mut tests = BTreeMap::new();
        let mut budget = super::SourceBudget {
            policy: SourcePolicy::default(),
            used: 0,
        };
        super::collect_qli_files(
            &suite.root,
            &suite.directory,
            &mut budget,
            super::Discovery::DeclaredTests {
                qrate: base,
                tests: &mut tests,
            },
            Some(Arc::clone(&self.manifest)),
            None,
        )?;
        self.unchanged()?;
        suite.unchanged()?;
        Ok((project, tests))
    }

    fn contains(&self, other: &Self, base: &Path) -> Result<bool, super::LoadFailure> {
        if other.root.starts_with(&self.root) {
            return Ok(true);
        }
        // Also reject a differently spelled alias on case-insensitive volumes.
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let held = self
                .directory
                .metadata()
                .map_err(|e| io_error(&self.root, e))?;
            for path in other.root.ancestors().take_while(|p| *p != base) {
                let child = fs::symlink_metadata(path).map_err(|e| io_error(path, e))?;
                if (held.dev(), held.ino()) == (child.dev(), child.ino()) {
                    return Ok(true);
                }
            }
        }
        #[cfg(not(unix))]
        let _ = base;
        Ok(false)
    }

    /// Selected source identity for diagnostics; do not canonicalize it again.
    pub fn path(&self) -> &Path {
        &self.root
    }

    /// Exact manifest used to select this root, retained at selection time.
    /// This requested context does not authorize native acceptance.
    pub fn manifest(&self) -> &super::EditionManifest {
        &self.manifest
    }

    pub(super) fn unchanged(&self) -> Result<(), super::LoadFailure> {
        let current =
            super::source_file::open_directory(&self.root).map_err(|e| io_error(&self.root, e))?;
        let held = self
            .directory
            .metadata()
            .map_err(|e| io_error(&self.root, e))?;
        let current = current.metadata().map_err(|e| io_error(&self.root, e))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if (held.dev(), held.ino()) != (current.dev(), current.ino()) {
                return Err(error(
                    &self.root,
                    Span::default(),
                    "selected source root was replaced",
                ));
            }
        }
        #[cfg(not(unix))]
        let _ = (held, current); // Other targets retain the filesystem trust assumption.
        Ok(())
    }

    /// Load this selection without resolving a replacement symlink to another tree.
    pub fn load_with_policy(&self, policy: SourcePolicy) -> Result<Project, Diagnostic> {
        self.load_reporting(policy, None)
    }

    /// Load the project and append warnings from its captured manifests,
    /// starting with the manifest that selected the source root.
    pub fn load_with_policy_and_warnings(
        &self,
        policy: SourcePolicy,
        warnings: &mut Vec<Diagnostic>,
    ) -> Result<Project, Diagnostic> {
        warnings.extend(self.warnings.iter().cloned());
        self.load_reporting(policy, Some(warnings))
    }

    fn load_reporting(
        &self,
        policy: SourcePolicy,
        warnings: Option<&mut Vec<Diagnostic>>,
    ) -> Result<Project, Diagnostic> {
        self.unchanged()
            .map_err(super::LoadFailure::into_diagnostic)?;
        let project = Project::load_anchored_with_manifest(
            &self.root,
            &self.directory,
            policy,
            Some(Arc::clone(&self.manifest)),
            warnings,
            None,
        )
        .map_err(super::LoadFailure::into_diagnostic)?;
        self.unchanged()
            .map_err(super::LoadFailure::into_diagnostic)?;
        Ok(project)
    }
}

/// Select the explicitly declared `[source].root` beneath a qrate directory.
/// This does not implement qargo package/dependency/test/doc orchestration.
/// This legacy path-only query does not retain directory identity. For subsequent
/// loading/checking/compilation use [`QrateSource`] instead.
pub fn qrate_source_root(directory: &Path) -> Result<PathBuf, Diagnostic> {
    qrate_source_selection(directory).map(|(root, _)| root)
}

fn qrate_source_selection(
    directory: &Path,
) -> Result<(PathBuf, edition::CapturedManifest), Diagnostic> {
    let root = fs::canonicalize(directory).map_err(|e| io_error(directory, e).into_diagnostic())?;
    let captured = edition::read_directory(&root).map_err(super::LoadFailure::into_diagnostic)?;
    let selected = selected_root(&root, &captured, "source")?;
    Ok((selected, captured))
}

pub(crate) fn qrate_root(s: &str) -> Result<PathBuf, &'static str> {
    let mut result = PathBuf::new();
    for component in Path::new(s).components() {
        match component {
            Component::CurDir => {}
            Component::Normal(part) => {
                if part.as_encoded_bytes().eq_ignore_ascii_case(b"target") {
                    return Err("cannot select a target build directory");
                }
                result.push(part);
            }
            Component::ParentDir => {
                return Err("cannot contain parent traversal");
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err("must be a relative directory path");
            }
        }
    }
    if result.as_os_str().is_empty() {
        return Err("must select a nonempty relative directory path");
    }
    Ok(result)
}

fn selected_root(
    root: &Path,
    captured: &edition::CapturedManifest,
    section: &str,
) -> Result<PathBuf, Diagnostic> {
    let (path, source) = (captured.manifest.path(), captured.manifest.source());
    let fail = |message: String| {
        located_error(
            path,
            source,
            Span {
                start: 0,
                end: source.len(),
            },
            "project",
            message,
        )
        .into_diagnostic()
    };
    if path.parent() != Some(root) {
        return Err(fail(
            "--qrate requires a Qlirgo.toml or Qargo.toml in the selected qrate directory".into(),
        ));
    }
    let relative = captured
        .table
        .get(section)
        .and_then(toml::Value::as_table)
        .and_then(|source| source.get("root"))
        .and_then(toml::Value::as_str)
        .ok_or_else(|| {
            fail(format!(
                "--qrate requires an explicit string [{section}].root"
            ))
        })?;
    let normalized = qrate_root(relative).map_err(|why| fail(format!("[{section}].root {why}")))?;
    let mut selected = root.to_path_buf();
    for name in &normalized {
        selected.push(name);
        let metadata = fs::symlink_metadata(&selected)
            .map_err(|e| io_error(&selected, e).into_diagnostic())?;
        if !metadata.is_dir() || metadata.file_type().is_symlink() {
            return Err(error(
                &selected,
                Span::default(),
                format!("[{section}].root must traverse only non-symlink directories"),
            )
            .into_diagnostic());
        }
    }
    Ok(selected)
}

/// Report unused manifest keys without rejecting previously accepted metadata.
/// Known fields follow qlirgo's schema-2 local manifest; metadata validation
/// beyond edition and opt-in source selection remains qargo's responsibility.
pub fn manifest_warnings(directory: &Path) -> Result<Vec<Diagnostic>, Diagnostic> {
    let directory =
        fs::canonicalize(directory).map_err(|e| io_error(directory, e).into_diagnostic())?;
    let captured =
        edition::read_directory(&directory).map_err(super::LoadFailure::into_diagnostic)?;
    Ok(warnings_for(&captured))
}

pub(super) fn warnings_for(captured: &edition::CapturedManifest) -> Vec<Diagnostic> {
    let (path, source) = (captured.manifest.path(), captured.manifest.source());
    let mut unused = Vec::new();
    for (key, value) in &captured.table {
        let allowed: &[&str] = match key.as_str() {
            "schema-version" => continue,
            "qrate" => &["name", "version", "edition"],
            "source" | "tests" | "docs" => &["root"],
            _ => {
                unused.push((key.clone(), key.as_str(), None, false));
                continue;
            }
        };
        if let Some(table) = value.as_table() {
            for nested in table
                .keys()
                .filter(|nested| !allowed.contains(&nested.as_str()))
            {
                unused.push((
                    format!("{key}.{nested}"),
                    key.as_str(),
                    Some(nested.as_str()),
                    false,
                ));
            }
        } else {
            unused.push((key.clone(), key.as_str(), None, true));
        }
    }
    if unused.is_empty() {
        return Vec::new();
    }
    // Parse only the captured bytes and use parsed key tokens, including quoted
    // and dotted keys. Manifest validity still comes from edition selection.
    let document = ImDocument::parse(source).ok();
    unused.sort();
    unused
        .into_iter()
        .map(|(key, top, nested, non_table)| {
            let message = if key == "dependencies" && captured.table[&key].is_table() {
                "Qleisli does not resolve qrate dependencies. Use `qlirgo check` to check the graph. Running a qrate graph is not supported yet.".into()
            } else if non_table {
                format!(
                    "manifest key `{key}` must be a table; this Qleisli command ignores it; check the schema-2 spelling"
                )
            } else {
                format!(
                    "unused manifest key `{key}`; this Qleisli command ignores it; check the schema-2 spelling (qlirgo may reject unsupported metadata)"
                )
            };
            let key_span = document.as_ref().and_then(|document| {
                let (key, item) = document.as_table().get_key_value(top)?;
                let key = match nested {
                    Some(nested) => item.as_table_like()?.get_key_value(nested)?.0,
                    None => key,
                };
                key.span()
            });
            let span = key_span.map_or(Span { start: 0, end: source.len() }, |range| Span {
                start: range.start,
                end: range.end,
            });
            located_error(path, source, span, "project", message).into_diagnostic()
        })
        .collect()
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    struct Cleanup(PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn temporary_qrate() -> Cleanup {
        let path = std::env::temp_dir().join(format!(
            "qleisli-root-aba-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&path).unwrap();
        let cleanup = Cleanup(path.clone());
        fs::write(
            path.join("Qargo.toml"),
            "schema-version=2\n[qrate]\nedition='2026'\n[source]\nroot='src'\n[tests]\nroot='qa'\n",
        )
        .unwrap();
        fs::create_dir(path.join("src")).unwrap();
        fs::write(path.join("src/main.qli"), "observe fn main()->Bit{1}").unwrap();
        cleanup
    }

    #[test]
    fn qrate_suite_retains_one_manifest_and_rejects_a_replaced_test_directory() {
        let root = temporary_qrate();
        let path = &root.0;
        fs::create_dir(path.join("qa")).unwrap();
        fs::write(path.join("qa/original.qlt"), "original").unwrap();
        let (source, suite) = QrateSource::select_with_tests(path).unwrap();
        assert!(Arc::ptr_eq(&source.manifest, &suite.manifest));
        fs::write(path.join("Qargo.toml"), "later edit").unwrap();
        let (_, tests) = source
            .read_suite(&suite)
            .map_err(super::super::LoadFailure::into_diagnostic)
            .unwrap();
        assert_eq!(tests["qa/original.qlt"], "original");
        fs::rename(path.join("qa"), path.join("saved")).unwrap();
        fs::create_dir(path.join("qa")).unwrap();
        let failure = source.read_suite(&suite).err().unwrap();
        assert!(failure.error.message.contains("replaced"));
    }

    #[test]
    fn a_transient_root_replacement_between_identity_checks_is_rejected() {
        let root = temporary_qrate();
        let path = &root.0;
        let selected = QrateSource::select(path).unwrap();
        // Schedule exactly the previously vulnerable interval. The two public
        // pre/post pathname checks both succeed; loading must still reject B.
        assert!(selected.unchanged().is_ok());
        fs::rename(path.join("src"), path.join("saved")).unwrap();
        fs::create_dir(path.join("src")).unwrap();
        fs::write(path.join("src/main.qli"), "observe fn main()->Bit{0}").unwrap();
        let result = Project::load_anchored_with_manifest(
            selected.path(),
            &selected.directory,
            SourcePolicy::default(),
            None,
            None,
            None,
        );
        // The traversal primitive itself remains anchored to A, even while the
        // original name resolves to B (and without relying on more path checks).
        let mut original = super::super::source_file::child(
            &selected.directory,
            selected.path(),
            "main.qli".as_ref(),
            false,
        )
        .unwrap();
        let mut source = String::new();
        std::io::Read::read_to_string(&mut original, &mut source).unwrap();
        assert!(source.contains("{1}"));
        fs::remove_dir_all(path.join("src")).unwrap();
        fs::rename(path.join("saved"), path.join("src")).unwrap();
        assert!(selected.unchanged().is_ok());
        assert!(result.err().unwrap().error.message.contains("replaced"));
        selected
            .load_with_policy(super::super::SourcePolicy::default())
            .unwrap();
    }
}
