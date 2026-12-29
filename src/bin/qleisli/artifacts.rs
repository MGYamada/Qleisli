//! Filesystem adapter only. The library importer never resolves source labels.
use super::check_report::ArtifactReport;
use super::options::Options;
use qleisli::frontend::diagnostic::{Diagnostic, DiagnosticWithRelated};
use qleisli::interchange;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

pub(super) enum Failure {
    Source(DiagnosticWithRelated),
    Artifact(interchange::Error),
}
impl From<Diagnostic> for Failure {
    fn from(error: Diagnostic) -> Self {
        Self::Source(error.into())
    }
}
impl From<DiagnosticWithRelated> for Failure {
    fn from(error: DiagnosticWithRelated) -> Self {
        Self::Source(error)
    }
}
impl From<interchange::Error> for Failure {
    fn from(error: interchange::Error) -> Self {
        Self::Artifact(error)
    }
}
fn io_error(error: impl std::fmt::Display) -> Failure {
    Diagnostic {
        counterexample: None,
        boundary: None,
        code: "project",
        message: error.to_string(),
        primary: None,
    }
    .into()
}
fn is_regular(metadata: &fs::Metadata) -> bool {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0000_0400;
        if metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
            return false;
        }
    }
    metadata.is_file()
}

pub(super) fn open_regular(path: &Path) -> io::Result<File> {
    let invalid = || {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "artifact input must be a regular, non-symlink file",
        )
    };
    if !is_regular(&fs::symlink_metadata(path)?) {
        return Err(invalid());
    }
    // Inspect the descriptor after opening as the entry can change after
    // the path check. A Unix open must also finish when it encounters a FIFO.
    #[cfg(unix)]
    let file = {
        use rustix::fs::{Mode, OFlags, open};
        File::from(open(
            path,
            OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK,
            Mode::empty(),
        )?)
    };
    #[cfg(windows)]
    let file = {
        use std::os::windows::fs::OpenOptionsExt;
        const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
        OpenOptions::new()
            .read(true)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
            .open(path)?
    };
    #[cfg(not(any(unix, windows)))]
    let file = File::open(path)?;
    if !is_regular(&file.metadata()?) {
        return Err(invalid());
    }
    Ok(file)
}

fn read(path: &Path) -> Result<Vec<u8>, Failure> {
    if path.to_str().is_none() {
        return Err(io_error("artifact path is not valid UTF-8"));
    }
    let mut bytes = Vec::new();
    open_regular(path)
        .map_err(io_error)?
        .take((16 << 20) + 1)
        .read_to_end(&mut bytes)
        .map_err(io_error)?;
    if bytes.len() > 16 << 20 {
        return Err(interchange::Error {
            counterexample: None,
            code: "limit",
            message: "artifact exceeds 16 MiB".into(),
            json_pointer: String::new(),
        }
        .into());
    }
    Ok(bytes)
}

/// No destination overwrite, including symlinks. The temporary file and
/// destination share one directory/filesystem; hard-link installation is atomic.
pub(super) fn write_new(path: &Path, bytes: &[u8]) -> Result<(), Failure> {
    static SERIAL: AtomicU64 = AtomicU64::new(0);
    struct Temporary(PathBuf);
    impl Drop for Temporary {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.0);
        }
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    for _ in 0..128 {
        let name = parent.join(format!(
            ".qleisli-ir-{}-{}.tmp",
            std::process::id(),
            SERIAL.fetch_add(1, Ordering::Relaxed)
        ));
        let mut file = match OpenOptions::new().write(true).create_new(true).open(&name) {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(io_error(e)),
        };
        let temporary = Temporary(name);
        file.write_all(bytes).map_err(io_error)?;
        file.sync_all().map_err(io_error)?;
        drop(file);
        fs::hard_link(&temporary.0, path).map_err(io_error)?;
        return Ok(());
    }
    Err(io_error(
        "could not exclusively create a temporary artifact sibling",
    ))
}

/// Keep the original refusal. Only the source route can identify the
/// construct, and only a successful export warrants suggesting OpenQASM.
pub(super) fn portable<'a>(
    program: &'a qleisli::AcceptedProgram,
    project: Option<&qleisli::frontend::project::Project>,
) -> Result<&'a [u8], Failure> {
    program.portable_artifact().map_err(|error| {
        let Some(project) = project.filter(|_| error.code == "unsupported") else {
            return Failure::Artifact(error);
        };
        let site = program.typed_export_origin().or_else(|| {
            let main = project
                .modules
                .get("main")?
                .ast
                .decls
                .iter()
                .find(|decl| decl.name.text == "main")?;
            Some(("main", main.span, "the selected entry"))
        });
        let Some((module, span, construct)) = site else {
            return Failure::Artifact(error);
        };
        let primary = project.modules.get(module).and_then(|source| {
            qleisli::frontend::diagnostic::SourceLocation::from_span(
                &source.path,
                &source.source,
                span,
            )
        });
        let mut message = format!(
            "emit-ir cannot preserve the typed checking frame used by {construct}. {}",
            error.message
        );
        if qleisli::interop::export_openqasm_for_cli(program, false).is_ok() {
            message.push_str(
                ". OpenQASM export is available with `qleisli interop emit-qasm . --input=qli`",
            );
        }
        Diagnostic {
            code: error.code,
            message,
            primary,
            counterexample: error.counterexample,
            boundary: None,
        }
        .into()
    })
}

pub(super) enum Success {
    Emitted(String, ArtifactReport),
    Checked(ArtifactReport),
}
pub(super) fn execute(
    options: &Options,
    input: &super::source_commands::Input,
    json: bool,
    warnings: &mut Vec<Diagnostic>,
) -> Result<Success, Failure> {
    if options.command == "emit-ir" {
        let project = input.load_project(warnings)?;
        let kernel = options.kernel(project.edition())?;
        let output = options.output.as_ref().expect("parsed output path");
        let label = output
            .to_str()
            .ok_or_else(|| io_error("output path is not valid UTF-8"))?;
        let program = project.compile_entry_with_related(&kernel)?;
        let report = ArtifactReport::new(&program);
        if json {
            // JSON cannot name a non-UTF-8 checker faithfully. Refuse before
            // installing an artifact whose success report cannot be rendered.
            report.validate_json()?;
        }
        write_new(output, portable(&program, Some(&project))?)?;
        Ok(Success::Emitted(label.into(), report))
    } else {
        let kernel = options.kernel(options.requested_edition()?)?;
        let bytes = read(input.path())?;
        let request = options.against.as_deref().map(read).transpose()?;
        let checked = kernel.check(&bytes, request.as_deref())?;
        Ok(Success::Checked(ArtifactReport::new(checked.program())))
    }
}
