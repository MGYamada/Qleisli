// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
//! Native checker selection for first-party paired binaries.

use super::{Error, Result};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const DIGEST: Option<&str> = option_env!("QLEISLI_BUILTIN_KERNEL_SHA256");
static BINDING: OnceLock<Result<platform::Binding>> = OnceLock::new();

fn bound_digest() -> Option<&'static str> {
    DIGEST.filter(|digest| !digest.is_empty())
}

pub(super) fn select(explicit: Option<&Path>) -> Result<Option<PathBuf>> {
    let Some(digest) = bound_digest() else {
        return Ok(None);
    };
    if explicit.is_some() {
        return Err(Error::new(
            "kernel",
            "this installation uses its bundled Lean checker; omit --lean-kernel and --kernel",
        ));
    }
    Ok(Some(binding(digest)?.path.clone()))
}

pub(super) fn prepare_spawn(executable: &Path) -> Result<()> {
    let Some(digest) = bound_digest() else {
        return Ok(());
    };
    let binding = binding(digest)?;
    if executable != binding.path {
        return Err(Error::new(
            "kernel",
            "this installation can start only its bundled Lean checker",
        ));
    }
    binding.recheck()
}

/// Diagnostic observation of the successful sibling length and SHA-256
/// check in this process. Reading this never initiates verification. It
/// establishes neither the file's current contents nor issuer provenance.
pub fn verified_package_checker() -> Option<&'static Path> {
    Some(&BINDING.get()?.as_ref().ok()?.path)
}

fn binding(digest: &'static str) -> Result<&'static platform::Binding> {
    BINDING
        .get_or_init(|| platform::Binding::verify(digest))
        .as_ref()
        .map_err(Clone::clone)
}

#[cfg(unix)]
mod platform {
    use super::{Error, Path, PathBuf, Result};
    use crate::digest::Sha256;
    use rustix::fs::{Mode, OFlags, open};
    use std::fs::{File, Metadata, symlink_metadata};
    use std::io::{self, Read};
    use std::os::unix::fs::MetadataExt;

    pub(super) struct Binding {
        pub(super) path: PathBuf,
        stamp: FileStamp,
    }

    #[derive(PartialEq, Eq)]
    struct FileStamp {
        device: u64,
        inode: u64,
        length: u64,
        mode: u32,
        modified: (i64, i64),
        changed: (i64, i64),
    }

    impl FileStamp {
        fn from_file(metadata: Metadata) -> Result<Self> {
            if !metadata.is_file() || metadata.mode() & 0o111 == 0 {
                return Err(package_error("expected a regular executable file"));
            }
            Ok(Self {
                device: metadata.dev(),
                inode: metadata.ino(),
                length: metadata.len(),
                mode: metadata.mode(),
                modified: (metadata.mtime(), metadata.mtime_nsec()),
                changed: (metadata.ctime(), metadata.ctime_nsec()),
            })
        }

        fn at_path(path: &Path) -> Result<Self> {
            Self::from_file(symlink_metadata(path).map_err(package_error)?)
        }
    }

    impl Binding {
        pub(super) fn verify(expected_digest: &str) -> Result<Self> {
            let cli = std::env::current_exe()
                .and_then(|path| path.canonicalize())
                .map_err(package_error)?;
            let path = cli.with_file_name("qleisli-kernel");
            let expected_bytes: u64 = option_env!("QLEISLI_BUILTIN_KERNEL_BYTES")
                .and_then(|bytes| bytes.parse().ok())
                .filter(|count| (1..=u64::MAX / 8).contains(count))
                .ok_or_else(|| package_error("invalid built-in byte count"))?;

            let stamp = FileStamp::at_path(&path)?;
            if stamp.length != expected_bytes {
                return Err(package_error(
                    "file length differs from the packaged checker",
                ));
            }
            let file = File::from(
                open(
                    &path,
                    OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK,
                    Mode::empty(),
                )
                .map_err(package_error)?,
            );
            let mut reader = file.take(expected_bytes);
            let mut digest = Sha256::new();
            let mut buffer = [0; 64 * 1024];
            loop {
                let read = match reader.read(&mut buffer) {
                    Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                    result => result.map_err(package_error)?,
                };
                if read == 0 {
                    break;
                }
                digest.update(&buffer[..read]);
            }
            if reader.limit() != 0 || digest.finish() != expected_digest {
                return Err(package_error("SHA-256 differs from the packaged checker"));
            }
            if FileStamp::from_file(reader.get_ref().metadata().map_err(package_error)?)? != stamp {
                return Err(package_error("file changed while verifying the checker"));
            }
            let binding = Self { path, stamp };
            binding.recheck()?;
            Ok(binding)
        }

        pub(super) fn recheck(&self) -> Result<()> {
            if FileStamp::at_path(&self.path)? != self.stamp {
                return Err(package_error("file identity changed after verification"));
            }
            Ok(())
        }
    }

    fn package_error(detail: impl std::fmt::Display) -> Error {
        Error::new(
            "kernel",
            format!(
                "cannot use the bundled Lean checker ({detail}); reinstall the matching package"
            ),
        )
    }
}

#[cfg(not(unix))]
mod platform {
    use super::{Error, PathBuf, Result};

    pub(super) struct Binding {
        pub(super) path: PathBuf,
    }

    impl Binding {
        pub(super) fn verify(_: &str) -> Result<Self> {
            Err(Error::new(
                "unsupported",
                "bundled Lean checker is unsupported",
            ))
        }

        pub(super) fn recheck(&self) -> Result<()> {
            Err(Error::new(
                "unsupported",
                "bundled Lean checker is unsupported",
            ))
        }
    }
}
