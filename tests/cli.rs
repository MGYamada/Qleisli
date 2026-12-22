mod common;

use common::SourceRoot;
use std::process::Command;

#[cfg(unix)]
#[test]
fn text_diagnostics_escape_control_characters_in_paths_and_embedded_names() {
    let name = "test_\n\u{1b}\u{7f}\u{85}_name";
    let escaped = r"test_\u{a}\u{1b}\u{7f}\u{85}_name";

    let invalid_module = SourceRoot::new("fn main() -> Bit { 0 }");
    std::fs::create_dir(invalid_module.0.join(name)).unwrap();
    invalid_module.write(&format!("{name}/data.qli"), "fn value() -> Bit { 0 }");

    let linked_source = SourceRoot::new("fn main() -> Bit { 0 }");
    std::os::unix::fs::symlink(linked_source.0.join("main.qli"), linked_source.0.join(name))
        .unwrap();

    for (source, message, occurrences) in [
        (invalid_module, "invalid module path component", 2),
        (linked_source, "symlinks are not allowed", 1),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("check")
            .arg(&source.0)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
        let text = String::from_utf8(output.stderr).unwrap();
        let body = text.strip_suffix('\n').unwrap();
        let body = body.strip_suffix('\r').unwrap_or(body);
        assert!(!body.chars().any(char::is_control), "{body:?}");
        assert!(body.contains(message), "{body}");
        assert_eq!(body.matches(escaped).count(), occurrences, "{body}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn verification_trace_observes_the_same_requests_and_the_explicit_source_policy() {
    let root = SourceRoot::new("observe fn main()->Bit{measure_z(init0())}");
    let invoke = |options: &[&str], traced: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        command.arg("run").arg(&root.0).args(options);
        if traced {
            command.env("QLEISLI_VERIFICATION_TRACE", "1");
        } else {
            command.env_remove("QLEISLI_VERIFICATION_TRACE");
        }
        command.output().unwrap()
    };
    let trace = |output: &std::process::Output| {
        String::from_utf8_lossy(&output.stderr)
            .lines()
            .find(|line| line.starts_with("{\"format\":\"qleisli.verification-trace\""))
            .expect("verification trace")
            .to_owned()
    };
    let ordinary = invoke(&[], false);
    let text = invoke(&[], true);
    let json = invoke(&["--format=json"], true);
    assert!(ordinary.status.success() && text.status.success() && json.status.success());
    assert!(ordinary.stderr.is_empty());
    assert_eq!(ordinary.stdout, text.stdout);
    let observed = trace(&text);
    assert_eq!(observed, trace(&json));
    assert!(observed.contains("\"policy\":\"bounded\""));
    // The selected root has a caller request. The unrelated bundled roots
    // carrying execution-only checks are part of explicit project checking.
    assert!(observed.contains("\"scope\":\"caller\""));
    let all = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("check")
        .arg(&root.0)
        .env("QLEISLI_VERIFICATION_TRACE", "1")
        .output()
        .unwrap();
    assert!(all.status.success());
    assert!(trace(&all).contains("\"scope\":\"execution\""));
    assert!(observed.contains("\"decision\":\"accepted\""));
    assert!(observed.contains("\"request_sha256\":\""));
    assert!(observed.contains("\"subject_sha256\":\""));
    assert!(!observed.contains("measure_z"));
    assert!(!observed.contains(root.0.to_str().unwrap()));

    let limited = invoke(&["--source-bytes=1", "--format=json"], true);
    assert!(!limited.status.success());
    let observed = trace(&limited);
    assert!(observed.contains("\"source_bytes\":1"));
    assert!(observed.contains("\"requests\":[]"));
    assert!(observed.contains("\"success\":false"));
    let legacy = invoke(&["--legacy-source-limits"], true);
    assert!(legacy.status.success());
    assert!(trace(&legacy).contains("\"policy\":\"legacy\""));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn explicit_native_check_accepts_mainless_libraries_and_checks_unused_declarations() {
    let root = SourceRoot::new("pub unitary fn id(q:Q<Bit>)->Q<Bit>{q}");
    let kernel = std::env::var("QLEISLI_KERNEL").expect("explicit native checker");
    for json in [false, true] {
        for invalid in [false, true] {
            root.write(
                "unused.qli",
                if invalid {
                    "unitary fn broken(q:Q<Bit>)->Q<Bit>{missing(q)}"
                } else {
                    "unitary fn unused(q:Q<Bit>)->Q<Bit>{q}"
                },
            );
            let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
            command
                .arg("check")
                .arg(&root.0)
                .arg(format!("--lean-kernel={kernel}"));
            if json {
                command.arg("--format=json");
            }
            let output = command.output().unwrap();
            assert_eq!(output.status.success(), !invalid, "{output:?}");
            assert!(!String::from_utf8_lossy(&output.stdout).contains("invalid_entry"));
        }
    }
}

#[cfg(unix)]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn closed_stdout_reports_failure_without_panicking_for_every_text_command() {
    use std::os::{fd::OwnedFd, unix::net::UnixStream};
    use std::process::Stdio;
    let root = SourceRoot::new("observe fn main()->Bit{1}");
    let artifact = root.0.join("out.qirf");
    for name in ["check", "run", "sample", "doc", "emit-ir", "verify-ir"] {
        let (writer, reader) = UnixStream::pair().unwrap();
        drop(reader); // Deterministic EPIPE before the child can write anything.
        let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        command.arg(name).arg(match name {
            "doc" => root.0.join("main.qli"),
            "verify-ir" => artifact.clone(),
            _ => root.0.clone(),
        });
        if name == "sample" {
            command.args(["--shots=1", "--seed=1"]);
        }
        if name == "verify-ir" {
            command.arg("--edition=2026");
        }
        if name == "emit-ir" {
            command.arg(format!("--output={}", artifact.display()));
        }
        let output = command
            .stdout(Stdio::from(OwnedFd::from(writer)))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let text = String::from_utf8(output.stderr).unwrap();
        assert!(text.contains("could not write"), "{name}: {text}");
        assert!(!text.contains("panicked"), "{text}");
    }
    root.write("main.qli", "pub unitary fn f(q:Q<Bit>)->Q<Bit>{q}");
    let (writer, reader) = UnixStream::pair().unwrap();
    drop(reader);
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .args(["emit-proposal", "--entry=main::f"])
        .arg(format!(
            "--module=main={}",
            root.0.join("main.qli").display()
        ))
        .arg(format!("--output={}", root.0.join("sized.json").display()))
        .stdout(Stdio::from(OwnedFd::from(writer)))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(
        text.contains("could not write selected source result"),
        "{text}"
    );
    assert!(!text.contains("panicked"), "{text}");
}

#[test]
fn doc_reports_truncated_static_arguments_without_panicking() {
    let root = SourceRoot::new("unitary fn f(q: Q<Bit>) -> Q<Bit> { g[");
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("doc")
        .arg(root.0.join("main.qli"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(
        stderr.contains("expected a static operation description"),
        "{stderr}"
    );
    assert!(!stderr.contains("panicked"), "{stderr}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn check_and_run_accept_source_roots_with_spaces_and_unicode() {
    let root = SourceRoot::new("observe fn main() -> Bit { 1 }");
    let source_root = root.0.join("source root 日本語");
    std::fs::create_dir(&source_root).unwrap();
    std::fs::rename(root.0.join("main.qli"), source_root.join("main.qli")).unwrap();
    for command in ["check", "run"] {
        let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg(command)
            .arg(&source_root)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        if command == "check" {
            assert!(stdout.contains(&source_root.display().to_string()));
        } else {
            assert_eq!(stdout, "1: 1.000000000000e0\n");
        }
    }
}

#[cfg(unix)]
#[test]
fn non_utf8_source_root_reports_an_io_error_without_panicking() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let root = SourceRoot::new("");
    let missing = root.0.join(OsStr::from_bytes(b"missing-\xff"));
    for command in ["check", "run"] {
        let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg(command)
            .arg(&missing)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(stderr.contains("missing-"), "{stderr}");
        assert!(!stderr.contains("panicked"), "{stderr}");
    }
}

#[cfg(unix)]
#[test]
fn non_utf8_command_reports_usage_without_panicking() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    // Every usage error reports its cause before the shared discovery help.
    let unknown = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("unknown-command")
        .arg(".")
        .output()
        .unwrap();
    assert_eq!(unknown.status.code(), Some(2), "{unknown:?}");
    assert!(unknown.stdout.is_empty());
    let stderr = String::from_utf8(unknown.stderr).unwrap();
    let (reason, usage) = stderr.split_once('\n').unwrap();
    assert_eq!(reason, "error: unknown source command \"unknown-command\"");
    assert!(usage.starts_with("usage:\n"));
    assert!(usage.contains("qleisli help ecosystem"));
    assert!(!usage.contains("panicked"));
    for (bytes, reason) in [
        (
            b"check\xff".as_slice(),
            "error: the source command must be UTF-8",
        ),
        (b"help\xff", "error: the source command must be UTF-8"),
        (
            b"--help\xff",
            r#"error: invalid or unsupported argument "--help\xFF""#,
        ),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg(OsStr::from_bytes(bytes))
            .arg(".")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(output.stdout.is_empty());
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(stderr.split_once('\n'), Some((reason, usage)));
    }
}

#[test]
fn doc_reads_one_file_and_does_not_claim_type_checking() {
    let root = SourceRoot::new(
        "//! Example module.\n/// A source-only claim.\npub unitary fn invalid() -> Q<Bit> { missing() }",
    );
    let path = root.0.join("documentation 日本語.qli");
    std::fs::rename(root.0.join("main.qli"), &path).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("doc")
        .arg(&path)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    let markdown = String::from_utf8(output.stdout).unwrap();
    assert!(markdown.contains("Example module."));
    assert!(markdown.contains("invalid (public)"));
    assert!(markdown.contains("no type, ownership or contract verification"));
    let check = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("check")
        .arg(&root.0)
        .output()
        .unwrap();
    assert_eq!(check.status.code(), Some(1));
}

#[test]
fn doc_reports_io_and_comment_errors_without_partial_output() {
    let root = SourceRoot::new("/// orphan");
    for path in [
        root.0.join("main.qli"),
        root.0.join("missing.qli"),
        root.0.clone(),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg("doc")
            .arg(path)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty());
        assert!(!output.stderr.is_empty());
    }
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("doc")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
}

#[test]
fn doc_rejects_unicode_tags_before_writing_markdown() {
    let source = include_str!(
        "fixtures/authoring_sessions/invisible-source-characters-v030/attempt-01/main.qli"
    );
    let tag = '\u{e0061}';
    let start = source.find(tag).unwrap();
    let end = start + tag.len_utf8();
    let root = SourceRoot::new(source);
    let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .arg("doc")
        .arg(root.0.join("main.qli"))
        .output()
        .unwrap();

    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty());
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(error.contains("U+E0061"), "{error}");
    assert!(error.contains(&format!("byte {start}..{end}")), "{error}");
    assert!(!error.contains(tag), "{error:?}");
}

// Linux filesystems permit non-UTF-8 directory names; macOS may reject them.
#[cfg(target_os = "linux")]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn check_and_run_accept_existing_non_utf8_source_roots() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let root = SourceRoot::new("observe fn main() -> Bit { 0 }");
    let source_root = root.0.join(OsStr::from_bytes(b"source-\xff"));
    std::fs::create_dir(&source_root).unwrap();
    std::fs::rename(root.0.join("main.qli"), source_root.join("main.qli")).unwrap();
    for command in ["check", "run"] {
        let output = Command::new(env!("CARGO_BIN_EXE_qleisli"))
            .arg(command)
            .arg(&source_root)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        if command == "check" {
            let expected_root = format!("checked source: {source_root:?}");
            assert_eq!(
                stdout.lines().next(),
                Some(expected_root.as_str()),
                "{stdout}"
            );
            assert!(stdout.contains("checker identity: unpinned\n"), "{stdout}");
            assert!(
                stdout.contains("entry request checked: false\n"),
                "{stdout}"
            );
            assert!(
                stdout.contains("source preservation: not proved\n"),
                "{stdout}"
            );
        } else {
            assert_eq!(stdout, "0: 1.000000000000e0\n");
        }
    }
}
