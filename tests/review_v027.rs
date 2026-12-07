//! Regression cases for GitHub issues #211, #212 and #214.
mod common;

use common::SourceRoot;
use qleisli::frontend::compile::{ErrorCode, check_project};
use qleisli::frontend::project::manifest_warnings;
use std::{fs, path::Path, process::Command};

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn unused_manifest_warnings_point_to_key_tokens() {
    let root = SourceRoot::new("observe fn main()->Unit{()}");
    let manifest = "schema-version=2\n[qrate]\nedition='2026'\n[source]\nroot='src'\nrooot='typo'\n[docs]\n'unknown.key'='typo'\n";
    root.write("Qargo.toml", manifest);
    fs::create_dir(root.0.join("src")).unwrap();
    fs::rename(root.0.join("main.qli"), root.0.join("src/main.qli")).unwrap();

    let mut cli = Command::new(env!("CARGO_BIN_EXE_qleisli"));
    cli.args(["check", ".", "--qrate"]).current_dir(&root.0);
    let text = cli.output().unwrap();
    let json = cli.arg("--format=json").output().unwrap();
    assert!(
        text.status.success() && json.status.success(),
        "{text:?} {json:?}"
    );
    let text = String::from_utf8(text.stderr).unwrap();
    let json = String::from_utf8(json.stdout).unwrap();
    for (key, token, line) in [
        ("source.rooot", "rooot", 6),
        ("docs.unknown.key", "'unknown.key'", 8),
    ] {
        let start = manifest.find(token).unwrap();
        let end = start + token.len();
        let message = format!("unused manifest key `{key}`");
        assert!(
            text.contains(&format!("../Qargo.toml:{line}:1: warning: {message}")),
            "{text}"
        );
        assert!(
            json.contains(&format!(r#""message":"{message};"#)),
            "{json}"
        );
        assert!(json.contains(&format!(r#""primary":{{"path":"../Qargo.toml","start":{start},"end":{end},"line":{line},"column":1}}"#)), "{json}");
    }
}

#[test]
fn source_usage_diagnostics_name_rejected_options() {
    for (arguments, reason) in [
        (&["sample", ".", "--shots=3"][..], "requires --seed"),
        (
            &["sample", ".", "--shots=0", "--seed=1"][..],
            "--shots must be",
        ),
        (&["check", ".", "--format=xml"][..], "--format=xml"),
        (
            &["check", ".", "--show-exact-zeros"][..],
            "--show-exact-zeros",
        ),
        (
            &["run", ".", "--lean-kernel=k", "--lean-kernel=k"][..],
            "--lean-kernel=k",
        ),
        (
            &[
                "sample",
                "--entry=main::f",
                "--module=main=main.qli",
                "--shots=3",
            ][..],
            "requires --seed",
        ),
    ] {
        let mut cli = Command::new(env!("CARGO_BIN_EXE_qleisli"));
        cli.args(arguments);
        let text = cli.output().unwrap();
        let json = cli.arg("--format=json").output().unwrap();
        assert_eq!(text.status.code(), Some(2), "{text:?}");
        assert_eq!(json.status.code(), Some(2), "{json:?}");
        let text = String::from_utf8(text.stderr).unwrap();
        let json = String::from_utf8(json.stdout).unwrap();
        assert!(text.lines().next().unwrap().contains(reason), "{text}");
        assert!(text.contains("\nusage:"), "{text}");
        assert!(
            json.contains(r#""code":"usage""#) && json.contains(reason),
            "{json}"
        );
        assert!(!json.contains("usage:"), "{json}");
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn unused_manifest_warnings_are_host_independent_and_located() {
    for relative in [None, Some("src"), Some("src/nested")] {
        let mut outputs = Vec::new();
        for _ in 0..2 {
            let root = SourceRoot::new("observe fn main()->Unit{()}");
            let selection = relative.map_or(String::new(), |r| format!("[source]\nroot='{r}'\n"));
            root.write(
                "Qargo.toml",
                &format!("schema-version=2\nunused=true\n[qrate]\nedition='2026'\n{selection}"),
            );
            if let Some(relative) = relative {
                fs::create_dir_all(root.0.join(relative)).unwrap();
                fs::rename(
                    root.0.join("main.qli"),
                    root.0.join(relative).join("main.qli"),
                )
                .unwrap();
            }
            let warning = manifest_warnings(&root.0).unwrap().remove(0);
            assert!(
                !warning.message.contains(&root.0.display().to_string()),
                "{warning:?}"
            );
            assert_eq!(
                warning.primary.unwrap().path,
                root.0.canonicalize().unwrap().join("Qargo.toml")
            );
            for json in [false, true] {
                let mut command = Command::new(env!("CARGO_BIN_EXE_qleisli"));
                command.arg("check").arg(&root.0);
                if relative.is_some() {
                    command.arg("--qrate");
                }
                if json {
                    command.arg("--format=json");
                }
                let output = command.output().unwrap();
                assert!(output.status.success(), "{output:?}");
                let text =
                    String::from_utf8(if json { output.stdout } else { output.stderr }).unwrap();
                assert!(!text.contains(&root.0.display().to_string()), "{text}");
                if json {
                    assert!(text.contains("\"severity\":\"warning\""), "{text}");
                    assert!(!text.contains("\"primary\":null"), "{text}");
                    let label = relative.map_or("Qargo.toml".to_string(), |r| {
                        format!(
                            "{}Qargo.toml",
                            "../".repeat(Path::new(r).components().count())
                        )
                    });
                    assert!(text.contains(&format!("\"path\":\"{label}\"")), "{text}");
                }
                outputs.push(text);
            }
        }
        assert_eq!(outputs[..2], outputs[2..]);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn project_commands_warn_for_nested_and_qrate_selecting_manifests() {
    const CLEAN: &str = "schema-version=2\n[qrate]\nedition='2026'\n";
    const NOISY: &str =
        "schema-version=2\nunused=true\n[qrate]\nedition='2026'\n[dependencies]\nfoo='1'\n";
    for qrate in [false, true] {
        let root = SourceRoot::new("observe fn main() -> Bit { measure_z(h(init0())) }");
        let warning_path = if qrate {
            root.write("Qargo.toml", &format!("{NOISY}[source]\nroot='src'\n"));
            fs::create_dir(root.0.join("src")).unwrap();
            fs::rename(root.0.join("main.qli"), root.0.join("src/main.qli")).unwrap();
            root.write("src/Qlirgo.toml", CLEAN);
            "../Qargo.toml"
        } else {
            fs::create_dir(root.0.join("sub")).unwrap();
            root.write("sub/lib.qli", "pub fn helper() -> Bit { 1 }");
            root.write("sub/Qlirgo.toml", NOISY);
            "sub/Qlirgo.toml"
        };
        for command in ["check", "run", "sample", "emit-ir"] {
            for json in [false, true] {
                let mut cli = Command::new(env!("CARGO_BIN_EXE_qleisli"));
                cli.arg(command).arg(&root.0);
                if qrate {
                    cli.arg("--qrate");
                }
                if command == "sample" {
                    cli.args(["--shots=1", "--seed=0"]);
                }
                if command == "emit-ir" {
                    let output = if json { "json.qirf" } else { "text.qirf" };
                    cli.arg(format!("--output={}", root.0.join(output).display()));
                }
                if json {
                    cli.arg("--format=json");
                }
                let output = cli.output().unwrap();
                assert!(
                    output.status.success(),
                    "{command} {qrate} {json}: {output:?}"
                );
                let text =
                    String::from_utf8(if json { output.stdout } else { output.stderr }).unwrap();
                for key in ["dependencies", "unused"] {
                    assert_eq!(
                        text.matches(&format!("unused manifest key `{key}`"))
                            .count(),
                        1,
                        "{text}"
                    );
                }
                if json {
                    assert_eq!(text.matches(r#""severity":"warning""#).count(), 2, "{text}");
                    assert_eq!(
                        text.matches(&format!(r#""path":"{warning_path}""#)).count(),
                        2,
                        "{text}"
                    );
                } else {
                    assert_eq!(
                        text.matches("warning: unused manifest key").count(),
                        2,
                        "{text}"
                    );
                }
            }
        }
    }
}

fn emit(root: &SourceRoot, destination: &Path) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_qleisli"))
        .args(["emit-proposal", "--entry=main::f"])
        .arg(format!(
            "--module=main={}",
            root.0.join("main.qli").display()
        ))
        .arg(format!("--output={}", destination.display()))
        .output()
        .unwrap()
}

#[test]
fn sized_proposal_never_overwrites_an_existing_file_or_source() {
    let source = "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q }";
    let root = SourceRoot::new(source);
    root.write("existing.json", "retain this artifact");
    for (name, expected) in [
        ("existing.json", "retain this artifact"),
        ("main.qli", source),
    ] {
        let path = root.0.join(name);
        let output = emit(&root, &path);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty());
        assert_eq!(fs::read_to_string(path).unwrap(), expected);
    }
    assert_eq!(emit(&root, &root.0).status.code(), Some(1));
    let fresh = root.0.join("fresh.json");
    assert!(emit(&root, &fresh).status.success());
    assert!(
        fs::read_to_string(fresh)
            .unwrap()
            .contains("qleisli.hierarchical-ir")
    );
    assert!(
        fs::read_dir(&root.0).unwrap().all(|p| !p
            .unwrap()
            .file_name()
            .to_string_lossy()
            .ends_with(".tmp"))
    );
}

#[cfg(unix)]
#[test]
fn sized_proposal_never_follows_destination_symlinks() {
    let root = SourceRoot::new("pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q }");
    root.write("target.json", "retain target");
    for target in ["target.json", "missing.json"] {
        let link = root.0.join(format!("link-{target}"));
        std::os::unix::fs::symlink(root.0.join(target), &link).unwrap();
        let output = emit(&root, &link);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(
            fs::symlink_metadata(&link)
                .unwrap()
                .file_type()
                .is_symlink()
        );
    }
    assert_eq!(
        fs::read_to_string(root.0.join("target.json")).unwrap(),
        "retain target"
    );
    assert!(!root.0.join("missing.json").exists());
}

#[test]
fn local_only_call_names_reach_the_lowerers_diagnostics() {
    for (source, message) in [
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{let f=q;f(f)}",
            "a local value is not callable",
        ),
        (
            "unitary fn bad(f:Q<Bit>)->Q<Bit>{f(f)}",
            "a local value is not callable",
        ),
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{let f=1;f(q)}",
            "a local value is not callable",
        ),
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{let (f,u)=(q,());f(f)}",
            "a local value is not callable",
        ),
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{let f=q;let q=f;f(q)}",
            "a local value is not callable",
        ),
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{let f=q;adjoint(f)(f)}",
            "static operation requires a function name, not a local value",
        ),
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{let f=q;power(f,0)(f)}",
            "a local or spent runtime value cannot be a static operation",
        ),
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{if 1{let f=q;f(f)}else{q}}",
            "a local value is not callable",
        ),
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{let f=1;apply_contract(f,f,q)}",
            "apply_contract requires function names, not local values",
        ),
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{let f=1;with_computed(q,f){|a|a}}",
            "with_computed requires a classical function name",
        ),
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{with_computed(q,p){|f|f(f)}} classical fn p(b:Bit)->Bit{b}",
            "a local value is not callable",
        ),
    ] {
        let root = SourceRoot::new(source);
        let error = check_project(&root.0).unwrap_err();
        assert_eq!(error.code, ErrorCode::TypeMismatch, "{source}\n{error}");
        assert_eq!(error.message, message, "{source}\n{error}");
        assert_eq!(&source[error.span.start..error.span.end], "f");
    }
}

#[test]
fn dependency_scopes_do_not_hide_unknown_names_or_recursive_initializers() {
    for (source, expected) in [
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{if 1{let f=1;()}else{()};f(q)}",
            ErrorCode::UnknownName,
        ),
        (
            "unitary fn bad(q:Q<Bit>)->Q<Bit>{f(q);let f=q;f}",
            ErrorCode::UnknownName,
        ),
        (
            "unitary fn f(q:Q<Bit>)->Q<Bit>{let f=f(q);f}",
            ErrorCode::RecursiveCall,
        ),
        (
            "unitary fn unused(q:Q<Bit>)->Q<Bit>{missing(q)}",
            ErrorCode::UnknownName,
        ),
    ] {
        let root = SourceRoot::new(source);
        assert_eq!(
            check_project(&root.0).unwrap_err().code,
            expected,
            "{source}"
        );
    }
}

#[test]
fn basis_and_coherent_lift_bindings_are_not_global_dependencies() {
    for source in [
        "classical fn bad(f:Bit)->Bit{f(f)}",
        "unitary fn bad(q:Q<Bit>)->Q<Bit>{basis q as f { f(f) }}",
    ] {
        let root = SourceRoot::new(source);
        let error = check_project(&root.0).unwrap_err();
        assert_eq!(error.code, ErrorCode::TypeMismatch, "{source}\n{error}");
        assert_eq!(error.message, "a basis value is not callable");
    }
}

#[test]
fn local_static_argument_reports_its_type_at_the_original_argument() {
    let source = "unitary fn apply[const U:Op<Bit>](q:Q<Bit>)->Q<Bit> requires Applicable(U){U(q)}
unitary fn bad(q:Q<Bit>)->Q<Bit>{apply[q](q)}";
    let root = SourceRoot::new(source);
    let error = check_project(&root.0).unwrap_err();
    assert_eq!(error.code, ErrorCode::TypeMismatch);
    assert_eq!(
        error.message,
        "a local or spent runtime value cannot be a static operation"
    );
    assert_eq!(
        error.span.start,
        source.rfind("apply[q]").unwrap() + "apply[".len()
    );
}
