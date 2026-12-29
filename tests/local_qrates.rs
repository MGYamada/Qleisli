//! The ordinary checker consumes each immutable module with its actual owner.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use qleisli::qrate_graph::{
    Edge, FrozenGraph, Instance, check_graph, check_graph_with_work, linked_std_id,
};
use std::collections::BTreeMap;
use std::path::Path;

#[path = "../src/bin/qleisli/digest.rs"]
mod digest;

type Files = BTreeMap<String, Vec<u8>>;
type Inputs = BTreeMap<&'static str, Files>;

fn inputs() -> Inputs {
    [
        ("algebra", "tests/fixtures/authoring_sessions/local-qrate-graph-v034/attempt-01/algebra/Qlirgo.toml"),
        ("gates", "tests/fixtures/authoring_sessions/local-qrate-graph-v034/attempt-01/gates/Qlirgo.toml"),
        ("app", "tests/fixtures/authoring_sessions/local-qrate-graph-v034/attempt-01/app/Qlirgo.toml"),
    ].into_iter().map(|(name, manifest)| {
            let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(manifest);
            let root = path.parent().unwrap();
            let mut files = Files::from([("Qlirgo.toml".into(),std::fs::read(&path).unwrap())]);
            for label in match name {
                "app" => vec!["src/gates.qli", "src/main.qli"],
                _ => vec!["src/api.qli"],
            } {
                files.insert(
                    label.into(),
                    std::fs::read(root.join(label)).unwrap(),
                );
            }
            (name, files)
        })
        .collect()
}

fn graph<'a>(input: &'a Inputs, std_id: &'a str, checker: &'a str) -> FrozenGraph<'a> {
    let instances = input
        .iter()
        .map(|(&key, files)| {
            let target = match key {
                "app" => Some("gates"),
                "gates" => Some("algebra"),
                _ => None,
            };
            let direct = target
                .into_iter()
                .map(|dep| {
                    (
                        dep.into(),
                        Edge {
                            target: dep.into(),
                            path: format!("../{dep}"),
                            version: None,
                        },
                    )
                })
                .collect();
            (
                key,
                Instance {
                    manifest_label: "Qlirgo.toml",
                    version: "1.0.0",
                    source_root: "src",
                    files,
                    direct,
                },
            )
        })
        .collect();
    FrozenGraph {
        run: "first",
        host_image: "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        route: "developer",
        root: "app",
        instances,
        frontend: env!("CARGO_PKG_VERSION"),
        std_id,
        checker: Some(checker),
    }
}

#[test]
fn graph_binding_checks_the_full_closure_and_separates_storage() {
    let mut input = inputs();
    let std_id = linked_std_id().unwrap();
    let checker = "a".repeat(64);
    let mut request = graph(&input, &std_id, &checker);
    let original = request.bind().unwrap();
    request.run = "second";
    let rerun = request.bind().unwrap();
    assert_eq!(original.subject_id, rerun.subject_id);
    assert_ne!(original.request_id, rerun.request_id);
    request.route = "candidate";
    assert_ne!(request.bind().unwrap().request_id, rerun.request_id);
    request.route = "developer";
    request.checker = Some("not-a-digest");
    assert!(request.bind().is_err());
    request.checker = Some(&checker);
    request.std_id = "substitute";
    assert!(request.bind().is_err());
    request.std_id = &std_id;
    request.root = "gates";
    assert!(request.bind().is_err());
    request.root = "app";
    request
        .instances
        .get_mut("app")
        .unwrap()
        .direct
        .get_mut("gates")
        .unwrap()
        .path = "../override".into();
    assert!(request.bind().is_err());
    request.instances.get_mut("app").unwrap().direct.clear();
    assert!(request.bind().is_err());
    input
        .get_mut("algebra")
        .unwrap()
        .insert("docs/readme.md".into(), b"hello".to_vec());
    let metadata = graph(&input, &std_id, &checker).bind().unwrap();
    assert_eq!(original.subject_id, metadata.subject_id);
    assert_ne!(original.request_id, metadata.request_id);
    input
        .get_mut("algebra")
        .unwrap()
        .get_mut("src/api.qli")
        .unwrap()
        .push(b' ');
    let changed = graph(&input, &std_id, &checker).bind().unwrap();
    for key in ["app", "gates", "algebra"] {
        assert_ne!(
            original.instances[key].instance_id,
            changed.instances[key].instance_id
        );
    }
}

#[test]
fn a_missing_direct_edge_cannot_be_filled_by_a_transitive_or_interned_name() {
    let std_id = linked_std_id().unwrap();
    let checker = "a".repeat(64);
    for (reference, class) in [
        ("@algebra::api::keep", "undeclared_dependency"),
        ("__qg0_::keep", "unresolved_item"),
        ("@gates::local", "unresolved_item"),
    ] {
        let mut input = inputs();
        let main = input
            .get_mut("app")
            .unwrap()
            .get_mut("src/main.qli")
            .unwrap();
        *main = format!(
            "// @missing::ignored::x 日本語\n{}",
            std::str::from_utf8(main)
                .unwrap()
                .replace("@gates::api::run", reference)
        )
        .into_bytes();
        let error = check_graph(
            &graph(&input, &std_id, &checker),
            Some(Path::new("never-opened")),
        )
        .unwrap_err();
        assert_eq!(error.class, class);
        let primary = error.primary.unwrap();
        assert_eq!(primary.instance, "app");
        let span = primary.source.span;
        assert_eq!(
            &input["app"]["src/main.qli"][span.start..span.end],
            reference.as_bytes()
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn captured_graph_reexports_keep_the_checked_origin() {
    let kernel = std::env::var_os("QLEISLI_KERNEL").unwrap();
    let path = std::fs::canonicalize(kernel).unwrap();
    let digest = digest::sha256(&std::fs::read(&path).unwrap());
    let std_id = linked_std_id().unwrap();
    let input = inputs();
    let request = graph(&input, &std_id, &digest);
    // Exercise a relative path without changing process-wide working state.
    #[cfg(unix)]
    let selected = {
        let cwd = std::env::current_dir().unwrap().canonicalize().unwrap();
        let mut relative = std::path::PathBuf::new();
        for _ in cwd.strip_prefix("/").unwrap().components() {
            relative.push("..");
        }
        relative.join(path.strip_prefix("/").unwrap())
    };
    #[cfg(not(unix))]
    let selected = path.clone();
    let (result, observed) = check_graph_with_work(&request, Some(&selected));
    let report = result.unwrap();
    let work = observed.unwrap();
    assert_eq!(work.limit, 1_000_000);
    assert_eq!(work.next_requested, None);
    assert!(work.used < work.limit);
    assert_eq!(
        work.by_instance.keys().collect::<Vec<_>>(),
        request.instances.keys().collect::<Vec<_>>()
    );
    assert!(work.by_instance["app"] > 0 && work.by_instance["gates"] > 0);
    assert_eq!(
        work.used,
        work.by_instance.values().sum::<usize>() + work.bundled + work.outside_bodies
    );
    assert_eq!(&request.bind().unwrap(), report.binding());
    let checked = report.ordinary().unwrap();
    assert!(checked.native_decisions().complete());
    assert!(
        checked
            .native_decisions()
            .checker_paths()
            .all(|p| p == path)
    );
    assert!(checked.concrete_local_roots() >= 6);
    let origins = report.origins();
    assert_eq!(origins["gates::api::State"], "algebra::api::State");
    assert_eq!(origins["app::main::State"], "algebra::api::State");
    assert_eq!(origins["app::main::@gates::api::run"], "gates::api::run");
    assert_eq!(origins["app::main::gates::local"], "app::gates::local");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn variant_type_prefixes_are_distinct_from_module_paths() {
    let path = std::fs::canonicalize(std::env::var_os("QLEISLI_KERNEL").unwrap()).unwrap();
    let digest = digest::sha256(&std::fs::read(&path).unwrap());
    let std_id = linked_std_id().unwrap();
    let mut input = inputs();
    let app = input.get_mut("app").unwrap();
    app.insert(
        "src/State.qli".into(),
        b"pub classical fn echo(x: Bit) -> Bit { x }\n".to_vec(),
    );
    app.get_mut("src/main.qli").unwrap().extend_from_slice(
        br#"
pub classical fn label() -> State { State::Zero }
pub classical fn read(x: State) -> Bit {
    match x { State::Zero => State::echo(0), State::One => 0 }
}
pub classical fn qualified() -> State { @gates::api::State::One }
"#,
    );
    let gates = input.get_mut("gates").unwrap();
    gates.insert(
        "src/api/State.qli".into(),
        b"pub classical fn other(x: Bit) -> Bit { x }\n".to_vec(),
    );
    let algebra = input.get_mut("algebra").unwrap();
    algebra.insert(
        "src/State.qli".into(),
        b"pub classical fn local(x: Bit) -> Bit { x }\n".to_vec(),
    );
    algebra
        .get_mut("src/api.qli")
        .unwrap()
        .extend_from_slice(b"\npub classical fn zero() -> State { State::Zero }\n");
    let request = graph(&input, &std_id, &digest);
    let report = check_graph(&request, Some(&path)).unwrap();
    let origins = report.origins();
    assert_eq!(origins["app::main::State::echo"], "app::State::echo");
    assert_eq!(
        origins["app::main::@gates::api::State::One"],
        "algebra::api::State"
    );
}

#[test]
fn selections_bind_the_manifest_label_and_all_original_file_bytes() {
    let std_id = linked_std_id().unwrap();
    let checker = "a".repeat(64);
    let mut input = inputs();
    let app = input.get_mut("app").unwrap();
    app.insert("Qargo.toml".into(), app["Qlirgo.toml"].clone());
    let mut request = graph(&input, &std_id, &checker);
    let conventional = request.bind().unwrap();
    request.instances.get_mut("app").unwrap().manifest_label = "Qargo.toml";
    let explicit = request.bind().unwrap();
    assert_ne!(conventional.request_id, explicit.request_id);
    assert_eq!(conventional.subject_id, explicit.subject_id);
    assert_eq!(
        conventional.instances["app"].input_id,
        explicit.instances["app"].input_id
    );
    assert_eq!(explicit.instances["app"].manifest_label, "Qargo.toml");
    request.instances.get_mut("app").unwrap().manifest_label = "Missing.toml";
    assert!(request.bind().is_err());
    let app = input.get_mut("app").unwrap();
    let custom = app.remove("Qlirgo.toml").unwrap();
    app.insert("Custom.toml".into(), custom);
    let mut request = graph(&input, &std_id, &checker);
    request.instances.get_mut("app").unwrap().manifest_label = "Custom.toml";
    assert_ne!(
        request.bind().unwrap().instances["app"].input_id,
        explicit.instances["app"].input_id
    );
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn grouped_imports_use_expanded_modules_and_original_leaf_spans() {
    let path = std::fs::canonicalize(std::env::var_os("QLEISLI_KERNEL").unwrap()).unwrap();
    let digest = digest::sha256(&std::fs::read(&path).unwrap());
    let std_id = linked_std_id().unwrap();
    let mut input = inputs();
    input.get_mut("gates").unwrap().insert("src/extras/math.qli".into(),
        b"pub classical fn identity(x: Bit) -> Bit { x }\nclassical fn hidden(x: Bit) -> Bit { x }\n".to_vec());
    let group = "// 日本語\npub use @gates::{api::{run, State}, extras::math::identity};\n";
    let main = format!(
        "{group}use {{gates::local}};\npub unitary fn f(q: Q<State>) -> Q<State> {{ run(q) }}\n"
    );
    input
        .get_mut("app")
        .unwrap()
        .insert("src/main.qli".into(), main.as_bytes().to_vec());
    for short in [
        main.replace("use @", "use@"),
        main.replace("@gates", "@ /* alias @ ignored */ gates"),
        main.replace(
            "pub use @gates::{api::{run, State}, extras::math::identity};",
            "use@gates::api::run; use@gates::api::State;",
        ),
    ] {
        input
            .get_mut("app")
            .unwrap()
            .insert("src/main.qli".into(), short.into_bytes());
        check_graph(&graph(&input, &std_id, &digest), Some(&path)).unwrap();
    }
    input
        .get_mut("app")
        .unwrap()
        .insert("src/main.qli".into(), main.as_bytes().to_vec());
    let report = check_graph(&graph(&input, &std_id, &digest), Some(&path)).unwrap();
    assert_eq!(report.origins()["app::main::State"], "algebra::api::State");
    assert_eq!(
        report.origins()["app::main::identity"],
        "gates::extras::math::identity"
    );
    assert_eq!(report.origins()["app::main::local"], "app::gates::local");
    for (changed, item, class) in [
        (main.replace("identity", "hidden"), "hidden", "private_item"),
        (
            main.replace("run(q)", "@algebra::api::keep(q)"),
            "@algebra::api::keep",
            "undeclared_dependency",
        ),
        (
            main.replace("math::identity", "@math::identity"),
            "@",
            "parse",
        ),
    ] {
        input
            .get_mut("app")
            .unwrap()
            .insert("src/main.qli".into(), changed.as_bytes().to_vec());
        let e = check_graph(&graph(&input, &std_id, &digest), Some(&path)).unwrap_err();
        assert_eq!(e.class, class, "{e:?}");
        let span = e.primary.unwrap().source.span;
        assert_eq!(&changed[span.start..span.end], item);
    }
}

#[test]
fn validate_nested_inputs_and_prefer_current_dependency_manifest() {
    let id = linked_std_id().unwrap();
    let checker = "a".repeat(64);
    for root in ["tests", "docs"] {
        let mut input = inputs();
        input
            .get_mut("app")
            .unwrap()
            .insert(format!("{root}/a/Qlirgo.toml"), b"malformed".to_vec());
        let request = graph(&input, &id, &checker);
        assert!(request.bind().is_err());
    }
    let mut input = inputs();
    let gates = input.get_mut("gates").unwrap();
    gates.insert("Qargo.toml".into(), gates["Qlirgo.toml"].clone());
    let mut request = graph(&input, &id, &checker);
    request.bind().unwrap();
    request.instances.get_mut("gates").unwrap().manifest_label = "Qargo.toml";
    assert!(request.bind().is_err());
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn grouped_import_preserves_embedded_work_limit_site() {
    let path = std::fs::canonicalize(std::env::var_os("QLEISLI_KERNEL").unwrap()).unwrap();
    let digest = digest::sha256(&std::fs::read(&path).unwrap());
    let std_id = linked_std_id().unwrap();
    let mut input = inputs();
    input.retain(|name, _| *name == "app");
    let app = input.get_mut("app").unwrap();
    app.remove("src/gates.qli");
    let manifest = std::str::from_utf8(&app["Qlirgo.toml"])
        .unwrap()
        .split("[dependencies]")
        .next()
        .unwrap()
        .to_owned();
    app.insert("Qlirgo.toml".into(), manifest.into_bytes());
    let mut source =
        "use std::{\n    gate::s,\n};\n\nunitary fn layer0(q: Q<Bit>) -> Q<Bit> { h(h(q)) }\n"
            .to_owned();
    for n in 1..=15 {
        let prev = n - 1;
        source.push_str(&format!(
            "unitary fn layer{n}(q: Q<Bit>) -> Q<Bit> {{ layer{prev}(layer{prev}(q)) }}\n"
        ));
    }
    source.push_str("pub observe fn main() -> Bit { measure_z(s(layer15(init0()))) }\n");
    app.insert("src/main.qli".into(), source.into_bytes());
    let mut request = graph(&input, &std_id, &digest);
    request.instances.get_mut("app").unwrap().direct.clear();
    let error = check_graph(&request, Some(&path)).unwrap_err();
    assert!(
        error.message.contains("requested at main:6:42"),
        "{error:?}"
    );
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn distinct_origins_and_user_identifiers_survive_interning() {
    let path = std::fs::canonicalize(std::env::var_os("QLEISLI_KERNEL").unwrap()).unwrap();
    let digest = digest::sha256(&std::fs::read(&path).unwrap());
    let std_id = linked_std_id().unwrap();
    let mut input = inputs();
    let app = input.get_mut("app").unwrap();
    app.insert("src/main/gates.qli".into(), b"use gates::local;\n".to_vec());
    app.insert(
        "src/main.qli".into(),
        b"pub unitary fn f(q: Q<Bit>) -> Q<Bit> { gates::local(q) }\n".to_vec(),
    );
    let report = check_graph(&graph(&input, &std_id, &digest), Some(&path)).unwrap();
    for key in [
        "app::main#reference:gates::local",
        "app::main::gates#import:local",
    ] {
        assert_eq!(report.origins()[key], "app::gates::local");
    }
    input.get_mut("app").unwrap().insert(
        "src/main.qli".into(),
        b"pub unitary fn f(q: Q<Bit>) -> Q<Bit> { prefix__qg0_suffix(q) }\n".to_vec(),
    );
    let error = check_graph(&graph(&input, &std_id, &digest), Some(&path)).unwrap_err();
    assert!(error.message.contains("prefix__qg0_suffix"), "{error:?}");
}

#[test]
fn graph_roots_use_the_ordinary_qrate_component_rules() {
    let std_id = linked_std_id().unwrap();
    let checker = "a".repeat(64);
    for root in [
        "./src",
        "src/./",
        "TARGET",
        "src/target",
        "src/../src",
        "./",
    ] {
        let mut input = inputs();
        let manifest = input
            .get_mut("app")
            .unwrap()
            .get_mut("Qlirgo.toml")
            .unwrap();
        *manifest = String::from_utf8(manifest.clone())
            .unwrap()
            .replace("\"src\"", &format!("\"{root}\""))
            .into_bytes();
        let mut request = graph(&input, &std_id, &checker);
        if matches!(root, "./src" | "src/./") {
            let canonical = request.bind().unwrap();
            request.instances.get_mut("app").unwrap().source_root = root;
            assert_eq!(request.bind().unwrap(), canonical);
            request.instances.get_mut("app").unwrap().source_root = "other";
            assert!(request.bind().is_err());
        } else {
            request.instances.get_mut("app").unwrap().source_root = root;
            let error = request.bind().unwrap_err();
            assert!(error.message.contains("[source].root"), "{error:?}");
            if root.to_ascii_lowercase().contains("target") {
                assert!(error.message.contains("target build directory"));
            }
        }
    }
}

#[test]
fn nested_roots_keep_portable_file_labels() {
    let std_id = linked_std_id().unwrap();
    let checker = "a".repeat(64);
    for (root, valid) in [
        ("sources/./quantum", true),
        ("sources/quantum", true),
        (r"sources\\quantum", false),
    ] {
        let mut input = inputs();
        let files = input.get_mut("app").unwrap();
        for module in ["main", "gates"] {
            let bytes = files.remove(&format!("src/{module}.qli")).unwrap();
            files.insert(format!("sources/quantum/{module}.qli"), bytes);
        }
        let manifest = files.get_mut("Qlirgo.toml").unwrap();
        *manifest = String::from_utf8(manifest.clone())
            .unwrap()
            .replace("\"src\"", &format!("\"{root}\""))
            .replace("\"docs\"", "\"other/docs\"")
            .replace("\"tests\"", "\"other/tests\"")
            .into_bytes();
        let mut request = graph(&input, &std_id, &checker);
        request.instances.get_mut("app").unwrap().source_root = "sources/quantum";
        let result = request.bind();
        if valid {
            assert_eq!(
                result.unwrap().instances["app"].modules["main"],
                "sources/quantum/main.qli"
            );
        } else {
            assert!(result.unwrap_err().message.contains("portable"));
        }
    }
}

#[test]
fn manifest_depth_is_preflighted_in_a_child() {
    const CHILD: &str = "QLEISLI_GRAPH_MANIFEST_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "manifest_depth_is_preflighted_in_a_child"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        return;
    }
    let key = vec!["a"; 79].join(".");
    let value = (0..79).fold("1".to_owned(), |value, _| format!("{{{key}={value}}}"));
    let source = format!("schema-version=2\nx={value}\n[qrate]\nedition='2026'\n");
    assert!(source.len() < 65_536);
    let std_id = linked_std_id().unwrap();
    let checker = "a".repeat(64);
    for label in ["Qlirgo.toml", "src/Qargo.toml"] {
        let mut input = inputs();
        input
            .get_mut("app")
            .unwrap()
            .insert(label.into(), source.as_bytes().to_vec());
        let error = graph(&input, &std_id, &checker).bind().unwrap_err();
        assert_eq!(error.class, "invalid_graph");
        assert!(
            error.message.contains("manifest nesting limit of 64"),
            "{error:?}"
        );
    }
}

#[test]
fn grouped_import_limits_span_the_captured_graph() {
    let mut input = inputs();
    let names = (0..128).map(|i| format!("item{i}")).collect::<Vec<_>>();
    let grouped = format!("use support::{{{}}};", names.join(", "));
    let files = input.get_mut("algebra").unwrap();
    files.insert(
        "src/support.qli".into(),
        names
            .iter()
            .fold(String::new(), |source, s| {
                format!("{source}pub classical fn {s}() -> Unit {{ () }}\n")
            })
            .into_bytes(),
    );
    for i in 0..512 {
        files.insert(format!("src/m{i:04}.qli"), grouped.as_bytes().to_vec());
    }
    files.insert("src/m0512.qli".into(), b"use support::{item0};".to_vec());
    let std_id = linked_std_id().unwrap();
    let checker = "a".repeat(64);
    let failure =
        check_graph(&graph(&input, &std_id, &checker), Some(Path::new("unused"))).unwrap_err();
    assert!(
        failure.message.contains("65536 copied identifiers"),
        "{failure:?}"
    );
    assert_eq!(failure.primary.unwrap().instance, "algebra");
}

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn graph_path_hints_respect_local_modules_and_public_items() {
    let path = std::fs::canonicalize(std::env::var_os("QLEISLI_KERNEL").unwrap()).unwrap();
    let checker = digest::sha256(&std::fs::read(&path).unwrap());
    let std_id = linked_std_id().unwrap();
    for (spelling, hint) in [
        ("@app::gates::run", "only for dependencies"),
        ("@std::gate::x", "bundled"),
        ("@gates::api", "Import an item"),
        ("crate::gates::run", "source root"),
        ("self::gates::run", "source root"),
        ("super::gates::run", "source root"),
    ] {
        let mut input = inputs();
        input.get_mut("app").unwrap().insert(
            "src/main.qli".into(),
            format!("use {spelling}; fn main() -> Bit {{ 0 }}").into_bytes(),
        );
        let failure = check_graph(&graph(&input, &std_id, &checker), Some(&path)).unwrap_err();
        assert!(failure.message.contains(hint), "{spelling}: {failure:?}");
    }
    for (spelling, local, expect) in [
        ("gates::api::run", false, true),
        ("gates::api::run", true, false),
        ("@gates::run", false, true),
    ] {
        let mut input = inputs();
        let files = input.get_mut("app").unwrap();
        if !local {
            files.remove("src/gates.qli");
        }
        let text = format!(
            "use @gates::api::State; pub unitary fn f(q:Q<State>)->Q<State>{{ {spelling}(q) }}"
        );
        files.insert("src/main.qli".into(), text.into_bytes());
        let failure = check_graph(&graph(&input, &std_id, &checker), Some(&path)).unwrap_err();
        assert_eq!(
            failure.message.contains("@gates::api::run"),
            expect,
            "{failure:?}"
        );
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn graph_expansion_reports_all_reachable_instances_even_for_a_partial_check() {
    let path = std::fs::canonicalize(std::env::var_os("QLEISLI_KERNEL").unwrap()).unwrap();
    let digest = digest::sha256(&std::fs::read(&path).unwrap());
    let std_id = linked_std_id().unwrap();
    let mut input = inputs();
    let mut body = String::from("use std::transform::qft3;\n");
    for i in 0..10 {
        body.push_str(&format!("pub unitary fn f{i}(q: Q<((Bit, Bit), Bit)>) -> Q<((Bit, Bit), Bit)> {{ adjoint(qft3)(q) }}\n"));
    }
    for files in input.values_mut() {
        files.retain(|key, _| key == "Qlirgo.toml");
        files.insert("src/api.qli".into(), body.as_bytes().to_vec());
    }
    let request = graph(&input, &std_id, &digest);
    let (result, observed) = check_graph_with_work(&request, Some(&path));
    let failure = result.unwrap_err();
    assert_eq!(failure.class, "limit", "{failure:?}");
    let work = observed.unwrap();
    assert_eq!(work.limit, 1_000_000);
    assert!(work.next_requested.unwrap() > work.limit - work.used);
    assert_eq!(
        work.used,
        work.by_instance.values().sum::<usize>() + work.bundled + work.outside_bodies
    );
    assert!(
        work.by_instance
            .values()
            .filter(|&&units| units > 0)
            .count()
            >= 2
    );
    for name in ["algebra", "gates", "app"] {
        assert!(
            failure
                .message
                .contains(&format!("{name}={}", work.by_instance[name])),
            "{failure:?}"
        );
    }
    assert!(failure.message.contains("unreachable from the root"));
    assert!(!failure.message.contains("__qg"), "{failure:?}");
}
