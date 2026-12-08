use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use qleisli::frontend::compile::{ErrorCode, check_project};
use qleisli::frontend::project::{ImportOrigin, ModuleOrigin, Project, ProjectError};

#[test]
#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
fn nominal_imports_keep_original_type_metadata_through_public_reexports() {
    use qleisli::frontend::ast::FnKind;
    use qleisli::frontend::project::ImportKind;
    let root = TempRoot::new();
    root.write(
        "main.qli",
        "use alias::Tri; use leaf::f; fn main()->Unit{()}",
    );
    root.write("alias.qli", "pub use leaf::Tri;");
    let leaf = "pub enum Tri { A, B, C } pub fn f()->Unit{()}";
    root.write("leaf.qli", leaf);
    let project = Project::load(root.path()).unwrap();
    let imported = &project.module("main").unwrap().imports["Tri"];
    assert_eq!(imported.kind, ImportKind::Type);
    assert_eq!(imported.module, "leaf");
    assert_eq!(imported.name, "Tri");
    assert_eq!(imported.origin, ImportOrigin::Local);
    assert_eq!(
        &leaf[imported.declaration_span.start..imported.declaration_span.end],
        "pub enum Tri { A, B, C }"
    );
    let function = &project.module("main").unwrap().imports["f"];
    assert_eq!(function.kind, ImportKind::Function(FnKind::Inferred));
    assert_eq!(
        &leaf[function.declaration_span.start..function.declaration_span.end],
        "pub fn f()->Unit{()}"
    );
    check_project(root.path()).unwrap();
}

static NEXT_ROOT: AtomicU64 = AtomicU64::new(0);

struct TempRoot {
    path: PathBuf,
}

impl TempRoot {
    fn new() -> Self {
        let timestamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "qleisli-project-{}-{timestamp}-{}",
            std::process::id(),
            NEXT_ROOT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        fs::write(path.join("Qargo.toml"), include_str!("Qargo.toml")).unwrap();
        Self { path }
    }

    fn write(&self, relative: &str, source: &str) {
        let path = self.path.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, source).unwrap();
    }

    fn path(&self) -> &Path {
        &self.path
    }

    fn write_import_chain(&self, count: usize, last_dependency: Option<usize>) {
        for index in 0..count {
            let dependency = if index + 1 < count {
                Some(index + 1)
            } else {
                last_dependency
            };
            let import = dependency
                .map_or_else(String::new, |next| format!("use m{next:04}::f{next:04};\n"));
            self.write(
                &format!("m{index:04}.qli"),
                &format!("// π\n{import}pub classical fn f{index:04}(x: Bit) -> Bit {{ x }}\n"),
            );
        }
    }
}

impl Drop for TempRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn load_on_small_stack(root: &Path) -> Result<Project, ProjectError> {
    let root = root.to_owned();
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || Project::load(&root))
        .unwrap()
        .join()
        .unwrap()
}

#[test]
fn grouped_import_expansion_is_bounded_across_project_modules() {
    use std::fmt::Write as _;

    let root = TempRoot::new();
    let names = (0..128)
        .map(|index| format!("item{index}"))
        .collect::<Vec<_>>();
    let mut support = String::new();
    for name in &names {
        writeln!(support, "pub classical fn {name}() -> Unit {{ () }}").unwrap();
    }
    root.write("support.qli", &support);
    let grouped = format!("use support::{{{}}};", names.join(", "));
    for index in 0..511 {
        root.write(&format!("m{index:04}.qli"), &grouped);
    }
    let project = Project::load_with_policy(root.path(), Default::default()).unwrap();
    assert_eq!(project.module("m0510").unwrap().imports.len(), 128);
    drop(project);

    let last = "use support::{item0};";
    root.write("m0511.qli", &grouped);
    root.write("m0512.qli", last);
    let error = Project::load_with_policy(root.path(), Default::default())
        .map(|_| ())
        .expect_err("one extra grouped import exceeds the project-wide expansion limit");
    assert_eq!(error.code, "limit");
    assert!(error.message.contains("65536 copied identifiers"));
    let primary = error.primary.expect("original import location");
    assert!(primary.path.ends_with("m0512.qli"));
    assert_eq!(&last[primary.span.start..primary.span.end], "item0");
}

#[test]
fn bell_module_and_bundled_imports_resolve() {
    let root = TempRoot::new();
    root.write(
        "bell.qli",
        "pub isometry fn entangle(q: Q<Bit>) -> Q<(Bit, Bit)> { basis q as x { (x, x) } }",
    );
    root.write(
        "main.qli",
        "use bell::entangle;\n\nuse std::state::init0;\nuse std::gate::swap;\n\nobserve fn main() -> Bit { measure_z(init0()) }",
    );
    root.write(
        "nested/helper.qli",
        "pub classical fn id(x: Bit) -> Bit { x }",
    );

    let project = Project::load(root.path()).unwrap();
    assert!(project.module("nested::helper").is_some());
    let main = project.module("main").unwrap();
    assert_eq!(main.origin, ModuleOrigin::Local);
    assert_eq!(main.imports["entangle"].module, "bell");
    assert_eq!(main.imports["entangle"].origin, ImportOrigin::Local);
    assert!(!main.imports.contains_key("h"));
    assert_eq!(main.imports["swap"].origin, ImportOrigin::Bundled);
    assert!(!main.imports.contains_key("measure_z"));
    assert_eq!(main.imports["init0"].origin, ImportOrigin::Bundled);
    let gates = project.module("std::gate").unwrap();
    assert_eq!(gates.origin, ModuleOrigin::Bundled);
    assert!(
        gates
            .ast
            .decls
            .iter()
            .any(|decl| decl.public && decl.name.text == "swap")
    );
    assert!(project.module("std::basis").is_none());
    assert!(project.module("std::quantum").is_none());
}

#[test]
fn retired_std_basis_import_explains_the_operator_migration() {
    use qleisli::edition::Edition;
    use qleisli::frontend::compile::ParsedProgram;

    let root = TempRoot::new();
    let source = "use std::basis::{xor2, and2};\n";
    root.write("main.qli", source);
    let project = Project::load(root.path()).unwrap_err();
    let selected =
        ParsedProgram::parse(Edition::E2026, [("main".into(), source.into())].into()).unwrap_err();
    for message in [&project.message, selected.message()] {
        assert!(message.contains("missing module `std::basis`"), "{message}");
        assert!(message.contains("`x xor y`"), "{message}");
        assert!(message.contains("`x and y`"), "{message}");
    }
    assert_eq!(selected.code(), "module");
}

#[test]
fn nonpublic_import_reports_calling_file_and_utf8_byte_span() {
    let root = TempRoot::new();
    root.write("lib.qli", "classical fn hidden(x: Bit) -> Bit { x }");
    let source = "// π\nuse lib::hidden;\n";
    root.write("main.qli", source);
    let error = Project::load(root.path()).unwrap_err();
    assert!(error.path.ends_with("main.qli"));
    assert!(error.message.contains("not public"), "{error}");
    let start = source.find("hidden").unwrap();
    assert_eq!(error.span.start, start);
    assert_eq!(error.span.end, start + "hidden".len());
}

#[test]
fn missing_module_and_name_are_distinct_errors() {
    let root = TempRoot::new();
    root.write("main.qli", "use absent::item;");
    let error = Project::load(root.path()).unwrap_err();
    assert!(error.message.contains("missing module `absent`"), "{error}");

    root.write("present.qli", "pub classical fn item(x: Bit) -> Bit { x }");
    root.write("main.qli", "use present::other;");
    let error = Project::load(root.path()).unwrap_err();
    assert!(error.message.contains("has no name `other`"), "{error}");
}

#[test]
fn import_only_cycles_load_but_call_cycles_and_name_collisions_reject() {
    let root = TempRoot::new();
    root.write("a.qli", "use b::g; pub classical fn f(x: Bit) -> Bit { x }");
    root.write("b.qli", "use a::f; pub classical fn g(x: Bit) -> Bit { x }");
    let project = Project::load(root.path()).unwrap();
    assert_eq!(project.module("a").unwrap().imports["g"].module, "b");
    assert_eq!(project.module("b").unwrap().imports["f"].module, "a");

    root.write(
        "a.qli",
        "use b::g; pub classical fn f(x: Bit) -> Bit { g(x) }",
    );
    let cyclic = "use a::f; pub classical fn g(x: Bit) -> Bit { f(x) }";
    root.write("b.qli", cyclic);
    Project::load(root.path()).unwrap();
    let error = check_project(root.path()).unwrap_err();
    assert_eq!(error.code, ErrorCode::RecursiveCall, "{error}");
    assert!(error.path.ends_with("b.qli"), "{error}");
    assert_eq!(&cyclic[error.span.start..error.span.end], "f");

    root.write("b.qli", "pub classical fn g(x: Bit) -> Bit { x }");
    root.write("a.qli", "use b::g; classical fn g(x: Bit) -> Bit { x }");
    let error = Project::load(root.path()).unwrap_err();
    assert!(error.message.contains("collides"), "{error}");
}

#[test]
fn tiny_import_only_cycle_loads_on_a_small_stack() {
    let root = TempRoot::new();
    root.write_import_chain(3, Some(1));
    let project = load_on_small_stack(root.path()).unwrap();
    assert_eq!(
        project.module("m0002").unwrap().imports["f0001"].module,
        "m0001"
    );
}

#[test]
fn long_acyclic_import_chain_loads_on_a_small_stack() {
    let root = TempRoot::new();
    // This depth overflowed the recursive import DFS on a 2 MiB Rust thread.
    let count = 3_000;
    root.write_import_chain(count, None);
    let project = load_on_small_stack(root.path()).unwrap();
    assert_eq!(
        project
            .modules
            .values()
            .filter(|module| module.origin == ModuleOrigin::Local)
            .count(),
        count
    );
    assert_eq!(
        project.module("m0000").unwrap().imports["f0001"].module,
        "m0001"
    );
    assert!(project.module("m2999").unwrap().imports.is_empty());
}

#[test]
fn deep_import_only_cycle_loads_on_a_small_stack() {
    let root = TempRoot::new();
    let count = 3_000;
    let cycle_start = 1_200;
    root.write_import_chain(count, Some(cycle_start));
    let project = load_on_small_stack(root.path()).unwrap();
    assert_eq!(
        project
            .modules
            .values()
            .filter(|module| module.origin == ModuleOrigin::Local)
            .count(),
        count
    );
    let last = project.module("m2999").unwrap();
    let back_edge = &last.imports["f1200"];
    assert_eq!(back_edge.module, format!("m{cycle_start:04}"));
    assert_eq!(back_edge.name, format!("f{cycle_start:04}"));
    assert_eq!(back_edge.origin, ImportOrigin::Local);
    assert_eq!(back_edge.span.start, "// π\n".len());
    assert_eq!(
        &last.source[back_edge.span.start..back_edge.span.end],
        "use m1200::f1200;"
    );
}

#[test]
fn converging_import_paths_do_not_report_a_cycle() {
    let root = TempRoot::new();
    root.write("a.qli", "use b::left; use c::right; use d::shared;");
    root.write(
        "b.qli",
        "use d::shared; pub classical fn left(x: Bit) -> Bit { x }",
    );
    root.write(
        "c.qli",
        "use d::shared; pub classical fn right(x: Bit) -> Bit { x }",
    );
    root.write("d.qli", "pub classical fn shared(x: Bit) -> Bit { x }");
    let project = Project::load(root.path()).unwrap();
    for name in ["a", "b", "c"] {
        assert_eq!(project.module(name).unwrap().imports["shared"].module, "d");
    }
}

#[test]
fn std_prefix_and_invalid_module_names_cannot_shadow_bundled_modules() {
    let root = TempRoot::new();
    root.write("std/quantum.qli", "pub classical fn h(x: Bit) -> Bit { x }");
    let error = Project::load(root.path()).unwrap_err();
    assert!(error.message.contains("reserved"), "{error}");

    fs::remove_dir_all(root.path().join("std")).unwrap();
    root.write("bad-name.qli", "classical fn f(x: Bit) -> Bit { x }");
    let error = Project::load(root.path()).unwrap_err();
    assert!(
        error.message.contains("invalid module path component"),
        "{error}"
    );
}

#[test]
fn reserved_word_cannot_name_a_local_module() {
    let root = TempRoot::new();
    root.write("if.qli", "pub classical fn item(x: Bit) -> Bit { x }");
    let error = Project::load(root.path()).unwrap_err();
    assert!(error.path.ends_with("if.qli"));
    assert!(error.message.contains("invalid module path component"));
}

#[test]
fn retired_primitive_namespace_is_not_reinterpreted_as_user_code() {
    let root = TempRoot::new();
    root.write("main.qli", "use std::quantum::untrusted_gate;");
    let error = Project::load(root.path()).unwrap_err();
    assert!(error.message.contains("retired"), "{error}");
}

#[test]
fn semantic_stdlib_modules_are_bundled_source_with_private_helpers() {
    let root = TempRoot::new();
    root.write("main.qli", "use std::reflection::reflect_uniform2;");
    let project = Project::load(root.path()).unwrap();
    assert_eq!(
        project.module("main").unwrap().imports["reflect_uniform2"].origin,
        ImportOrigin::Bundled
    );
    let reflection = project.module("std::reflection").unwrap();
    assert_eq!(reflection.origin, ModuleOrigin::Bundled);
    assert!(!reflection.ast.decls.is_empty());
    assert_eq!(
        reflection.imports["hadamard2"].origin,
        ImportOrigin::Bundled
    );
    assert_eq!(reflection.imports["hadamard2"].module, "std::transform");

    root.write("main.qli", "use std::reflection::nonzero2;");
    let error = Project::load(root.path()).unwrap_err();
    assert!(error.message.contains("not public"), "{error}");
}

#[test]
fn shipped_classical_file_keeps_local_provenance_in_the_std_source_audit() {
    let root = TempRoot::new();
    let bundled = qleisli::frontend::project::bundled_std().unwrap();
    let source = bundled
        .modules()
        .find(|(name, _)| *name == "std::classical")
        .unwrap()
        .1;
    root.write("Qargo.toml", bundled.manifest());
    root.write("classical.qli", source);
    let project = Project::load(root.path()).unwrap();
    assert_eq!(
        project.module("classical").unwrap().origin,
        ModuleOrigin::Local
    );
    assert_eq!(
        project.module("std::classical").unwrap().origin,
        ModuleOrigin::Bundled
    );

    root.write("classical.qli", "fn replacement() -> Bit { 0 }");
    let error = Project::load(root.path()).unwrap_err();
    assert!(error.message.contains("invalid module path component"));
}

#[test]
fn semantic_stdlib_public_paths_resolve_without_retired_namespace_aliases() {
    let root = TempRoot::new();
    for (module, names) in [
        (
            "classical",
            &[
                "decode_le_bits",
                "continued_fraction_candidates",
                "pow_mod",
                "gcd",
            ][..],
        ),
        ("transform", &["hadamard2", "qft", "qft2", "qft3"][..]),
        ("reflection", &["reflect_uniform2"][..]),
        ("measurement", &["measure_x", "measure_z2", "parity_zz"][..]),
        ("state", &["init0", "reset"][..]),
        ("structure", &["empty", "consume_empty", "permute_axes"][..]),
    ] {
        use std::fmt::Write;
        let mut source = String::new();
        for name in names {
            write!(&mut source, "use std::{module}::{name};").unwrap();
        }
        root.write("main.qli", &source);
        let project = Project::load(root.path()).unwrap();
        for name in names {
            let import = &project.module("main").unwrap().imports[*name];
            assert_eq!(
                import.origin,
                ImportOrigin::Bundled,
                "std::{module}::{name}"
            );
            assert_eq!(import.module, format!("std::{module}"));
        }
        assert!(project.module("std::transforms").is_none());
        assert!(project.module("std::routines").is_none());
    }
    for (module, names) in [
        ("transforms", &["qft2", "qft3"][..]),
        (
            "routines",
            &[
                "hadamard2",
                "reflect_uniform2",
                "measure_x",
                "measure_z2",
                "parity_zz",
            ][..],
        ),
        ("arithmetic", &["increment2", "add2", "mul2_mod15"][..]),
    ] {
        for name in names {
            root.write("main.qli", &format!("use std::{module}::{name};"));
            assert!(
                Project::load(root.path()).is_err(),
                "retired stdlib alias resolved: std::{module}::{name}"
            );
        }
    }
}

#[test]
fn structural_axis_import_has_a_concrete_migration_without_a_gate_alias() {
    let root = TempRoot::new();
    root.write("main.qli", "use std::gate::permute_axes;");
    let failure = Project::load(root.path()).unwrap_err();
    assert!(
        failure.message.contains("std::structure::permute_axes"),
        "{failure}"
    );
    assert!(failure.message.contains("std::gate::swap"), "{failure}");
    assert!(
        failure.message.contains("explicit axis reordering"),
        "{failure}"
    );
    assert!(
        failure
            .message
            .contains("Neither operation exchanges live bindings"),
        "{failure}"
    );
    root.write(
        "main.qli",
        "use std::structure::permute_axes;use std::gate::swap;",
    );
    let loaded = Project::load(root.path()).unwrap();
    assert_eq!(
        loaded.module("main").unwrap().imports["permute_axes"].module,
        "std::structure"
    );
    assert_eq!(
        loaded.module("main").unwrap().imports["swap"].module,
        "std::gate"
    );
}
