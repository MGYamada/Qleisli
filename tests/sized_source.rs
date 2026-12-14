//! Source preparation regressions; none of these tests issues IR evidence.
mod common;
use qleisli::frontend::compile::{HierarchyEligibility, OperationBinding, ParsedProgram};
use std::collections::BTreeMap;
use std::path::PathBuf;

fn sources(text: &str) -> BTreeMap<String, String> {
    BTreeMap::from([("main".into(), text.into())])
}
fn reject(text: &str, code: &str) {
    let e = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(text)).unwrap_err();
    assert_eq!(e.code(), code, "{e}");
    assert_eq!(e.module(), Some("main"));
    assert!(
        e.span().start <= e.span().end && e.span().end <= text.len(),
        "{e}"
    );
}

#[test]
fn sized_host_bindings_respect_module_visibility() {
    let public = "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q }";
    let private = public.strip_prefix("pub ").unwrap();
    let program = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(private)).unwrap();
    let error = program
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap_err();
    assert_eq!(error.code(), "visibility");
    assert_eq!(error.module(), Some("main"));
    assert!(error.message().contains("main::f is private"));
    ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(public))
        .unwrap()
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap();

    for body in ["q", "U(q)"] {
        let main = format!(
            "pub unitary fn f[const U: Op<Bit>](q: Q<Bit>) -> Q<Bit> requires Applicable(U) {{ {body} }}"
        );
        for (provider, accepted) in [(public, true), (private, false)] {
            let program = ParsedProgram::parse(
                qleisli::edition::Edition::E2026,
                BTreeMap::from([
                    ("main".into(), main.clone()),
                    ("nested::dep".into(), provider.into()),
                ]),
            )
            .unwrap();
            let result = program.instantiate(
                "main::f",
                BTreeMap::new(),
                BTreeMap::from([(
                    "U".into(),
                    OperationBinding::new("nested::dep::f", BTreeMap::new()),
                )]),
            );
            if accepted {
                result.unwrap().elaborate().unwrap();
            } else {
                let error = result.unwrap_err();
                assert_eq!(error.code(), "visibility");
                assert_eq!(error.module(), Some("main"));
                assert!(error.message().contains("nested::dep::f is private"));
            }
        }
    }
}

#[test]
fn symbolic_capacity_errors_keep_obligation_spans_and_causes() {
    let prefix = "// The diagnostic must point past this retained prefix.\n";
    let overflow = format!(
        "{prefix}pub unitary fn f(q: Q<Bits<{}+1>>) -> Q<Bit> {{ q }}",
        i128::MAX
    );
    let variables = (0..33)
        .map(|i| format!("const n{i}: Nat"))
        .collect::<Vec<_>>()
        .join(",");
    let variable_limit =
        format!("{prefix}pub unitary fn f[{variables}](q: Q<Bit>) -> Q<Bit> {{ q }}");
    let branches = (0..7)
        .map(|i| format!("n{i} != 0"))
        .collect::<Vec<_>>()
        .join(",");
    let parameters = (0..7)
        .map(|i| format!("const n{i}: Nat"))
        .collect::<Vec<_>>()
        .join(",");
    let alternative_limit = format!(
        "{prefix}pub unitary fn f[{parameters}](q: Q<Bit>) -> Q<Bit> requires {branches} {{ q }}"
    );
    // Retain the original one-variable solver-work input without quantum
    // scaling. Full source accounting now refuses it before the solver limit.
    let constraints = (0..230)
        .map(|i| format!("n <= {i}"))
        .chain((0..230).map(|i| format!("n >= {i}")))
        .collect::<Vec<_>>()
        .join(",");
    let work_limit = format!(
        "{prefix}pub unitary fn f[const n: Nat](q: Q<Bit>) -> Q<Bit> requires {constraints} {{ q }}"
    );
    for (source, cause, obligation) in [
        (
            overflow,
            "linear constant overflow",
            "normalizing size expression",
        ),
        (
            variable_limit,
            "exceeds 32 variables",
            "declared natural premises",
        ),
        (
            alternative_limit,
            "alternatives exceed 64",
            "static comparison",
        ),
    ] {
        let error =
            ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&source)).unwrap_err();
        assert_eq!(error.code(), "limit", "{error}");
        assert_eq!(error.module(), Some("main"));
        assert!(error.span().start >= prefix.len(), "{cause}: {error}");
        assert!(
            error.span().end > error.span().start && error.span().end <= source.len(),
            "{error}"
        );
        assert!(error.message().contains(cause), "{error}");
        assert!(error.message().contains(obligation), "{error}");
    }
    let error =
        ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&work_limit)).unwrap_err();
    assert_eq!(error.code(), "limit", "{error}");
    assert_eq!(error.module(), Some("main"));
    assert_eq!(
        (error.span().start, error.span().end),
        (prefix.len(), work_limit.len())
    );
    assert_eq!(
        error.message(),
        "common source judgment exceeds its 1000000 work capacity"
    );
}
#[test]
fn substituted_size_overflow_points_to_the_caller_module() {
    let dep = "pub unitary fn identity[const n: Nat](q: Q<Bits<n+1>>) -> Q<Bits<n+1>> { q }";
    let prefix = "// Callsite diagnostics retain the caller location.\n";
    let main = format!(
        "{prefix}use dep::identity; pub unitary fn f(q: Q<Bits<{}>>) -> Q<Bits<{}>> {{ identity[{}](q) }}",
        i128::MAX,
        i128::MAX,
        i128::MAX
    );
    let error = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("main".into(), main.clone()), ("dep".into(), dep.into())]),
    )
    .unwrap_err();
    assert_eq!(error.code(), "limit");
    assert_eq!(error.module(), Some("main"));
    assert_eq!(error.span().start, main.rfind("identity[").unwrap());
    assert!(
        error.message().contains("substituted callee obligation"),
        "{error}"
    );
    assert!(
        error.message().contains("linear constant overflow"),
        "{error}"
    );
}

#[test]
fn primitive_signatures_agree_through_symbolic_and_concrete_preparation() {
    // Expected schemas are source fixtures, independent of the shared catalog.
    let cases = [
        ("h", "q: Q<Bit>", "Q<Bit>", "h(q)", "unitary"),
        ("std::gate::x", "q: Q<Bit>", "Q<Bit>", "x(q)", "unitary"),
        (
            "std::gate::cnot",
            "q: Q<Bit>, r: Q<Bit>",
            "(Q<Bit>,Q<Bit>)",
            "cnot(q,r)",
            "unitary",
        ),
        ("phase", "q: Q<Bit>", "Q<Bit>", "phase[1,2](q)", "unitary"),
        (
            "std::gate::controlled_phase",
            "q: Q<Bit>, r: Q<Bit>",
            "(Q<Bit>,Q<Bit>)",
            "controlled_phase[1,2](q,r)",
            "unitary",
        ),
        ("std::state::init0", "", "Q<Bit>", "init0()", "iso"),
        ("measure_z", "q: Q<Bit>", "Bit", "measure_z(q)", "observe"),
        (
            "take_bit",
            "q: Q<Bits<2>>",
            "(Q<Bit>,Q<Bits<1>>)",
            "take_bit[2,0](q)",
            "unitary",
        ),
        (
            "put_bit",
            "q: Q<Bit>, r: Q<Bits<1>>",
            "Q<Bits<2>>",
            "put_bit[2,0](q,r)",
            "unitary",
        ),
        (
            "std::structure::empty",
            "",
            "Q<Bits<0>>",
            "empty()",
            "unitary",
        ),
        (
            "std::structure::consume_empty",
            "q: Q<Bits<0>>",
            "Unit",
            "consume_empty(q)",
            "unitary",
        ),
        ("empty_bits", "", "Bits<0>", "empty_bits()", "unitary"),
        (
            "prepend_bit",
            "q: Bit, r: Bits<0>",
            "Bits<1>",
            "prepend_bit[0](q,r)",
            "unitary",
        ),
    ];
    for (path, inputs, output, body, effect) in cases {
        let assertion = if effect == "iso" { "isometry" } else { effect };
        let import = if path.contains("::") {
            format!("use {path};")
        } else {
            String::new()
        };
        let source = format!("{import} pub {assertion} fn f({inputs}) -> {output} {{ {body} }}");
        let prepared = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&source))
            .unwrap()
            .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let definition = &prepared.definitions()[prepared.root()];
        assert_eq!(definition.effect(), effect);
        assert_eq!(definition.steps().len(), 1);
        let step = &definition.steps()[0];
        if path.contains("::") {
            assert_eq!(step.primitive_identity(), None);
            assert_eq!(
                prepared.definitions()[step.called_definition().unwrap()].path(),
                path
            );
        } else {
            assert_eq!(step.primitive(), Some(path));
            assert!(step.called_definition().is_none());
        }
        // An extra natural argument must fail at the shared signature boundary.
        let name = path.rsplit("::").next().unwrap();
        let tail = body.split_once('(').unwrap().1;
        let bad = source.replace(body, &format!("{name}[0,0,0]({tail}"));
        let error =
            ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&bad)).unwrap_err();
        assert_eq!(error.code(), "static", "{path}: {error}");
    }
}

fn measured_sources() -> (BTreeMap<String, PathBuf>, common::SourceRoot) {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut files: BTreeMap<String, PathBuf> = [
        ("measurement", "corpus/sized/measured_qpe/measurement.qli"),
        (
            "initialization",
            "corpus/sized/measured_qpe/initialization.qli",
        ),
        ("readout", "corpus/sized/measured_qpe/readout.qli"),
        ("estimation", "corpus/sized/qualtran_qpe/estimation.qli"),
        ("preparation", "corpus/sized/qualtran_qpe/preparation.qli"),
        ("fourier", "corpus/sized/qualtran_qft/fourier.qli"),
        ("evolution", "corpus/sized/qualtran_qpe/evolution.qli"),
        ("order", "tests/fixtures/frontend_v030/ordinary-type-cutover/current/measured_clients/order.qli"),
        ("amplitude", "tests/fixtures/frontend_v030/ordinary-type-cutover/current/measured_clients/amplitude.qli"),
        ("retiming", "tests/fixtures/frontend_v030/ordinary-type-cutover/current/measured_clients/retiming.qli"),
        ("rotation", "tests/fixtures/frontend_v030/ordinary-type-cutover/current/sized_clients/rotation.qli"),
        ("reflection", "tests/fixtures/frontend_v030/ordinary-type-cutover/current/sized_clients/reflection.qli"),
        (
            "amplification",
            "tests/fixtures/frontend_v030/ordinary-type-cutover/current/sized_clients/amplification.qli",
        ),
        ("modular", "tests/fixtures/frontend_v030/ordinary-type-cutover/current/sized_clients/modular.qli"),
    ]
    .into_iter()
    .map(|(name, file)| (name.into(), common::current_namespace_fixture(&root.join(file))))
    .collect();
    let historical = std::fs::read_to_string(&files["fourier"]).unwrap();
    let translated = common::SourceRoot::new(&historical_fourier_header(&historical));
    files.insert("fourier".into(), translated.0.join("main.qli"));
    (files, translated)
}

fn load_measured_sources() -> Result<ParsedProgram, qleisli::frontend::compile::Error> {
    let (files, _translated) = measured_sources();
    ParsedProgram::load(files)
}

#[test]
fn corpus_qpe_controlled_powers_require_the_ordinary_provider_capability() {
    let (files, _translated) = measured_sources();
    let original: BTreeMap<String, String> = files
        .into_iter()
        .map(|(name, path)| (name, std::fs::read_to_string(path).unwrap()))
        .collect();
    ParsedProgram::parse(qleisli::edition::Edition::E2026, original.clone()).unwrap();
    // An in-memory counterexample to the current corpus source: retain the
    // controlled powers and all module identities, but grant only application.
    // No corpus snapshot or upstream pin is changed, and no QFT is instantiated.
    let estimation = &original["estimation"];
    assert_eq!(estimation.matches("Controllable(U)").count(), 1);
    assert!(estimation.contains("controlled(power(U,"));
    let changed = estimation.replace("Controllable(U)", "Applicable(U)");
    let mut counterexample = original;
    counterexample.insert("estimation".into(), changed.clone());
    let error = ParsedProgram::parse(qleisli::edition::Edition::E2026, counterexample).unwrap_err();
    assert_eq!(error.code(), "access", "{error}");
    assert_eq!(error.module(), Some("estimation"));
    assert!(error.message().contains("Controllable"), "{error}");
    assert!(
        changed[error.span().start..error.span().end].contains("controlled"),
        "{error}"
    );
}

fn naturals(values: &[(&str, u32)]) -> BTreeMap<String, u32> {
    values
        .iter()
        .map(|(name, n)| ((*name).into(), *n))
        .collect()
}

#[test]
fn measured_qpe_dependency_closure_and_concrete_entry_bindings() {
    let (files, _translated) = measured_sources();
    let program = ParsedProgram::load(files.clone()).unwrap();
    // Compare the complete independent namespace set, including ordinary std.
    let mut expected: Vec<_> = files.keys().map(String::as_str).collect();
    expected.extend([
        "std::classical",
        "std::gate",
        "std::measurement",
        "std::prelude",
        "std::reflection",
        "std::state",
        "std::structure",
        "std::transform",
    ]);
    expected.sort_unstable();
    assert_eq!(program.module_names().collect::<Vec<_>>(), expected);
    for (name, file) in files {
        assert_eq!(
            program.source(&name).unwrap(),
            std::fs::read_to_string(file).unwrap()
        );
    }
    let operations = BTreeMap::from([(
        "U".into(),
        OperationBinding::new(
            "evolution::evolve",
            naturals(&[("n", 1), ("j", 1), ("d", 3)]),
        ),
    )]);
    let instance = program
        .instantiate(
            "measurement::qpe",
            naturals(&[("n", 1), ("m", 3)]),
            operations,
        )
        .unwrap();
    assert_eq!(instance.entry(), "measurement::qpe");
    assert_eq!(instance.naturals()["m"], 3);
    assert_eq!(instance.operations()["U"].definition(), "evolution::evolve");
    assert_eq!(
        instance.program().source("measurement"),
        program.source("measurement")
    );
    program
        .instantiate(
            "amplitude::amplitude_readout",
            naturals(&[("n", 1), ("m", 3), ("j", 1), ("d", 3)]),
            BTreeMap::new(),
        )
        .unwrap();
    program
        .instantiate("retiming::retimed", naturals(&[("n", 2)]), BTreeMap::new())
        .unwrap();
    assert_eq!(
        program
            .instantiate("retiming::retimed", naturals(&[("n", 3)]), BTreeMap::new())
            .unwrap_err()
            .code(),
        "size"
    );
    assert_eq!(
        program
            .instantiate(
                "amplitude::amplitude_readout",
                naturals(&[("n", 0), ("m", 3), ("j", 1), ("d", 3)]),
                BTreeMap::new()
            )
            .unwrap_err()
            .code(),
        "size"
    );
}

#[test]
fn guarded_subtraction_index_and_linear_normalization() {
    let valid = "  pub unitary fn f[const n: Nat](q: Q<Bits<n>>) -> Q<Bits<n>> requires n >= 1 { let (a,b) = take_bit[n,n-1](q); put_bit[n,n-1](a,b) }";
    ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(valid)).unwrap();
    reject(&valid.replace(" requires n >= 1", ""), "size");
    reject(&valid.replace("take_bit[n,n-1]", "take_bit[n,n]"), "size");
    ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        sources("pub unitary fn f[const n: Nat](q: Q<Bits<2*n+1>>) -> Q<Bits<n+n+1>> { q }"),
    )
    .unwrap();
    reject(
        "pub unitary fn f[const n: Nat](q: Q<Bits<n*n>>) -> Q<Bits<n*n>> { q }",
        "unsupported",
    );
    reject(
        "pub unitary fn f[const n: Nat](q: Q<Bits<n-1>>) -> Q<Bits<n-1>> { q }",
        "size",
    );
}

#[test]
fn unreachable_branch_and_empty_fold_still_check_names_access_and_ownership() {
    reject(
        "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { if static 0 == 0 { q } else { missing(q) } }",
        "name",
    );
    reject(
        "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { if static 0 == 0 { q } else { (q,q) } }",
        "ownership",
    );
    reject(
        "pub unitary fn f[const n: Nat, const U: Op<Bits<n>>](c: Q<Bit>, q: Q<Bits<n>>) -> (Q<Bit>,Q<Bits<n>>) { qfor static k in 0..0 carry pair = (c,q) { let (c,q) = pair; yield controlled(power(U,0))(c,q); } }",
        "access",
    );
    reject(
        "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { qfor static k in 0..0 carry q = q { yield missing(q); } }",
        "name",
    );
    reject(
        "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { qfor static k in 0..0 carry q = q { let copy = q; yield q; } }",
        "ownership",
    );
}

#[test]
fn shadowing_moves_tuple_shape_and_effects() {
    reject(
        "pub unitary fn f[const n: Nat](q: Q<Bit>) -> Q<Bit> { let n = q; n }",
        "name",
    );
    reject(
        "pub unitary fn f(q: Q<Bit>, p: Q<Bit>) -> Q<Bit> { let q = p; q }",
        "ownership",
    );
    reject(
        "pub unitary fn f(q: Q<Bit>) -> (Q<Bit>,Q<Bit>) { (q,q) }",
        "ownership",
    );
    reject(
        "pub unitary fn f(q: (Q<Bit>,Q<Bit>)) -> ((Q<Bit>,Q<Bit>),Unit) { q }",
        "type",
    );
    reject(
        " pub unitary fn f(q: Q<Bit>) -> Bit { measure_z(q) }",
        "effect",
    );
    reject(
        "pub unitary fn f(q: Q<Bit>, p: Q<Bit>) -> (Q<Bit>,Q<Bit>) { let q = qfor static k in 0..0 carry q = q { yield p; }; (q,p) }",
        "ownership",
    );
}

#[test]
fn every_import_resolves_and_mutual_cycles_are_rejected() {
    reject(
        "use missing::unused; pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q }",
        "module",
    );
    reject(
        "use std::bogus::h; pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q }",
        "module",
    );
    let mut modules = sources("use dep::g; pub unitary fn f(q: Q<Bit>) -> Q<Bit> { g(q) }");
    modules.insert(
        "dep".into(),
        "use main::f; pub unitary fn g(q: Q<Bit>) -> Q<Bit> { f(q) }".into(),
    );
    assert_eq!(
        ParsedProgram::parse(qleisli::edition::Edition::E2026, modules)
            .unwrap_err()
            .code(),
        "cycle"
    );
    reject(
        "pub unitary fn f[const n: Nat](q: Q<Bits<n>>) -> Q<Bits<n>> { f[n](q) }",
        "cycle",
    );
    let mut modules = sources("use dep::g; pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q }");
    modules.insert(
        "dep".into(),
        "unitary fn g(q: Q<Bit>) -> Q<Bit> { q }".into(),
    );
    assert_eq!(
        ParsedProgram::parse(qleisli::edition::Edition::E2026, modules)
            .unwrap_err()
            .code(),
        "visibility"
    );
}

#[test]
fn forwarding_checks_callee_size_and_access_premises() {
    let ordered = BTreeMap::from([
        ("dep".into(), "pub unitary fn use_op[const n: Nat, const U: Op<Bits<n>>](q: Q<Bits<n>>) -> Q<Bits<n>> requires Applicable(U) { U(q) }".into()),
        ("main".into(), "use dep::use_op; pub unitary fn f[const n: Nat, const U: Op<Bits<n>>](q: Q<Bits<n>>) -> Q<Bits<n>> requires Applicable(U) { use_op[n,U](q) }".into()),
    ]);
    ParsedProgram::parse(qleisli::edition::Edition::E2026, ordered).unwrap();
    let dep = "pub unitary fn g[const n: Nat, const U: Op<Bits<n>>](c: Q<Bit>, q: Q<Bits<n>>) -> (Q<Bit>,Q<Bits<n>>) requires n >= 1, Controllable(U) { controlled(U)(c,q) }";
    let main = "use dep::g; pub unitary fn f[const n: Nat, const U: Op<Bits<n>>](c: Q<Bit>, q: Q<Bits<n>>) -> (Q<Bit>,Q<Bits<n>>) requires n >= 1, Controllable(U) { g[n,U](c,q) }";
    let modules =
        |main: String| BTreeMap::from([("main".into(), main), ("dep".into(), dep.into())]);
    ParsedProgram::parse(qleisli::edition::Edition::E2026, modules(main.into())).unwrap();
    assert_eq!(
        ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            modules(main.replace(", Controllable(U)", ""))
        )
        .unwrap_err()
        .code(),
        "access"
    );
    assert_eq!(
        ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            modules(main.replace("n >= 1, ", ""))
        )
        .unwrap_err()
        .code(),
        "size"
    );
}

#[test]
fn original_bytes_and_contextual_identifiers_are_retained() {
    let source = "// λ exact bytes\r\npub unitary fn f(Bits: Q<Bit>) -> Q<Bit> { Bits }\r\n";
    let parsed = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source)).unwrap();
    assert_eq!(parsed.source("main"), Some(source));
    assert!(qleisli::frontend::parser::parse_module(source).is_ok());
    let source = "// λ\n pub unitary fn f(q: Q<Bit>) -> Q<Bit> { wrong(q) }";
    let e = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source)).unwrap_err();
    assert_eq!(e.code(), "name");
    assert_eq!(&source[e.span().start..e.span().end], "wrong");
}

#[test]
fn duplicate_declarations_and_inconsistent_premises_reject() {
    reject(
        "pub unitary fn f[const n: Nat, const n: Nat](q: Q<Bit>) -> Q<Bit> { q }",
        "name",
    );
    reject("pub unitary fn f(x: Bit, x: Bit) -> Bit { x }", "name");
    reject(
        "pub unitary fn f[const n: Nat](q: Q<Bit>) -> Q<Bit> requires n < 0 { q }",
        "size",
    );
    reject(
        "pub unitary fn f[const n: Nat](q: Q<Bit>) -> Q<Bit> requires Controllable(n) { q }",
        "access",
    );
    reject(
        "pub unitary fn f[const U: Op<Bit>](q: Q<Bit>) -> Q<Bit> requires Applicable(U), Applicable(U) { q }",
        "access",
    );
}

#[test]
fn grouping_semicolons_and_count_precedence_match_the_source_contract() {
    ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        sources("pub unitary fn f(q: Q<Bit>) -> Q<Bit> { ((q)) }"),
    )
    .unwrap();
    reject("pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q; }", "ownership");
    reject("pub unitary fn f(q: Q<Bit>) -> Q<Bit> { (q,) }", "parse");
    reject(
        "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { let (x) = q; x }",
        "parse",
    );
    let source = "pub unitary fn f[const n: Nat, const U: Op<Bits<n>>](c: Q<Bit>,q: Q<Bits<n>>) -> (Q<Bit>,Q<Bits<n>>) requires Controllable(U) { controlled(power(U,2^(n+1)))(c,q) }";
    ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source)).unwrap();
    reject(&source.replace("2^(n+1)", "2^n+1"), "parse");
    reject(&source.replace("2^(n+1)", "3^n"), "parse");
    reject(&source.replace("2^(n+1)", "n*n"), "unsupported");
}

#[test]
fn concrete_bindings_preserve_provider_type_and_premises() {
    let program = load_measured_sources().unwrap();
    let bindings = |n| {
        BTreeMap::from([(
            "U".into(),
            OperationBinding::new("modular::mul_two", naturals(&[("n", n)])),
        )])
    };
    assert_eq!(
        program
            .instantiate(
                "measurement::qpe",
                naturals(&[("n", 1), ("m", 2)]),
                bindings(2)
            )
            .unwrap_err()
            .code(),
        "type"
    );
    assert_eq!(
        program
            .instantiate(
                "measurement::qpe",
                naturals(&[("n", 1), ("m", 2)]),
                bindings(1)
            )
            .unwrap_err()
            .code(),
        "size"
    );
    assert_eq!(
        program
            .instantiate(
                "measurement::qpe",
                naturals(&[("n", 1), ("m", 2)]),
                BTreeMap::new()
            )
            .unwrap_err()
            .code(),
        "static"
    );
    assert_eq!(
        program
            .instantiate(
                "measurement::qpe",
                naturals(&[("n", 1), ("m", 2), ("extra", 0)]),
                bindings(2)
            )
            .unwrap_err()
            .code(),
        "static"
    );
    let observe = BTreeMap::from([(
        "U".into(),
        OperationBinding::new("readout::measure_bits", naturals(&[("n", 1)])),
    )]);
    assert_eq!(
        program
            .instantiate("measurement::qpe", naturals(&[("n", 1), ("m", 2)]), observe)
            .unwrap_err()
            .code(),
        "effect"
    );
}

#[test]
fn preparation_limits_and_utf8_diagnostics_are_explicit() {
    let mut doubling = "pub unitary fn f(c: Bit) -> Bit { let t = (c,c); ".to_owned();
    for _ in 0..17 {
        doubling.push_str("let t = (t,t); ");
    }
    doubling.push_str("c }");
    reject(&doubling, "limit");
    let prefix = "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q }";
    reject(&(prefix.to_owned() + &" ".repeat(65_536)), "limit");
    let chain = "1+".repeat(129) + "1";
    reject(
        &format!("pub unitary fn f(q: Q<Bits<{chain}>>) -> Q<Bit> {{ q }}"),
        "limit",
    );
    let overflow = format!("{}+1", i128::MAX);
    reject(
        &format!("pub unitary fn f(q: Q<Bits<{overflow}>>) -> Q<Bit> {{ q }}"),
        "limit",
    );
    let nested = "(".repeat(80) + "q" + &")".repeat(80);
    reject(
        &format!("pub unitary fn f(q: Q<Bit>) -> Q<Bit> {{ {nested} }}"),
        "limit",
    );
    // Eight ordinary bundled modules consume their actual fixed-cap slots.
    let at_limit = (0..57)
        .map(|i| (format!("m{i}"), prefix.to_owned()))
        .collect();
    ParsedProgram::parse(qleisli::edition::Edition::E2026, at_limit).unwrap();
    for count in [58, 65] {
        let many = (0..count)
            .map(|i| (format!("m{i}"), prefix.to_owned()))
            .collect();
        let error = ParsedProgram::parse(qleisli::edition::Edition::E2026, many).unwrap_err();
        assert_eq!(error.code(), "limit");
        assert!(
            error
                .message()
                .contains("provide 1 through 57 local modules")
        );
    }
    let text = "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { α }";
    let e = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(text)).unwrap_err();
    assert_eq!(&text[e.span().start..e.span().end], "α");
    assert_eq!(e.code(), "parse");
    reject("/* unclosed", "parse");
}

#[test]
fn file_loader_reuses_regular_file_and_byte_guards() {
    let missing = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/nonexistent-sized-source.qli");
    assert!(ParsedProgram::load(BTreeMap::from([("main".into(), missing)])).is_err());
    let directory = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    assert!(ParsedProgram::load(BTreeMap::from([("main".into(), directory)])).is_err());
}

#[test]
fn lexical_binding_identity_prevents_shadowed_owner_escape() {
    let local_callee = " pub unitary fn f(h: Q<Bit>, q: Q<Bit>) -> (Q<Bit>,Q<Bit>) { let q = qfor static k in 0..1 carry q = q { yield h(q); }; (h,q) }";
    let error =
        ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(local_callee)).unwrap_err();
    assert_eq!(error.code(), "type", "{error}");
    assert_eq!(error.module(), Some("main"));
    let name_start = local_callee.rfind("h(q)").unwrap();
    assert_eq!(
        (error.span().start, error.span().end),
        (name_start, name_start + 1)
    );
    assert_eq!(&local_callee[name_start..name_start + 1], "h");
    assert_eq!(error.message(), "a local value is not callable");
    let bad = "pub unitary fn f(q: Q<Bit>, r: Q<Bit>) -> (Q<Bit>,Q<Bit>) { let a = if static 0 == 0 { let old = q; let q = r; old } else { let old = q; let q = r; old }; (a,q) }";
    reject(bad, "ownership");
    // A returned local owner is legitimate; the outer consumed name stays moved.
    let good = "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { if static 0 == 0 { let q = q; q } else { let q = q; q } }";
    ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(good)).unwrap();
    let moved = "pub unitary fn f(q: Q<Bit>) -> (Q<Bit>,Q<Bit>) { let a = if static 0 == 0 { let q = q; q } else { let q = q; q }; (a,q) }";
    reject(moved, "ownership");
    let fold = "pub unitary fn f(q: Q<Bit>, r: Q<Bit>) -> (Q<Bit>,Q<Bit>) { qfor static k in 0..1 carry pair = (q,r) { let (q,r) = pair; let a = if static k == 0 { let old = q; let q = r; old } else { let old = q; let q = r; old }; yield (a,q); } }";
    reject(fold, "ownership");
    let local_callee = " pub unitary fn f(q: Q<Bit>) -> Q<Bit> { let h = q; let q = h; h(q) }";
    let error =
        ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(local_callee)).unwrap_err();
    assert_eq!(error.code(), "type", "{error}");
    assert_eq!(error.module(), Some("main"));
    let name_start = local_callee.rfind("h(q)").unwrap();
    assert_eq!(
        (error.span().start, error.span().end),
        (name_start, name_start + 1)
    );
    assert_eq!(error.message(), "a local value is not callable");
    let local_callee =
        "use dep::g; pub unitary fn f(q: Q<Bit>) -> Q<Bit> { let g = q; let q = g; adjoint(g)(q) }";
    let mut modules = sources(local_callee);
    modules.insert(
        "dep".into(),
        "pub unitary fn g(q: Q<Bit>) -> Q<Bit> { q }".into(),
    );
    let error = ParsedProgram::parse(qleisli::edition::Edition::E2026, modules).unwrap_err();
    assert_eq!(error.code(), "type", "{error}");
    assert_eq!(error.module(), Some("main"));
    let name_start = local_callee.rfind("adjoint(g)(q)").unwrap() + "inverse(".len();
    assert_eq!(
        (error.span().start, error.span().end),
        (name_start, name_start + 1)
    );
    assert_eq!(&local_callee[name_start..name_start + 1], "g");
    assert_eq!(
        error.message(),
        "static operation requires a function name, not a local value"
    );
}

#[test]
fn classical_shadows_restore_outer_bindings_in_branches_and_folds() {
    let branch = " pub unitary fn f(x: Bit) -> Bit { let bits = if static 0 == 0 { let x = empty_bits(); x } else { let x = empty_bits(); x }; x }";
    ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(branch)).unwrap();
    let fold = " pub unitary fn f(x: Bit, q: Q<Bit>) -> (Bit,Q<Bit>) { let q = qfor static k in 0..1 carry q = q { let x = empty_bits(); yield q; }; (x,q) }";
    ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(fold)).unwrap();
}

#[test]
fn concrete_shared_qpe_clients_retain_calls_counts_and_ordered_readout() {
    let program = load_measured_sources().unwrap();
    for (n, m) in [(1, 1), (1, 3), (2, 2)] {
        let operations = BTreeMap::from([(
            "U".into(),
            OperationBinding::new(
                "evolution::evolve",
                naturals(&[("n", n), ("j", 1), ("d", 3)]),
            ),
        )]);
        let source = program
            .instantiate(
                "measurement::qpe",
                naturals(&[("n", n), ("m", m)]),
                operations,
            )
            .unwrap()
            .elaborate()
            .unwrap();
        let root = &source.definitions()[source.root()];
        assert_eq!(root.path(), "measurement::qpe");
        assert_eq!(root.output().ty().kind(), "tuple");
        assert_eq!(root.output().fields()[0].ty().kind(), "bits");
        assert_eq!(root.output().fields()[0].ty().width(), Some(m));
        assert_eq!(root.output().fields()[1].ty().width(), Some(n));
        let calls: Vec<_> = root
            .steps()
            .iter()
            .map(|s| source.definitions()[s.called_definition().unwrap()].path())
            .collect();
        assert_eq!(
            calls,
            [
                "initialization::init_zero",
                "estimation::estimate",
                "readout::measure_bits"
            ]
        );
        let estimate = source
            .definitions()
            .iter()
            .find(|d| d.path() == "estimation::estimate")
            .unwrap();
        let counts: Vec<_> = estimate
            .steps()
            .iter()
            .filter_map(|s| s.operation().and_then(|op| op.repeat_count()))
            .collect();
        assert_eq!(counts, (0..m).map(|k| 1u32 << k).collect::<Vec<_>>());
        let target_ids: Vec<_> = estimate
            .steps()
            .iter()
            .filter_map(|s| {
                s.operation()
                    .and_then(|op| op.child())
                    .and_then(|op| op.definition())
            })
            .collect();
        assert!(target_ids.iter().all(|id| *id == target_ids[0]));
        assert_eq!(
            source
                .definitions()
                .iter()
                .filter(|d| d.path() == "evolution::evolve")
                .count(),
            1
        );
        for definition in source.definitions() {
            let module = definition.path().rsplit_once("::").unwrap().0;
            let text = source.instantiation().program().source(module).unwrap();
            for step in definition.steps() {
                assert_eq!(step.module(), module);
                assert!(step.span().start < step.span().end && step.span().end <= text.len());
            }
        }
    }
    let amplitude = program
        .instantiate(
            "amplitude::amplitude_readout",
            naturals(&[("n", 1), ("m", 3), ("j", 1), ("d", 3)]),
            BTreeMap::new(),
        )
        .unwrap()
        .elaborate()
        .unwrap();
    assert!(
        amplitude
            .definitions()
            .iter()
            .any(|d| d.path() == "measurement::qpe")
    );
    assert!(
        amplitude
            .definitions()
            .iter()
            .any(|d| d.path() == "amplification::grover")
    );
    let operations = BTreeMap::from([(
        "U".into(),
        OperationBinding::new("modular::mul_two", naturals(&[("n", 2)])),
    )]);
    let order = program
        .instantiate(
            "order::order_readout",
            naturals(&[("n", 2), ("m", 2)]),
            operations,
        )
        .unwrap()
        .elaborate()
        .unwrap();
    assert!(
        order
            .definitions()
            .iter()
            .any(|d| d.path() == "measurement::qpe")
    );
}

#[test]
fn concrete_retiming_proposal_preserves_measure_init_gate_pack_source_order() {
    let program = load_measured_sources().unwrap();
    let source = program
        .instantiate("retiming::retimed", naturals(&[("n", 2)]), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let body = &source.definitions()[source.root()];
    let names: Vec<_> = body
        .steps()
        .iter()
        .map(|step| {
            step.primitive()
                .unwrap_or_else(|| source.definitions()[step.called_definition().unwrap()].path())
        })
        .collect();
    assert_eq!(
        names,
        [
            "measure_z",
            "h",
            "std::state::init0",
            "measure_z",
            "empty_bits",
            "prepend_bit",
            "prepend_bit"
        ]
    );
    assert_eq!(body.steps()[0].effect(), "observe");
    assert_eq!(body.steps()[2].effect(), "iso");
    assert_eq!(body.steps()[5].inputs()[0], *body.steps()[3].output());
    assert_eq!(body.steps()[6].inputs()[0], *body.steps()[0].output());
    assert_eq!(body.steps()[6].inputs()[1], *body.steps()[5].output());
    assert_eq!(body.output().fields()[1], *body.steps()[1].output());
    assert_eq!(body.peak_quantum_width(), 2);
}

#[test]
fn concrete_phase_and_repeat_limits_check_zero_and_unused_providers() {
    let program = load_measured_sources().unwrap();
    for (j, d) in [(8, 3), (1, 9)] {
        let instance = program
            .instantiate(
                "amplitude::amplitude_readout",
                naturals(&[("n", 1), ("m", 2), ("j", j), ("d", d)]),
                BTreeMap::new(),
            )
            .unwrap();
        assert_eq!(instance.elaborate().unwrap_err().code(), "limit");
    }
    let provider =
        " pub unitary fn rotate[const j: Nat, const d: Nat](q: Q<Bit>) -> Q<Bit> { phase[j,d](q) }";
    let main = "pub unitary fn f[const U: Op<Bit>](q: Q<Bit>) -> Q<Bit> { q }";
    let program = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([
            ("main".into(), main.into()),
            ("dep".into(), provider.into()),
        ]),
    )
    .unwrap();
    let operations = BTreeMap::from([(
        "U".into(),
        OperationBinding::new("dep::rotate", naturals(&[("j", 1), ("d", 9)])),
    )]);
    let instance = program
        .instantiate("main::f", BTreeMap::new(), operations)
        .unwrap();
    assert_eq!(instance.elaborate().unwrap_err().code(), "limit");
    for count in ["257", "2^9", "power(power(U,2),256)"] {
        let op = if count.starts_with("power(") {
            count.into()
        } else {
            format!("power(U,{count})")
        };
        let main = format!(
            "pub unitary fn f[const U: Op<Bit>](c: Q<Bit>, q: Q<Bit>) -> (Q<Bit>,Q<Bit>) requires Controllable(U) {{ controlled(power({op},0))(c,q) }}"
        );
        let program = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("main".into(), main), ("dep".into(), provider.into())]),
        )
        .unwrap();
        let operations = BTreeMap::from([(
            "U".into(),
            OperationBinding::new("dep::rotate", naturals(&[("j", 1), ("d", 3)])),
        )]);
        assert_eq!(
            program
                .instantiate("main::f", BTreeMap::new(), operations)
                .unwrap()
                .elaborate()
                .unwrap_err()
                .code(),
            "limit"
        );
    }
}

#[test]
fn concrete_elaboration_limits_are_aggregate_and_keep_empty_owners() {
    let mut doubling = "pub unitary fn f(c: Bit) -> Bit { let t = (c,c); ".to_owned();
    for _ in 0..9 {
        doubling.push_str("let t = (t,t); ");
    }
    doubling.push_str("c }");
    let program =
        ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&doubling)).unwrap();
    assert_eq!(
        program
            .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap_err()
            .code(),
        "limit"
    );
    let source = " pub unitary fn f[const n: Nat](q: Q<Bit>) -> Q<Bit> { let q = qfor static k in 0..n carry q = q { yield h(q); }; qfor static k in 0..n carry q = q { yield h(q); } }";
    let program = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source)).unwrap();
    assert_eq!(
        program
            .instantiate("main::f", naturals(&[("n", 513)]), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap_err()
            .code(),
        "limit"
    );
    let graph = program
        .instantiate("main::f", naturals(&[("n", 2)]), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    assert_eq!(graph.fold_iterations(), 4);
    assert_eq!(graph.definitions()[graph.root()].steps().len(), 4);
    let program = load_measured_sources().unwrap();
    let graph = program
        .instantiate(
            "readout::measure_bits",
            naturals(&[("n", 0)]),
            BTreeMap::new(),
        )
        .unwrap()
        .elaborate()
        .unwrap();
    let body = &graph.definitions()[graph.root()];
    assert!(body.inputs()[0].ty().is_quantum());
    assert_eq!(body.inputs()[0].ty().width(), Some(0));
    assert!(body.inputs()[0].identity().is_some());
    assert_eq!(
        graph.definitions()[body.steps()[0].called_definition().unwrap()].path(),
        "std::structure::consume_empty"
    );
    assert_eq!(body.output().ty().width(), Some(0));
    assert!(!body.output().ty().is_quantum());
}

#[test]
fn concrete_shared_call_budget_and_recursion_depth_are_enforced() {
    let nested = std::thread::Builder::new().stack_size(2 * 1024 * 1024).spawn(|| {
        let expr = "h(".repeat(16) + "f[n-1](q)" + &")".repeat(16);
        let text = format!(" pub unitary fn f[const n: Nat](q: Q<Bit>) -> Q<Bit> {{ if static n > 0 {{ {expr} }} else {{ q }} }}");
        ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&text)).unwrap().instantiate("main::f", naturals(&[("n",8)]), BTreeMap::new()).unwrap().elaborate().unwrap_err()
    }).unwrap().join().unwrap();
    assert_eq!(nested.code(), "limit");
    assert!(nested.message().contains("combined"));
    let source = "use dep::identity; pub unitary fn f[const n: Nat](q: Q<Bit>) -> Q<Bit> { qfor static k in 0..n carry q = q { yield identity(q); } }";
    let modules = BTreeMap::from([
        ("main".into(), source.into()),
        (
            "dep".into(),
            "pub unitary fn identity(q: Q<Bit>) -> Q<Bit> { q }".into(),
        ),
    ]);
    let program = ParsedProgram::parse(qleisli::edition::Edition::E2026, modules).unwrap();
    let graph = program
        .instantiate("main::f", naturals(&[("n", 4)]), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    assert_eq!(graph.call_instances(), 5);
    assert_eq!(graph.definitions().len(), 2);
    let body = &graph.definitions()[graph.root()];
    assert_eq!(body.steps().len(), 4);
    assert!(
        body.steps()
            .iter()
            .all(|s| s.called_definition() == body.steps()[0].called_definition())
    );
    let e = program
        .instantiate("main::f", naturals(&[("n", 1024)]), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap_err();
    assert_eq!(e.code(), "limit");
    assert!(e.message().contains("calls"));
    let recursive = "pub unitary fn f[const n: Nat](q: Q<Bit>) -> Q<Bit> { if static n == 0 { q } else { f[n-1](q) } }";
    let program =
        ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(recursive)).unwrap();
    assert!(
        program
            .instantiate("main::f", naturals(&[("n", 8)]), BTreeMap::new())
            .unwrap()
            .elaborate()
            .is_ok()
    );
    assert_eq!(
        program
            .instantiate("main::f", naturals(&[("n", 17)]), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap_err()
            .code(),
        "limit"
    );
}

#[test]
fn concrete_unused_call_providers_are_checked_and_zero_repeat_is_retained() {
    let modules = BTreeMap::from([
        ("main".into(),"use skip::skip; use rotate::rotate; pub unitary fn f[const j: Nat, const d: Nat](q: Q<Bit>) -> Q<Bit> { skip[rotate[j,d]](q) }".into()),
        ("skip".into(),"pub unitary fn skip[const U: Op<Bit>](q: Q<Bit>) -> Q<Bit> { q }".into()),
        ("rotate".into()," pub unitary fn rotate[const j: Nat, const d: Nat](q: Q<Bit>) -> Q<Bit> { phase[j,d](q) }".into()),
    ]);
    let program = ParsedProgram::parse(qleisli::edition::Edition::E2026, modules).unwrap();
    assert_eq!(
        program
            .instantiate("main::f", naturals(&[("j", 8), ("d", 3)]), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap_err()
            .code(),
        "limit"
    );
    let modules = BTreeMap::from([
        ("main".into(),"use rotate::rotate; pub unitary fn f(c: Q<Bit>, q: Q<Bit>) -> (Q<Bit>,Q<Bit>) { controlled(power(rotate,0))(c,q) }".into()),
        ("rotate".into()," pub unitary fn rotate(q: Q<Bit>) -> Q<Bit> { phase[1,3](q) }".into()),
    ]);
    let graph = ParsedProgram::parse(qleisli::edition::Edition::E2026, modules)
        .unwrap()
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let body = &graph.definitions()[graph.root()];
    let operation = body.steps()[0].operation().unwrap();
    assert_eq!(operation.repeat_count(), Some(0));
    assert_eq!(
        graph.definitions()[operation.child().unwrap().definition().unwrap()].steps()[0]
            .primitive(),
        Some("phase")
    );
}

fn proposal(
    entry: &str,
    ns: &[(&str, u32)],
    operations: BTreeMap<String, OperationBinding>,
) -> qleisli::frontend::compile::HierarchyProposal {
    let proposal = load_measured_sources()
        .unwrap()
        .instantiate(entry, naturals(ns), operations)
        .unwrap()
        .elaborate()
        .unwrap()
        .lower()
        .unwrap();
    // Optional diagnostic export for separately audited native checker experiments.
    if let Some(directory) = std::env::var_os("QLEISLI_SIZED_PROPOSALS") {
        let directory = PathBuf::from(directory);
        std::fs::create_dir_all(&directory).unwrap();
        let stem = format!(
            "{}-{}",
            entry.replace("::", "-"),
            ns.iter()
                .map(|(k, v)| format!("{k}{v}"))
                .collect::<Vec<_>>()
                .join("-")
        );
        std::fs::write(directory.join(format!("{stem}.json")), proposal.payload()).unwrap();
        std::fs::write(
            directory.join(format!("{stem}.request.json")),
            proposal.comparison_request(),
        )
        .unwrap();
    }
    proposal
}
fn evolution(n: u32) -> BTreeMap<String, OperationBinding> {
    BTreeMap::from([(
        "U".into(),
        OperationBinding::new(
            "evolution::evolve",
            naturals(&[("n", n), ("j", 1), ("d", 3)]),
        ),
    )])
}

// Retained bounded historical regressions receive only a test-local header
// translation. The original files and QFT algorithm remain unchanged; this
// adapter grants no production syntax fallback or generic implementation scope.
fn historical_fourier_header(source: &str) -> String {
    let old = "fourier[static n: Nat]";
    assert_eq!(source.matches(old).count(), 1);
    source.replacen(old, "fourier[const n: Nat]", 1)
}

fn delayed_fourier_source() -> String {
    historical_fourier_header(&common::current_source_text(
        "tests/fixtures/frontend_v030/qfor/current/tests/fixtures/frontend_v030/ordinary-type-cutover/current/sized_clients/delayed_fourier.qli",
    ))
}

fn fourier_source_proposal(source: &str, n: u32) -> qleisli::frontend::compile::HierarchyProposal {
    ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([("fourier".into(), source.into())]),
    )
    .unwrap()
    .instantiate("fourier::fourier", naturals(&[("n", n)]), BTreeMap::new())
    .unwrap()
    .elaborate()
    .unwrap()
    .lower()
    .unwrap()
}

fn inverse_fourier_source_proposal(
    source: &str,
    n: u32,
) -> qleisli::frontend::compile::HierarchyProposal {
    let client = "use fourier::fourier; pub unitary fn inverse[const n: Nat](q: Q<Bits<n>>) -> Q<Bits<n>> requires n >= 1 { adjoint(fourier[n])(q) }";
    ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([
            ("fourier".into(), source.into()),
            ("client".into(), client.into()),
        ]),
    )
    .unwrap()
    .instantiate("client::inverse", naturals(&[("n", n)]), BTreeMap::new())
    .unwrap()
    .elaborate()
    .unwrap()
    .lower()
    .unwrap()
}

#[test]
fn lowering_profile_preflight_identifies_unsupported_root_signatures() {
    for (source, reason) in [
        (
            "pub unitary fn f(c: Bit) -> Bit { c }",
            "classical entry values",
        ),
        (
            " pub unitary fn f() -> Bits<0> { empty_bits() }",
            "classical results",
        ),
        (
            " pub observe fn f(q: Q<Bit>) -> Bit { measure_z(q) }",
            "exactly one Bits",
        ),
    ] {
        let prepared = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source))
            .unwrap()
            .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
        let error = prepared.check_lowering_profile().unwrap_err();
        assert_eq!(
            prepared.hierarchy_eligibility().unwrap(),
            HierarchyEligibility::Ineligible(error.clone())
        );
        assert_eq!(error.code(), "unsupported");
        assert!(error.message().contains(reason), "{error}");
        assert_eq!(error.module(), Some("main"));
        assert!(error.span().end > error.span().start && error.span().end <= source.len());
        assert_eq!(prepared.lower().unwrap_err(), error);
    }
    // Preparation now has an explicit hierarchy path with empty readout; the
    // source remains Isometry rather than acquiring an observation effect.
    let preparation = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        sources("use std::state::init0; pub isometry fn f(q:Q<Bit>)->(Q<Bit>,Q<Bit>){(q,init0())}"),
    )
    .unwrap()
    .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
    .unwrap()
    .elaborate()
    .unwrap();
    preparation.check_lowering_profile().unwrap();
    assert_eq!(
        preparation.hierarchy_eligibility().unwrap(),
        HierarchyEligibility::Eligible
    );
    assert_eq!(
        preparation.definitions()[preparation.root()].effect(),
        "iso"
    );
    assert!(preparation.lower().unwrap().is_instrument());
    // The public Isometry contract selects the existing empty-readout adapter;
    // the actual H body and Raw proposal remain Unitary.
    let program = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        sources(" pub isometry fn f(q:Q<Bit>)->Q<Bit>{h(q)}"),
    )
    .unwrap();
    assert_eq!(
        program.public_function_effect("main::f"),
        Some(qleisli::ir::Effect::Isometry)
    );
    let prepared = program
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    assert_eq!(prepared.definitions()[prepared.root()].effect(), "unitary");
    prepared.check_lowering_profile().unwrap();
    assert_eq!(
        prepared.hierarchy_eligibility().unwrap(),
        HierarchyEligibility::Eligible
    );
    assert!(prepared.lower().unwrap().is_instrument());
    assert_eq!(
        prepared.lower_raw().unwrap().definition().effect(),
        "unitary"
    );

    // A public Observe contract over the same pure body still cannot select
    // either pure hierarchy profile, even when the implementation is visible.
    let observing = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        sources(" pub observe fn f(q:Q<Bit>)->Q<Bit>{h(q)}"),
    )
    .unwrap()
    .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
    .unwrap()
    .elaborate()
    .unwrap();
    let error = observing.check_lowering_profile().unwrap_err();
    assert!(error.message().contains("matching checked public effect"));
    assert_eq!(
        observing.hierarchy_eligibility().unwrap(),
        HierarchyEligibility::Ineligible(error.clone())
    );
    assert_eq!(observing.lower().unwrap_err(), error);
}

#[test]
fn hierarchy_eligibility_retains_boolean_location_and_body_checks() {
    let prepare = |source: &str| {
        ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source))
            .unwrap()
            .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap()
    };
    let source = "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { let unused = 0; q }";
    let prepared = prepare(source);
    let HierarchyEligibility::Ineligible(error) = prepared.hierarchy_eligibility().unwrap() else {
        panic!("unused Boolean work must remain outside the hierarchy profile");
    };
    assert_eq!(error.code(), "unsupported");
    assert_eq!(error.module(), Some("main"));
    assert_eq!(&source[error.span().start..error.span().end], "0");
    assert_eq!(prepared.check_lowering_profile().unwrap_err(), error);
    assert_eq!(prepared.lower().unwrap_err(), error);

    let pure = prepare("pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q }");
    assert_eq!(
        pure.hierarchy_eligibility().unwrap(),
        HierarchyEligibility::Eligible
    );
    pure.check_lowering_profile().unwrap();
    pure.lower().unwrap();

    // Signature admission does not turn a later body restriction into another
    // target-selection opportunity: lowering still reports its actual error.
    let source = "\x20
\x20\x20\x20\x20\x20\x20\x20\x20
        pub observe fn f(q: Q<Bit>, r: Q<Bit>) -> (Q<Bit>,Bits<1>) {
            let b = measure_z(q); let r = h(r); (r,prepend_bit[0](b,empty_bits()))
        }";
    let prepared = prepare(source);
    assert_eq!(
        prepared.hierarchy_eligibility().unwrap(),
        HierarchyEligibility::Eligible
    );
    prepared.check_lowering_profile().unwrap();
    let error = prepared.lower().unwrap_err();
    assert_eq!(error.code(), "unsupported");
    assert_eq!(error.module(), Some("main"));
    assert_eq!(&source[error.span().start..error.span().end], "h(r)");
    assert_eq!(
        error.message(),
        "quantum gate after observation requires a preservation proof"
    );
}

#[test]
fn ordinary_fourier_keeps_each_source_and_its_original_graph() {
    let textbook = historical_fourier_header(&common::current_source_text(
        "tests/fixtures/frontend_v030/qfor/current/corpus/sized/qualtran_qft/fourier.qli",
    ));
    let delayed = delayed_fourier_source();
    for n in 1..=3 {
        let standard = fourier_source_proposal(&textbook, n);
        let reordered = fourier_source_proposal(&delayed, n);
        assert_eq!(
            reordered
                .source()
                .instantiation()
                .program()
                .source("fourier"),
            Some(delayed.as_str())
        );
        for proposal in [&standard, &reordered] {
            assert_eq!(proposal.payload(), proposal.pure_graph());
            assert_eq!(proposal.pure_graph(), proposal.source_trace_graph());
        }
        if n == 3 {
            assert_ne!(standard.payload(), reordered.payload());
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn reordered_fourier_roots_and_inverses_preserve_native_phase_and_reference() {
    use qleisli::interchange::hierarchical::{Kernel, execution::ExecutionLimits};
    let kernel = Kernel::new(
        std::env::var_os("QLEISLI_KERNEL")
            .or_else(|| std::env::var_os("QLEISLI_HIERARCHY_KERNEL"))
            .expect("select audited kernel"),
        qleisli::edition::Edition::E2026,
    );
    let limits = ExecutionLimits {
        max_amplitudes: 4096,
        max_steps: 1_000_000,
    };
    let textbook = historical_fourier_header(&common::current_source_text(
        "tests/fixtures/frontend_v030/qfor/current/corpus/sized/qualtran_qft/fourier.qli",
    ));
    let delayed = delayed_fourier_source();
    for n in 1..=3 {
        for inverse in [false, true] {
            let mut work = vec![];
            for source in [textbook.as_str(), delayed.as_str()] {
                let p = if inverse {
                    inverse_fourier_source_proposal(source, n)
                } else {
                    fourier_source_proposal(source, n)
                };
                // This separate named request copies only the exact interface;
                // its positive-sign mathematical meaning is independent of IR.
                let comparison = std::str::from_utf8(p.comparison_request()).unwrap();
                let interface = comparison
                    .split_once("\"interface\":")
                    .unwrap()
                    .1
                    .split_once(",\"meanings\":")
                    .unwrap()
                    .0;
                let request = format!(
                    r#"{{"format":"qleisli.hierarchy-request","version":1,"profile":"qpe-dyadic8-v1","kind":"equation","effect":"unitary","interface":{interface},"meanings":[{{"interface":{interface},"body":{{"tag":"qft","width":{n}}}}}],"entry":0}}"#
                );
                // The current named Fourier contract requires identical input/output
                // owners. Direct source roots retain their fresh output owner;
                // their independent matrix oracle below checks the full meaning.
                if !inverse && n == 1 && source == textbook {
                    let error = kernel
                        .check_against(p.payload(), request.as_bytes())
                        .unwrap_err();
                    assert_eq!(error.code, "contract");
                }
                let checked = kernel
                    .check_against(p.payload(), p.comparison_request())
                    .unwrap_or_else(|error| {
                        panic!("width {n}, delayed {}: {error}", source == delayed)
                    });
                work.push(checked.reconstruction().structural_work());
                let d = 1usize << n;
                let mut input = vec![[0.0, 0.0]; d * d];
                for x in 0..d {
                    input[x + d * x] = [1.0, 0.0];
                }
                let output = checked.execute(&input, d, limits).unwrap();
                let expected = (0..d * d)
                    .map(|i| {
                        let sign = if inverse { -1.0 } else { 1.0 };
                        let z = phase(sign * ((i / d) * (i % d)) as f64 / d as f64);
                        [z[0] / (d as f64).sqrt(), z[1] / (d as f64).sqrt()]
                    })
                    .collect::<Vec<_>>();
                close(&output.amplitudes, &expected);
            }
            println!(
                "Fourier n={n}, inverse={inverse}: textbook work {}, delayed work {}",
                work[0], work[1]
            );
            assert!(work.into_iter().all(|visits| visits <= 2_000_000));
        }
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn direct_finite_source_gates_preserve_entangled_h_x_references() {
    use qleisli::interchange::hierarchical::{Kernel, execution::ExecutionLimits};
    let kernel = Kernel::new(
        std::env::var_os("QLEISLI_KERNEL")
            .or_else(|| std::env::var_os("QLEISLI_HIERARCHY_KERNEL"))
            .expect("select audited kernel"),
        qleisli::edition::Edition::E2026,
    );
    let input = [[0.3, 0.2], [0.4, -0.1], [-0.2, 0.5], [0.1, 0.3]];
    for (body, expected_kind) in [
        ("h(q)", "H"),
        ("x(q)", "X"),
        ("h(h(q))", "I"),
        ("x(x(q))", "I"),
        ("h(x(h(q)))", "Z"),
        ("h(x(h(x(q))))", "ZX"),
    ] {
        let text = format!(" use std::gate::x; pub unitary fn f(q: Q<Bit>) -> Q<Bit> {{ {body} }}");
        let p = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&text))
            .unwrap()
            .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap()
            .lower()
            .unwrap();
        let checked = kernel
            .check_against(p.payload(), p.comparison_request())
            .unwrap();
        let actual = checked
            .execute(
                &input,
                2,
                ExecutionLimits {
                    max_amplitudes: 4096,
                    max_steps: 1_000_000,
                },
            )
            .unwrap();
        let expected: Vec<_> = input
            .chunks_exact(2)
            .flat_map(|pair| {
                let [a, b] = [pair[0], pair[1]];
                match expected_kind {
                    "H" => [
                        [(a[0] + b[0]) / 2.0f64.sqrt(), (a[1] + b[1]) / 2.0f64.sqrt()],
                        [(a[0] - b[0]) / 2.0f64.sqrt(), (a[1] - b[1]) / 2.0f64.sqrt()],
                    ],
                    "X" => [b, a],
                    "I" => [a, b],
                    "Z" => [a, [-b[0], -b[1]]],
                    "ZX" => [b, [-a[0], -a[1]]],
                    _ => unreachable!(),
                }
            })
            .collect();
        close(&actual.amplitudes, &expected);
    }
}

#[test]
fn untrusted_lowering_retains_source_and_rejects_unproved_effect_retiming() {
    for (n, m) in [(1, 1), (1, 3), (2, 2)] {
        let p = proposal("measurement::qpe", &[("n", n), ("m", m)], evolution(n));
        assert!(p.is_instrument());
        assert!(p.payload().len() < 16 << 20);
        assert_eq!(p.source().instantiation().entry(), "measurement::qpe");
        assert!(
            std::str::from_utf8(p.pure_graph())
                .unwrap()
                .contains("\"repeat\"")
        );
    }
    let program = load_measured_sources().unwrap();
    {
        let error = program
            .instantiate("retiming::retimed", naturals(&[("n", 2)]), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap()
            .lower()
            .unwrap_err();
        assert_eq!(error.code(), "unsupported");
        assert!(error.message().contains("preservation proof"));
    }
    let amplitude = proposal(
        "amplitude::amplitude_readout",
        &[("n", 1), ("m", 2), ("j", 1), ("d", 3)],
        BTreeMap::new(),
    );
    assert_eq!(amplitude.source_events()[0].kind(), "pure");
    assert!(
        amplitude
            .initialization_moves()
            .iter()
            .any(|m| m.crossed_events().contains(&0))
    );
    let classical = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        sources("pub unitary fn f(c: Bit) -> Bit { c }"),
    )
    .unwrap();
    assert_eq!(
        classical
            .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap()
            .lower()
            .unwrap_err()
            .code(),
        "unsupported"
    );
    let reversed = "   pub observe fn f(a: Q<Bit>, b: Q<Bit>) -> Bits<2> { let a = measure_z(a); let b = measure_z(b); let z = empty_bits(); let z = prepend_bit[0](a,z); prepend_bit[1](b,z) }";
    let error = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(reversed))
        .unwrap()
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap()
        .lower()
        .unwrap_err();
    assert!(error.message().contains("chronological"));
}

fn complex_mul(a: [f64; 2], b: [f64; 2]) -> [f64; 2] {
    [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]]
}
fn complex_add(a: [f64; 2], b: [f64; 2]) -> [f64; 2] {
    [a[0] + b[0], a[1] + b[1]]
}
fn phase(turns: f64) -> [f64; 2] {
    let a = std::f64::consts::TAU * turns;
    [a.cos(), a.sin()]
}
fn close(actual: &[[f64; 2]], expected: &[[f64; 2]]) {
    assert_eq!(actual.len(), expected.len());
    let error = actual
        .iter()
        .flatten()
        .zip(expected.iter().flatten())
        .map(|(a, b)| (a - b).abs())
        .fold(0.0, f64::max);
    assert!(error < 1e-10, "complex coefficient error {error}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn sized_bernstein_vazirani_matches_coherent_reference_columns() {
    use qleisli::interchange::hierarchical::{Kernel, execution::ExecutionLimits};

    let edition = qleisli::edition::Edition::E2026;
    let program = ParsedProgram::parse(
        edition,
        BTreeMap::from([
            (
                "oracle".into(),
                include_str!("../corpus/sized/katas_bernstein_vazirani/oracle.qli").into(),
            ),
            (
                "query".into(),
                include_str!("../corpus/sized/katas_bernstein_vazirani/query.qli").into(),
            ),
            (
                "experiment".into(),
                include_str!("../corpus/sized/katas_bernstein_vazirani/experiment.qli").into(),
            ),
        ]),
    )
    .unwrap();
    let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), edition);
    let limits = ExecutionLimits {
        max_amplitudes: 4096,
        max_steps: 1_000_000,
    };
    // Include empty, one-bit, interior and full masks with explicit ordinals.
    for (n, first, end, mask) in [
        (0, 0, 0, 0),
        (1, 0, 1, 1),
        (2, 1, 2, 2),
        (3, 1, 1, 0),
        (3, 1, 2, 2),
        (3, 1, 3, 6),
        (3, 0, 3, 7),
    ] {
        let lower = |entry| {
            program
                .instantiate(
                    entry,
                    naturals(&[("n", n), ("first", first), ("end", end)]),
                    BTreeMap::new(),
                )
                .unwrap()
                .elaborate()
                .unwrap()
                .lower()
                .unwrap()
        };
        for entry in [
            "oracle::parity_into",
            "oracle::parity_phase",
            "query::recover",
        ] {
            let proposal = lower(entry);
            let checked = kernel
                .check_against(proposal.payload(), proposal.comparison_request())
                .unwrap_or_else(|err| panic!("{entry} [{n},{first},{end}]: {err}"));
            let query_dimension = 1usize << n;
            let dimension = if entry == "oracle::parity_into" {
                2 * query_dimension
            } else {
                query_dimension
            };
            let mut input = vec![[0.0, 0.0]; dimension * dimension];
            let mut expected = input.clone();
            // Label every input column with a reference coordinate. Comparing
            // real and imaginary parts retains the phase between all columns.
            for column in 0..dimension {
                let query = column % query_dimension;
                let odd = (query & mask).count_ones() % 2 == 1;
                let (row, sign) = match entry {
                    "oracle::parity_into" if odd => (column ^ query_dimension, 1.0),
                    "oracle::parity_phase" if odd => (column, -1.0),
                    "query::recover" => (column ^ mask, 1.0),
                    _ => (column, 1.0),
                };
                input[column + dimension * column] = [1.0, 0.0];
                expected[row + dimension * column] = [sign, 0.0];
            }
            close(
                &checked
                    .execute(&input, dimension, limits)
                    .unwrap()
                    .amplitudes,
                &expected,
            );
        }
        // The CLI regression covers the zero-width Raw result.
        if n != 0 {
            let proposal = lower("experiment::bernstein_vazirani");
            let checked = kernel
                .check_instrument(proposal.payload(), proposal.comparison_request())
                .unwrap();
            let result = checked.execute(&[[1.0, 0.0]], 1, limits).unwrap();
            assert_eq!(result.measured_bits, n as usize);
            assert_eq!(result.residual_quantum_bits, 0);
            assert_eq!(result.branches.len(), 1 << n);
            for (outcome, amplitudes) in result.branches.iter().enumerate() {
                let amplitude = if outcome == mask { 1.0 } else { 0.0 };
                close(amplitudes, &[[amplitude, 0.0]]);
            }
        }
    }
}

fn sized_cli_report(output: std::process::Output, expected: i32) -> Result<String, String> {
    // Preserve the exit status (including Unix signals) even when a child
    // produces no JSON. A signal must never satisfy an expected refusal.
    if output.status.code() != Some(expected)
        || !output.stderr.is_empty()
        || output.stdout.is_empty()
        || std::str::from_utf8(&output.stdout).is_err()
    {
        return Err(format!(
            "expected exit {expected}, got {}, stdout={:?}, stderr={:?}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        ));
    }
    Ok(String::from_utf8(output.stdout).unwrap())
}

#[cfg(unix)]
#[test]
fn sized_cli_preserves_diagnostics_for_empty_and_signalled_replies() {
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};

    let mut child = Output {
        status: ExitStatus::from_raw(9),
        stdout: vec![],
        stderr: vec![],
    };
    let error = sized_cli_report(child.clone(), 0).unwrap_err();
    assert!(error.contains(&child.status.to_string()), "{error}");
    assert!(error.contains(r#"stdout="", stderr="""#), "{error}");
    child.stdout = b"partial reply".to_vec();
    child.stderr = b"child diagnostic".to_vec();
    let error = sized_cli_report(child, 1).unwrap_err();
    assert!(error.contains("partial reply"), "{error}");
    assert!(error.contains("child diagnostic"), "{error}");
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn sized_bernstein_vazirani_cli_preserves_readout_order_and_bounds() {
    let root =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("corpus/sized/katas_bernstein_vazirani");
    let invoke = |action: &str, entry: &str, n, first, end, expected| {
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_qleisli"));
        cmd.args([action, "--format=json"])
            .arg(format!("--entry={entry}"))
            .arg(format!("--nat=n={n}"))
            .arg(format!("--nat=first={first}"))
            .arg(format!("--nat=end={end}"))
            .args(["oracle", "query", "experiment"].map(|module| {
                format!(
                    "--module={module}={}",
                    root.join(format!("{module}.qli")).display()
                )
            }));
        if action == "sample" {
            cmd.args(["--shots=4", "--seed=0"]);
        }
        let output = cmd
            .output()
            .unwrap_or_else(|error| panic!("{cmd:?} failed to start: {error}"));
        sized_cli_report(output, expected).unwrap_or_else(|error| panic!("{cmd:?}: {error}"))
    };

    let report = invoke("run", "experiment::bernstein_vazirani", 0, 0, 0, 0);
    assert!(
        report.contains(r#""distribution":[{"bits":[],"probability":1}]"#),
        "{report}"
    );
    for (n, first, end, mask) in [(1, 0, 1, 1), (2, 0, 1, 1), (3, 2, 2, 0), (3, 1, 3, 6)] {
        let report = invoke("sample", "experiment::bernstein_vazirani", n, first, end, 0);
        assert!(
            report.contains(&format!(r#""measured_bits":{n},"#)),
            "{report}"
        );
        assert!(
            report.contains(&format!(r#""outcomes":[{mask}, {mask}, {mask}, {mask}]"#)),
            "{report}"
        );
    }

    for (first, end, premise) in [(2, 1, "first <= end"), (1, 4, "end <= n")] {
        let report = invoke("check", "oracle::parity_phase", 3, first, end, 1);
        assert!(report.contains(r#""code":"size""#), "{report}");
        assert!(report.contains(premise), "{report}");
    }
    // Build and check a larger register structurally, without state simulation.
    let report = invoke("check", "oracle::parity_phase", 8, 7, 8, 0);
    assert!(report.contains(r#""ir_profile":"hierarchy""#), "{report}");
    assert!(report.contains(r#""request_checked":true"#), "{report}");
}

fn validated_order_candidate(outcome: usize, bits: usize) -> Option<usize> {
    if outcome == 0 {
        return None;
    }
    let denominator = 1usize << bits;
    let (mut a, mut b) = (outcome, denominator);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    let candidate = denominator / a;
    let mut power = 1;
    for _ in 0..candidate {
        power = power * 2 % 3;
    }
    (power == 1).then_some(candidate)
}
// Finite grid post-processing; it is not an unbiased or exact amplitude claim.
fn amplitude_grid_estimate(outcome: usize, bits: usize) -> f64 {
    (std::f64::consts::PI * outcome as f64 / (1usize << bits) as f64)
        .sin()
        .powi(2)
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn rust_source_proposals_check_natively_and_preserve_small_system_coefficients() {
    use qleisli::{
        interchange::hierarchical::{
            Kernel,
            execution::{ExecutionLimits, SamplingLimits},
        },
        sim::SplitMix64,
    };
    let kernel = Kernel::new(
        std::env::var_os("QLEISLI_KERNEL")
            .or_else(|| std::env::var_os("QLEISLI_HIERARCHY_KERNEL"))
            .expect("select audited kernel"),
        qleisli::edition::Edition::E2026,
    );
    let limits = ExecutionLimits {
        max_amplitudes: 4096,
        max_steps: 1_000_000,
    };
    let sampling = SamplingLimits {
        max_shots: 64,
        execution: ExecutionLimits {
            max_steps: 10_000_000,
            ..limits
        },
    };
    for n in 1..=3 {
        let p = proposal("fourier::fourier", &[("n", n)], BTreeMap::new());
        let checked = kernel
            .check_against(p.payload(), p.comparison_request())
            .unwrap();
        let d = 1usize << n;
        // The reference index labels every input column, preserving all phases.
        let mut input = vec![[0.0, 0.0]; d * d];
        for x in 0..d {
            input[x + d * x] = [1.0, 0.0];
        }
        let output = checked.execute(&input, d, limits).unwrap();
        let expected = (0..d * d)
            .map(|i| {
                let z = phase(((i / d) * (i % d)) as f64 / d as f64);
                [z[0] / (d as f64).sqrt(), z[1] / (d as f64).sqrt()]
            })
            .collect::<Vec<_>>();
        close(&output.amplitudes, &expected);
    }
    // Coherent QPE also accepts a dirty phase register: check every column.
    let p = proposal("estimation::estimate", &[("n", 1), ("m", 2)], evolution(1));
    let checked = kernel
        .check_against(p.payload(), p.comparison_request())
        .unwrap();
    let mut input = vec![[0.0, 0.0]; 64];
    for x in 0..8 {
        input[x + 8 * x] = [1.0, 0.0];
    }
    let output = checked.execute(&input, 8, limits).unwrap();
    let mut expected = vec![[0.0, 0.0]; 64];
    for column in 0usize..8 {
        let target = column / 4;
        let initial_phase = column % 4;
        for y in 0..4 {
            let sum = (0usize..4)
                .map(|k| {
                    let z = phase(k as f64 * (target as f64 / 8.0 - y as f64 / 4.0));
                    let sign = if (k & initial_phase).count_ones() % 2 == 0 {
                        1.0
                    } else {
                        -1.0
                    };
                    [sign * z[0] / 4.0, sign * z[1] / 4.0]
                })
                .fold([0.0, 0.0], complex_add);
            expected[y + 4 * target + 8 * column] = sum;
        }
    }
    close(&output.amplitudes, &expected);
    // The reusable amplitude-estimation provider is G = A Z A† Z, including
    // its global phase. The observing client additionally validates init commutation.
    let p = proposal(
        "amplification::grover",
        &[("n", 1), ("j", 1), ("d", 3)],
        BTreeMap::new(),
    );
    let checked = kernel
        .check_against(p.payload(), p.comparison_request())
        .unwrap();
    let a = |v: [[f64; 2]; 2], inverse: bool| {
        let h = std::f64::consts::FRAC_1_SQRT_2;
        let plus = complex_add(v[0], v[1]);
        let minus = complex_add(v[0], [-v[1][0], -v[1][1]]);
        let u = [h * plus[0], h * plus[1]];
        let w = complex_mul(
            [h * minus[0], h * minus[1]],
            phase(if inverse { -0.125 } else { 0.125 }),
        );
        let plus = complex_add(u, w);
        let minus = complex_add(u, [-w[0], -w[1]]);
        [[h * plus[0], h * plus[1]], [h * minus[0], h * minus[1]]]
    };
    let input = [[0.3, 0.7], [-0.4, 0.1], [0.5, -0.2], [0.9, 0.8]];
    let mut expected = vec![];
    for pair in input.chunks_exact(2) {
        let v = a([pair[0], [-pair[1][0], -pair[1][1]]], true);
        expected.extend(a([v[0], [-v[1][0], -v[1][1]]], false));
    }
    close(
        &checked.execute(&input, 2, limits).unwrap().amplitudes,
        &expected,
    );
    let amplitude = proposal(
        "amplitude::amplitude_readout",
        &[("n", 1), ("m", 2), ("j", 1), ("d", 3)],
        BTreeMap::new(),
    );
    let checked = kernel
        .check_instrument(amplitude.payload(), amplitude.comparison_request())
        .unwrap();
    let pass = amplitude.validate_initialization_moves(&checked).unwrap();
    let native = kernel
        .check_instrument_native(amplitude.payload(), amplitude.comparison_request())
        .unwrap();
    let native_pass = amplitude
        .validate_initialization_moves_native(&native)
        .unwrap();
    assert_eq!(native_pass.movements(), pass.movements());
    assert!(pass.movements() > 0);
    let actual = checked.execute(&input, 2, limits).unwrap();
    let mut independent_amplitude = vec![];
    for y in 0..4 {
        let mut expected = vec![];
        for pair in input.chunks_exact(2) {
            let mut v = a([pair[0], pair[1]], false);
            let mut sum = [[0.0, 0.0]; 2];
            for k in 0..4 {
                let factor = phase(-((k * y) as f64) / 4.0);
                for b in 0..2 {
                    let z = complex_mul(v[b], factor);
                    sum[b] = complex_add(sum[b], [z[0] / 4.0, z[1] / 4.0]);
                }
                let w = a([v[0], [-v[1][0], -v[1][1]]], true);
                v = a([w[0], [-w[1][0], -w[1][1]]], false);
            }
            expected.extend(sum);
        }
        close(&actual.branches[y], &expected);
        independent_amplitude.push(expected);
    }
    let shots = checked
        .sample_normalized_shots(&input, 2, 64, &mut SplitMix64::new(43), sampling)
        .unwrap();
    let input_norm: f64 = input.iter().flatten().map(|x| x * x).sum();
    let estimates = shots
        .shots
        .iter()
        .map(|s| amplitude_grid_estimate(s.outcome, shots.measured_bits))
        .collect::<Vec<_>>();
    assert_eq!(estimates.len(), 64);
    for (shot, estimate) in shots.shots.iter().zip(estimates) {
        let branch = &independent_amplitude[shot.outcome];
        let weight: f64 = branch.iter().flatten().map(|x| x * x).sum();
        assert!((shot.probability - weight / input_norm).abs() < 1e-11);
        close(
            &shot.amplitudes,
            &branch
                .iter()
                .map(|z| [z[0] / weight.sqrt(), z[1] / weight.sqrt()])
                .collect::<Vec<_>>(),
        );
        let grid = [0.0, 0.5, 1.0, 0.5];
        assert!((estimate - grid[shot.outcome]).abs() < 1e-12);
    }
    let other = proposal("measurement::qpe", &[("n", 1), ("m", 1)], evolution(1));
    assert_eq!(
        other
            .validate_initialization_moves_native(&native)
            .unwrap_err()
            .code(),
        "preservation"
    );
    assert_eq!(
        other
            .validate_initialization_moves(&checked)
            .unwrap_err()
            .code(),
        "preservation"
    );
    // Zero-width owners remain present through structural consume/produce.
    let empty=ParsedProgram::parse(qleisli::edition::Edition::E2026, sources("use std::structure::consume_empty; use std::structure::empty; pub unitary fn f(q: Q<Bits<0>>) -> Q<Bits<0>> { let () = consume_empty(q); empty() }")).unwrap().instantiate("main::f",BTreeMap::new(),BTreeMap::new()).unwrap().elaborate().unwrap().lower().unwrap();
    let checked = kernel
        .check_against(empty.payload(), empty.comparison_request())
        .unwrap();
    let native_empty = kernel
        .check_against_native(empty.payload(), empty.comparison_request())
        .unwrap();
    assert_eq!(
        empty
            .validate_initialization_moves_native(&native_empty)
            .unwrap_err()
            .code(),
        "preservation"
    );
    close(
        &checked
            .execute(&[[0.3, 0.8], [-0.4, 0.2]], 2, limits)
            .unwrap()
            .amplitudes,
        &[[0.3, 0.8], [-0.4, 0.2]],
    );
    for (n, m) in [(1, 1), (1, 2), (1, 3), (2, 2)] {
        let p = proposal("measurement::qpe", &[("n", n), ("m", m)], evolution(n));
        let checked = kernel
            .check_instrument(p.payload(), p.comparison_request())
            .unwrap_or_else(|e| panic!("instrument n={n},m={m}: {e:?}"));
        p.validate_initialization_moves(&checked).unwrap();
        let d = 1usize << n;
        let outcomes = 1usize << m;
        let input = (0..d * 2)
            .map(|i| [(i + 1) as f64 / 7.0, (i % 3) as f64 / -9.0])
            .collect::<Vec<_>>();
        let output = checked.execute(&input, 2, limits).unwrap();
        for y in 0..outcomes {
            let expected = input
                .iter()
                .enumerate()
                .map(|(i, z)| {
                    let theta = ((i % d) & 1) as f64 / 8.0;
                    let sum = (0..outcomes)
                        .map(|k| phase(k as f64 * (theta - y as f64 / outcomes as f64)))
                        .fold([0.0, 0.0], complex_add);
                    complex_mul(*z, [sum[0] / outcomes as f64, sum[1] / outcomes as f64])
                })
                .collect::<Vec<_>>();
            close(&output.branches[y], &expected);
        }
    }
    // The one-bit Z provider has deterministic packed eigenphase labels.
    let z = load_measured_sources()
        .unwrap()
        .instantiate(
            "measurement::qpe",
            naturals(&[("n", 1), ("m", 1)]),
            BTreeMap::from([(
                "U".into(),
                OperationBinding::new(
                    "evolution::evolve",
                    naturals(&[("n", 1), ("j", 1), ("d", 1)]),
                ),
            )]),
        )
        .unwrap()
        .elaborate()
        .unwrap()
        .lower()
        .unwrap();
    let checked_z = kernel
        .check_instrument(z.payload(), z.comparison_request())
        .unwrap();
    z.validate_initialization_moves(&checked_z).unwrap();
    let input_z = [[0.3, 0.7], [-0.4, 0.1], [0.5, -0.2], [0.9, 0.8]];
    let output_z = checked_z.execute(&input_z, 2, limits).unwrap();
    for y in 0..2 {
        close(
            &output_z.branches[y],
            &input_z
                .iter()
                .enumerate()
                .map(|(i, z)| if i % 2 == y { *z } else { [0.0, 0.0] })
                .collect::<Vec<_>>(),
        );
    }
    let p = proposal(
        "order::order_readout",
        &[("n", 2), ("m", 2)],
        BTreeMap::from([(
            "U".into(),
            OperationBinding::new("modular::mul_two", naturals(&[("n", 2)])),
        )]),
    );
    let checked = kernel
        .check_instrument(p.payload(), p.comparison_request())
        .unwrap();
    p.validate_initialization_moves(&checked).unwrap();
    let input = (0..8)
        .map(|i| [(i + 1) as f64 / 7.0, (i % 3) as f64 / -9.0])
        .collect::<Vec<_>>();
    let output = checked.execute(&input, 2, limits).unwrap();
    for y in 0..4 {
        let mut expected = vec![[0.0, 0.0]; 8];
        for (i, z) in input.iter().enumerate() {
            for k in 0..4 {
                let x = i % 4;
                let target = if k % 2 == 0 {
                    x
                } else {
                    ((x << 1) & 3) | (x >> 1)
                };
                let a = complex_mul(*z, phase(-((k * y) as f64) / 4.0));
                expected[target + 4 * (i / 4)] =
                    complex_add(expected[target + 4 * (i / 4)], [a[0] / 4.0, a[1] / 4.0]);
            }
        }
        close(&output.branches[y], &expected);
    }
    let basis_one = [[0.0, 0.0], [1.0, 0.0], [0.0, 0.0], [0.0, 0.0]];
    let shots = checked
        .sample_normalized_shots(&basis_one, 1, 64, &mut SplitMix64::new(42), sampling)
        .unwrap();
    let candidates = shots
        .shots
        .iter()
        .map(|s| validated_order_candidate(s.outcome, shots.measured_bits))
        .collect::<Vec<_>>();
    assert!(candidates.contains(&Some(2)) && candidates.contains(&None));
    for (shot, candidate) in shots.shots.iter().zip(candidates) {
        assert!(shot.outcome == 0 || shot.outcome == 2);
        assert_eq!(candidate, if shot.outcome == 2 { Some(2) } else { None });
        assert!((shot.probability - 0.5).abs() < 1e-11);
        let h = std::f64::consts::FRAC_1_SQRT_2;
        close(
            &shot.amplitudes,
            &[
                [0.0, 0.0],
                [h, 0.0],
                [if shot.outcome == 0 { h } else { -h }, 0.0],
                [0.0, 0.0],
            ],
        );
    }
}

#[test]
fn common_scanner_applies_the_finite_character_policy_to_sized_source() {
    use qleisli::frontend::lexer::lex;
    let declaration = "pub unitary fn f(q: Q<Bit>) -> Q<Bit> { q }";
    for bad in [
        '\r',
        '\u{000b}',
        '\u{000c}',
        '\0',
        '\u{202e}',
        '\u{2028}',
        '\u{0085}',
        '\u{00a0}',
        '\u{200b}',
        '\u{feff}',
        '\u{e0061}',
    ] {
        for (open, close) in [
            ("", ""),
            ("//", "\n"),
            ("//!", "\n"),
            ("///", "\n"),
            ("/*", "*/"),
            ("/*!", "*/"),
            ("/** ", "*/"),
        ] {
            let source = format!("// 日本語\r\n{open}{bad}x{close}{declaration}");
            let finite = lex(&source).unwrap_err();
            let sized = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&source))
                .unwrap_err();
            assert_eq!(sized.code(), "parse");
            assert_eq!(sized.span(), finite.span, "{source:?}");
            assert_eq!(sized.message(), finite.message, "{source:?}");
            assert_eq!(
                &source[sized.span().start..sized.span().end],
                bad.to_string()
            );
        }
    }
    for source in [
        format!("// 日本語\r\n/* α /* β */ γ */{declaration}\r\n"),
        format!("{}λ{}{declaration}", "/*".repeat(64), "*/".repeat(64)),
    ] {
        let parsed =
            ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&source)).unwrap();
        assert_eq!(parsed.source("main"), Some(source.as_str()));
    }
    let source = format!("{}λ{}{declaration}", "/*".repeat(65), "*/".repeat(65));
    let e = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&source)).unwrap_err();
    assert_eq!(e.code(), "parse");
    assert_eq!(e.message(), "comment nesting exceeds 64");
    assert_eq!((e.span().start, e.span().end), (0, 130));
    let source = "// 日本語\r\n/* α /* β */";
    let e = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source)).unwrap_err();
    assert_eq!(e.message(), "unterminated block comment");
    assert_eq!(&source[e.span().start..e.span().end], "/* α /* β */");
}

#[test]
fn common_parser_classifies_reserved_names_and_preserves_numeral_diagnostics() {
    let source = "pub unitary fn fn(q: Q<Bit>) -> Q<Bit> { q }";
    let sized =
        ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source)).unwrap_err();
    let common = qleisli::frontend::parser::parse_module(source).unwrap_err();
    assert_eq!(
        (sized.span(), sized.message()),
        (common.span, common.message.as_str())
    );
    for digits in ["00", "01"] {
        let source =
            format!("// λ\r\npub unitary fn f(q: Q<Bits<{digits}>>) -> Q<Bits<0>> {{ q }}");
        let e =
            ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&source)).unwrap_err();
        assert_eq!(e.code(), "parse");
        assert_eq!(e.message(), "natural literal has a leading zero");
        assert_eq!(&source[e.span().start..e.span().end], digits);
    }
}

#[test]
fn explicit_module_loading_retains_the_same_ast_as_project_loading() {
    use qleisli::frontend::{parser::parse_module, project::Project};
    for source in [
        common::current_source_text(
            "tests/fixtures/frontend_v030/ordinary-type-cutover/current/frontend_v030/common-parser/shared.qli",
        ),
        common::current_source_text(
            "tests/fixtures/frontend_v030/ordinary-type-cutover/current/frontend_v030/common-parser/contextual-type-name.qli",
        ),
        common::current_source_text(
            "tests/fixtures/frontend_v030/qfor/current/tests/fixtures/frontend_v030/ordinary-type-cutover/current/frontend_v030/common-parser/static-fold.qli",
        ),
        common::current_source_text(
            "tests/fixtures/frontend_v030/ordinary-type-cutover/current/frontend_v030/common-parser/counted-control.qli",
        ),
        common::current_source_text(
            "tests/fixtures/frontend_v030/ordinary-type-cutover/current/frontend_v030/common-parser/empty-owner.qli",
        ),
        common::current_source_text(
            "tests/fixtures/frontend_v030/ordinary-type-cutover/current/frontend_v030/common-parser/empty-block.qli",
        ),
    ] {
        let ast = parse_module(&source).unwrap();
        let sized =
            ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&source)).unwrap();
        assert_eq!(sized.syntax("main"), Some(&ast));
        assert_eq!(sized.source("main"), Some(source.as_str()));
        let root = common::SourceRoot::new(&source);
        let project = Project::load(&root.0).unwrap();
        assert_eq!(project.module("main").unwrap().ast, ast);
    }
}

#[test]
fn multi_declaration_syntax_does_not_bypass_the_sized_cycle_boundary() {
    use qleisli::frontend::parser::parse_module;
    let acyclic = include_str!(
        "fixtures/frontend_v030/ordinary-type-cutover/current/frontend_v030/common-parser/multi-declaration.qli"
    );
    let ast = parse_module(acyclic).unwrap();
    assert_eq!(ast.decls.len(), 2);
    let parsed = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(acyclic)).unwrap();
    assert_eq!(parsed.syntax("main"), Some(&ast));
    for entry in ["main::f", "main::g"] {
        parsed
            .instantiate(entry, BTreeMap::new(), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap();
    }
    let cycle = "pub unitary fn f(q:Q<Bit>)->Q<Bit>{g(q)} pub unitary fn g(q:Q<Bit>)->Q<Bit>{f(q)}";
    assert_eq!(parse_module(cycle).unwrap().decls.len(), 2);
    let error = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(cycle)).unwrap_err();
    assert_eq!(error.code(), "cycle");
    assert!(error.message().contains("dependency cycle"));
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn finite_common_forms_reach_ordinary_checking() {
    use qleisli::frontend::{compile::check_project, parser::parse_module};
    // The unused Nat formal remains conditional; declaration checking does not
    // claim that every concrete instance of its generic family was executed.
    for source in [
        "pub unitary fn f(q:Q<Bits<1>>)->Q<Bits<1>>{q}",
        "pub unitary fn f[const n:Nat](q:Q<Bit>)->Q<Bit>{q}",
        "pub unitary fn f(q:Q<Bit>)->Q<Bit>{if static 0 == 0 {q} else {q}}",
    ] {
        parse_module(source).unwrap();
        let root = common::SourceRoot::new(source);
        check_project(&root.0).unwrap_or_else(|error| panic!("{source}: {error}"));
    }
}

#[test]
fn common_syntax_does_not_grant_missing_type_or_capability_support() {
    use qleisli::frontend::{
        compile::{ErrorCode, check_project},
        parser::parse_module,
    };
    // An empty body has Unit result, so the source type error precedes eligibility.
    let source = "pub unitary fn f(q:Q<Bit>)->Q<Bit>{}";
    let error = check_project(&common::SourceRoot::new(source).0).unwrap_err();
    assert_eq!(error.code, ErrorCode::TypeMismatch);
    assert!(
        error.message.contains("expected `Q<Bit>`, found `Unit`"),
        "{error}"
    );
    let source =
        "pub unitary fn f[const U:Op<Bit>](q:Q<Bit>)->Q<Bit>{if static 0 == 0 {q} else {U(q)}}";
    parse_module(source).unwrap();
    reject(source, "access");
    let source = "pub unitary fn f(q:Q<Bits<0>>)->Q<Bits<0>>{let copy=q; q}";
    parse_module(source).unwrap();
    reject(source, "ownership");
    let source = "pub unitary fn f(q:Q<(Unit,Unit)>)->Q<(Unit,Unit)>{q}";
    let ast = parse_module(source).unwrap();
    let parsed = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source)).unwrap();
    assert_eq!(parsed.syntax("main"), Some(&ast));
    let graph = parsed
        .instantiate("main::f", BTreeMap::new(), BTreeMap::new())
        .unwrap()
        .elaborate()
        .unwrap();
    let body = &graph.definitions()[graph.root()];
    let owner = &body.inputs()[0];
    assert!(owner.identity().is_some());
    assert_eq!(owner.identity(), body.output().identity());
    assert!(owner.fields().is_empty() && owner.ty().fields().is_empty());
    let basis = owner.ty().quantum_basis().unwrap();
    assert_eq!(basis.kind(), "tuple");
    assert_eq!(basis.fields().len(), 2);
    assert!(basis.fields().iter().all(|field| field.kind() == "unit"));
}

#[test]
fn contextual_controlled_and_reserved_words_have_one_classification() {
    use qleisli::frontend::{
        ast::{ExprKind, FnBody},
        parser::parse_module,
    };
    let source = common::current_source_text(
        "tests/fixtures/frontend_v030/ordinary-type-cutover/current/frontend_v030/common-parser/runtime-controlled-name.qli",
    );
    let ast = parse_module(&source).unwrap();
    let FnBody::Quantum(body) = &ast.decls[1].body else {
        panic!("runtime body")
    };
    assert!(
        matches!(&body.result.kind,ExprKind::Call { callee,.. } if callee.text == "controlled")
    );
    let source = common::current_source_text(
        "tests/fixtures/frontend_v030/ordinary-type-cutover/current/frontend_v030/common-parser/counted-control.qli",
    );
    let ast = parse_module(&source).unwrap();
    let FnBody::Quantum(body) = &ast.decls[0].body else {
        panic!("runtime body")
    };
    assert!(matches!(&body.result.kind, ExprKind::Controlled { .. }));
    for word in [
        "fn", "Bit", "Q", "true", "not", "meaning", "static", "Adjoint",
    ] {
        let source = format!("pub unitary fn {word}(q:Q<Bit>)->Q<Bit>{{q}}");
        let common = parse_module(&source).unwrap_err();
        let sized =
            ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(&source)).unwrap_err();
        assert_eq!(
            (sized.span(), sized.message()),
            (common.span, common.message.as_str())
        );
    }
}

#[test]
fn existing_empty_sized_spellings_remain_common_syntax() {
    use qleisli::frontend::parser::parse_module;
    for source in [
        "pub unitary fn f()-> Unit{for static i in 0..1 carry ()=(){yield}}",
        "pub unitary fn f(q:Q<Bit>)->Q<Bit>{q[]}",
        "pub unitary fn f(q:Q<Bit>,)->Q<Bit>{q}",
    ] {
        let ast = parse_module(source).unwrap();
        let sized =
            ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source)).unwrap();
        assert_eq!(sized.syntax("main"), Some(&ast));
    }
    let source = "pub unitary fn f(q:Q<Bit>)->Q<Bit>{q[]}";
    let ast = parse_module(source).unwrap();
    let qleisli::frontend::ast::FnBody::Quantum(body) = &ast.decls[0].body else {
        panic!("body")
    };
    assert_eq!(&source[body.result.span.start..body.result.span.end], "q[]");
    reject(
        "pub unitary fn f()-> Unit{for static i in 0..1 carry ()=(){yield;}}",
        "parse",
    );
    reject(
        "pub unitary fn f()-> Unit{for static i in 0..1 carry ()=(){}}",
        "parse",
    );
}

#[test]
fn common_lexical_tables_survive_cloning_and_distinguish_fold_activations() {
    use qleisli::frontend::compile::{ElaboratedProgram, Instantiation};
    fn send_sync<T: Send + Sync>() {}
    send_sync::<ParsedProgram>();
    send_sync::<Instantiation>();
    send_sync::<ElaboratedProgram>();

    let source = "use std::gate::x; pub unitary fn f[const n: Nat](q: Q<Bit>) -> Q<Bit> { qfor static i in 0..n carry q = q { let q = x(q); yield q; } }";
    let original = ParsedProgram::parse(qleisli::edition::Edition::E2026, sources(source)).unwrap();
    let retained = original.clone();
    drop(original);
    // The AST has moved/cloned since indexing. Only owned numeric IDs/Table
    // survive; no address from the borrowed projection index may be retained.
    let elaborated = std::thread::spawn(move || {
        retained
            .instantiate("main::f", naturals(&[("n", 2)]), BTreeMap::new())
            .unwrap()
            .elaborate()
            .unwrap()
    })
    .join()
    .unwrap();
    let root = &elaborated.definitions()[elaborated.root()];
    assert_eq!(root.steps().len(), 2);
    let first = &root.steps()[0];
    let second = &root.steps()[1];
    assert_eq!(first.inputs()[0], root.inputs()[0]);
    assert_eq!(second.inputs()[0], *first.output());
    assert_eq!(root.output(), second.output());
    assert_ne!(first.inputs()[0].identity(), first.output().identity());
    assert_ne!(first.output().identity(), second.output().identity());
}

#[test]
fn common_lexical_static_substitution_uses_callee_binders_and_caller_values() {
    let main = "use helper::apply; pub unitary fn f[const n: Nat, const U: Op<Bits<n>>](q: Q<Bits<n>>) -> Q<Bits<n>> requires Applicable(U) { apply[n,U](q) }";
    let helper = "pub unitary fn apply[const n: Nat, const U: Op<Bits<n>>](q: Q<Bits<n>>) -> Q<Bits<n>> requires Applicable(U) { U(q) }";
    let provider = "pub unitary fn keep[const n: Nat](q: Q<Bits<n>>) -> Q<Bits<n>> { q }";
    let parsed = ParsedProgram::parse(
        qleisli::edition::Edition::E2026,
        BTreeMap::from([
            ("main".into(), main.into()),
            ("helper".into(), helper.into()),
            ("provider".into(), provider.into()),
        ]),
    )
    .unwrap();
    let instance = parsed
        .instantiate(
            "main::f",
            naturals(&[("n", 2)]),
            BTreeMap::from([(
                "U".into(),
                OperationBinding::new("provider::keep", naturals(&[("n", 2)])),
            )]),
        )
        .unwrap();
    drop(parsed);
    let source = instance.clone().elaborate().unwrap();
    let root = &source.definitions()[source.root()];
    assert_eq!(root.naturals(), &naturals(&[("n", 2)]));
    assert_eq!(root.inputs()[0].ty().width(), Some(2));
    assert_eq!(root.output().ty().width(), Some(2));
    let call = &root.steps()[0];
    let called = &source.definitions()[call.called_definition().unwrap()];
    assert_eq!(called.path(), "helper::apply");
    assert_eq!(called.naturals(), &naturals(&[("n", 2)]));
    assert_eq!(called.steps()[0].kind(), "apply");
}

#[test]
fn complete_parsing_and_source_errors_precede_selected_projection() {
    let ordinary = "pub unitary fn f(q:Q<Bit>)->Q<Bit>{q}";
    let unsupported = "classical fn b(x:Bit)->Bit{x}";
    for (a, z, expected_module, expected_code) in [
        (
            unsupported.to_owned(),
            "not valid source".to_owned(),
            "z",
            "parse",
        ),
        (
            format!("use absent::missing; {ordinary}"),
            unsupported.to_owned(),
            "a",
            "module",
        ),
        (
            format!("{ordinary} {unsupported}"),
            "not valid source".to_owned(),
            "z",
            "parse",
        ),
    ] {
        let error = ParsedProgram::parse(
            qleisli::edition::Edition::E2026,
            BTreeMap::from([("a".into(), a), ("z".into(), z)]),
        )
        .unwrap_err();
        assert_eq!(error.code(), expected_code, "{error}");
        assert_eq!(error.module(), Some(expected_module), "{error}");
    }
}
