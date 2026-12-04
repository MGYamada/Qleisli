//! Native QFT hierarchy authoring probe. Numerical oracles live in Python and
//! are never passed to the acceptance API as evidence.
//! Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use qleisli::interchange::hierarchical::Kernel;

mod common;

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn stdlib_fourier_matches_the_original_complete_operator_in_both_domains() {
    use qleisli::edition::Edition;
    use qleisli::frontend::compile::ParsedProgram;
    use qleisli::interchange::native::CoefficientParadigm;
    use std::collections::BTreeMap;

    let kernel = Kernel::new(std::env::var_os("QLEISLI_KERNEL").unwrap(), Edition::E2026);
    let original = common::current_source_text("corpus/sized/qualtran_qft/fourier.qli");
    let header = "fourier[static n: Nat]";
    assert_eq!(original.matches(header).count(), 1);
    let original = original.replacen(header, "fourier[const n: Nat]", 1);
    let clients = r"
        use std::transform::{qft, qft2, qft3};

        pub unitary fn forward[const n: Nat](q: Q<Bits<n>>) -> Q<Bits<n>>
            requires n >= 1 { qft[n](q) }

        pub unitary fn inverse[const n: Nat](q: Q<Bits<n>>) -> Q<Bits<n>>
            requires n >= 1 { adjoint(qft[n])(q) }

        pub unitary fn pair(q: Q<(Bit, Bit)>) -> Q<(Bit, Bit)> { qft2(q) }

        pub unitary fn triple(q: Q<((Bit, Bit), Bit)>) -> Q<((Bit, Bit), Bit)> {
            qft3(q)
        }
    ";
    let original_inverse = format!(
        "{original}
        pub unitary fn inverse[const n: Nat](q: Q<Bits<n>>) -> Q<Bits<n>>
            requires n >= 1 {{ adjoint(fourier[n])(q) }}"
    );
    let phase = "controlled_phase[1,n-stage-k]";
    assert_eq!(original.matches(phase).count(), 1);
    let changed = original.replacen(phase, "controlled_phase[0,n-stage-k]", 1);

    let admit = |source: &str, entry: &str, n: Option<u32>, domain| {
        let proposal =
            ParsedProgram::parse(Edition::E2026, [("main".into(), source.into())].into())
                .unwrap()
                .instantiate(
                    entry,
                    n.into_iter().map(|width| ("n".into(), width)).collect(),
                    BTreeMap::new(),
                )
                .unwrap()
                .elaborate_with_sparse_phases()
                .unwrap()
                .lower_composition_hierarchy(false)
                .unwrap();
        kernel
            .check_against_native_in_paradigm(
                proposal.payload(),
                proposal.comparison_request(),
                domain,
            )
            .unwrap_or_else(|error| {
                panic!("{entry}, width parameter {n:?}, domain={domain:?}: {error}")
            })
    };

    for (n, domain) in [
        (2, CoefficientParadigm::R3),
        (3, CoefficientParadigm::R3),
        (4, CoefficientParadigm::RInfinity),
    ] {
        let standard = admit(clients, "main::forward", Some(n), domain);
        let textbook = admit(&original, "main::fourier", Some(n), domain);
        kernel
            .check_exact_equivalence_native(&textbook, &standard)
            .unwrap_or_else(|error| panic!("forward n={n}, domain={domain:?}: {error}"));

        let standard_inverse = admit(clients, "main::inverse", Some(n), domain);
        let textbook_inverse = admit(&original_inverse, "main::inverse", Some(n), domain);
        kernel
            .check_exact_equivalence_native(&textbook_inverse, &standard_inverse)
            .unwrap_or_else(|error| panic!("inverse n={n}, domain={domain:?}: {error}"));

        let wrong_phase = admit(&changed, "main::fourier", Some(n), domain);
        assert_eq!(
            kernel
                .check_exact_equivalence_native(&standard, &wrong_phase)
                .unwrap_err()
                .code,
            "contract"
        );
    }

    let wide = admit(
        clients,
        "main::forward",
        Some(8),
        CoefficientParadigm::RInfinity,
    );
    assert_eq!(
        wide.coefficient_paradigm(),
        Some(CoefficientParadigm::RInfinity)
    );
    for width in [7, 8] {
        let checked = admit(
            &original,
            "main::fourier",
            Some(width),
            CoefficientParadigm::RInfinity,
        );
        assert!(checked.structural_work() <= 2_000_000);
        assert_eq!(
            checked.coefficient_paradigm(),
            Some(CoefficientParadigm::RInfinity)
        );
    }

    for wrapper in ["main::pair", "main::triple"] {
        let r3 = admit(clients, wrapper, None, CoefficientParadigm::R3);
        let included = kernel.check_r3_inclusion_native(&r3).unwrap();
        assert_eq!(
            included.coefficient_inclusion_source(),
            Some(CoefficientParadigm::R3)
        );
        let direct = admit(clients, wrapper, None, CoefficientParadigm::RInfinity);
        kernel
            .check_exact_equivalence_native(&included, &direct)
            .unwrap_or_else(|error| panic!("{wrapper} domain inclusion: {error}"));
    }
}

#[test]
#[ignore = "run through scripts/test_hierarchical_fourier_base.py with native bound H requests"]
fn reconstruct_bound_hadamard_requests() {
    use qleisli::contract::exact::{Budget, Exact, Matrix};
    use qleisli::contract::{BasisType, DEFAULT_EXACT_WORK};
    use qleisli::interchange::finite_leaf::{UnitaryBoundary, check_unitary};
    use qleisli::ir::{BasisShape, QuantumPort, TokenId, WireId};
    use std::collections::BTreeMap;

    let directory = std::env::var_os("QLEISLI_HADAMARD_FIXTURES").unwrap();
    let directory = std::path::Path::new(&directory);
    let kernel = Kernel::new(
        std::env::var_os("QLEISLI_HIERARCHY_KERNEL").unwrap(),
        qleisli::edition::Edition::E2026,
    );
    let mut budgets = BTreeMap::new();
    for width in 1..=8 {
        let payload = std::fs::read(directory.join(format!("qft-{width}.json"))).unwrap();
        let checked = kernel.inspect(&payload).unwrap();
        budgets.insert(
            width,
            Budget::new(DEFAULT_EXACT_WORK - checked.exact_work()),
        );
    }
    // The requested matrix is independent of every artifact's meaning table.
    let r = Exact::inv_sqrt2();
    let expected = Matrix::new(2, 2, vec![r, r, r, r.neg().unwrap()]).unwrap();
    let requests = std::fs::read_to_string(directory.join("requests.txt")).unwrap();
    let mut count = 0;
    for line in requests.lines() {
        let fields: Vec<_> = line.split('|').collect();
        assert_eq!(fields.len(), 8);
        let [
            name,
            width,
            input,
            output,
            input_axis,
            output_axis,
            outcome,
            file,
        ] = fields.as_slice()
        else {
            unreachable!()
        };
        let width: usize = width.parse().unwrap();
        let port = |owner: &str, axis: &str| QuantumPort {
            token: TokenId(owner.parse().unwrap()),
            wires: vec![WireId(axis.parse().unwrap())],
            shape: BasisShape { bits: 1 },
        };
        let boundary = UnitaryBoundary::new(
            BasisType::Bit,
            port(input, input_axis),
            port(output, output_axis),
        )
        .unwrap();
        let bytes = std::fs::read(directory.join(file)).unwrap();
        let budget = budgets.get_mut(&width).unwrap();
        match check_unitary(
            qleisli::edition::Edition::E2026,
            &bytes,
            &boundary,
            &expected,
            budget,
        ) {
            Ok(checked) => {
                assert_eq!(*outcome, "ok", "{name}");
                assert!(checked.matches(&bytes, &boundary, &expected));
                println!("H|{name}|ok|{}", checked.exact_work());
            }
            Err(error) => {
                assert_eq!(error.code, *outcome, "{name}: {error}");
                println!("H|{name}|{}", error.code);
            }
        }
        count += 1;
    }
    assert_eq!(count, 40); // 36 actual positive requests and four altered requests.
    for (width, budget) in budgets {
        println!("H-WORK|{width}|{}", DEFAULT_EXACT_WORK - budget.remaining());
    }
}

#[test]
#[ignore = "run through scripts/test_hierarchical_qft.py with an audited kernel"]
fn inspect_authored_qft_hierarchies() {
    let kernel = Kernel::new(
        std::env::var_os("QLEISLI_HIERARCHY_KERNEL").unwrap(),
        qleisli::edition::Edition::E2026,
    );
    let directory = std::env::var_os("QLEISLI_QFT_FIXTURES").unwrap();
    let shared = std::env::var("QLEISLI_QFT_CONSTRUCTION").unwrap() == "shared-gradient";
    let widths: &[usize] = if shared {
        &[1, 2, 3, 4, 5, 6, 7, 8]
    } else {
        &[1, 2, 3, 4, 8]
    };
    for &width in widths {
        let path = std::path::Path::new(&directory).join(format!("qft-{width}.json"));
        let payload = std::fs::read(path).unwrap();
        match kernel.inspect(&payload) {
            Ok(checked) => {
                println!(
                    "QFT|{width}|accepted|{}|{}|{}",
                    checked.structural_work(),
                    checked.exact_work(),
                    checked.leaves().len()
                );
                let request = std::fs::read(
                    std::path::Path::new(&directory).join(format!("qft-request-{width}.json")),
                )
                .unwrap();
                if shared {
                    let bound = kernel.check_against(&payload, &request).unwrap();
                    assert_eq!(bound.request(), request);
                    assert_eq!(bound.reconstruction().payload(), payload);
                    assert!(bound.reconstruction().structural_work() <= 2_000_000);
                    // Each distinct H leaf is reconstructed once; shared uses
                    // do not repeat the native finite-leaf charge.
                    let leaves = bound.reconstruction().leaves();
                    assert_eq!(leaves.len(), width);
                    let leaf_work: usize = leaves.iter().map(|(_, l)| l.exact_work()).sum();
                    assert!(leaf_work > 0);
                    assert_eq!(bound.reconstruction().exact_work(), leaf_work);
                    assert!(bound.reconstruction().native_exact_work() > leaf_work);
                    println!(
                        "FOURIER|{width}|accepted|{}|{}",
                        bound.reconstruction().structural_work(),
                        bound.reconstruction().exact_work()
                    );
                } else {
                    // The lifted construction is a distinct unsupported shape.
                    assert!(kernel.check_against(&payload, &request).is_err());
                }
            }
            Err(error) => {
                // The remaining capacity failure is recorded, not accepted as
                // completion of the full width-eight profile.
                assert!(!shared && width == 8, "{width}: {error}");
                assert_eq!(error.code, "limit", "{width}: {error}");
                println!("QFT|{width}|{}|{}", error.code, error.message);
            }
        }
    }
    let mut faults = vec![
        ("layout", "invalid_ir"),
        ("empty-owner", "invalid_ir"),
        ("h", "contract"),
        ("phase", "contract"),
    ];
    if shared {
        faults.push(("repeat", "contract"));
    }
    for (name, code) in faults {
        let payload =
            std::fs::read(std::path::Path::new(&directory).join(format!("invalid-{name}.json")))
                .unwrap();
        assert_eq!(kernel.inspect(&payload).unwrap_err().code, code, "{name}");
        println!("FAULT|{name}|{code}");
    }
}

#[test]
#[ignore = "run through scripts/test_hierarchical_fourier_host.py with an audited kernel"]
fn native_fourier_request_faults() {
    let kernel = Kernel::new(
        std::env::var_os("QLEISLI_HIERARCHY_KERNEL").unwrap(),
        qleisli::edition::Edition::E2026,
    );
    let directory = std::path::PathBuf::from(std::env::var_os("QLEISLI_FOURIER_FIXTURES").unwrap());
    let manifest = std::fs::read_to_string(directory.join("cases.txt")).unwrap();
    for line in manifest.lines() {
        let fields: Vec<_> = line.split('|').collect();
        let [name, artifact, request, inspect, expected, executable] = fields.as_slice() else {
            panic!("invalid case")
        };
        let payload = std::fs::read(directory.join(artifact)).unwrap();
        let request = std::fs::read(directory.join(request)).unwrap();
        if *inspect == "ok" {
            kernel.inspect(&payload).unwrap();
        } else {
            assert_eq!(
                kernel.inspect(&payload).unwrap_err().code,
                *inspect,
                "{name}: full artifact"
            );
        }
        let selected = if executable.is_empty() {
            kernel.clone()
        } else {
            Kernel::new(directory.join(executable), qleisli::edition::Edition::E2026)
        };
        match selected.check_against_native(&payload, &request) {
            Ok(native) => {
                assert_eq!(*expected, "ok", "native-only {name}");
                assert_eq!(native.payload(), payload);
                assert_eq!(native.request(), Some(request.as_slice()));
                assert!(native.exact_work() > 0 && native.exact_work() <= 10_000_000);
            }
            Err(error) => assert_eq!(error.code, *expected, "native-only {name}: {error}"),
        }
        match selected.check_against(&payload, &request) {
            Ok(checked) => {
                assert_eq!(*expected, "ok", "{name}");
                assert_eq!(checked.request(), request);
                assert_eq!(checked.reconstruction().payload(), payload);
                println!(
                    "HOST|{name}|ok|{}|{}",
                    checked.reconstruction().structural_work(),
                    checked.reconstruction().exact_work()
                );
            }
            Err(error) => {
                assert_eq!(error.code, *expected, "{name}: {error}");
                println!("HOST|{name}|{}", error.code);
            }
        }
    }
}
