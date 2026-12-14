#!/usr/bin/env python3
"""Tests for the compiler and support dependency graph check (#823).

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import copy
import unittest

from check_wide_dependencies import problems

REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"


def metadata(packages):
    """`cargo metadata` shape: rows of (name, source, features, dependency names)."""
    ids = {name: f"{name}-id" for name, *_ in packages}
    return dict(
        packages=[dict(id=ids[name], name=name, version="0.3.2" if source is None else "1.0.0", source=source)
                  for name, source, _, _ in packages],
        resolve=dict(nodes=[dict(id=ids[name], features=list(features),
                                 deps=[dict(name=dep.replace("-", "_"), pkg=ids[dep]) for dep in deps])
                            for name, _, features, deps in packages]))


SUPPORT = [("qleisli-tooling", None, [], ["toml"]), ("toml", REGISTRY, ["parse"], [])]
COMPILER = [("qleisli", None, [], ["qleisli-rinf-gmp", "toml"]),
            ("qleisli-rinf-gmp", None, [], ["qleisli-gmp"]), ("qleisli-gmp", None, [], []),
            ("toml", REGISTRY, ["parse"], [])]


class WideDependencies(unittest.TestCase):
    def test_the_compiler_adds_only_the_two_local_crates(self):
        self.assertEqual(problems(metadata(COMPILER), metadata(SUPPORT)), [])

    def test_default_allocation_counts_reject_in_both_wide_crates(self):
        compiler = copy.deepcopy(COMPILER)
        compiler[1] = ("qleisli-rinf-gmp", None, ["default", "allocation-counts"], ["qleisli-gmp"])
        compiler[2] = ("qleisli-gmp", None, ["allocation-counts"], [])
        errors = problems(metadata(compiler), metadata(SUPPORT))
        self.assertEqual([error.split()[0] for error in errors], ["qleisli-rinf-gmp", "qleisli-gmp"])

    def test_refuses_gmp_in_support_and_unreviewed_compiler_dependencies(self):
        cases = []
        support = copy.deepcopy(SUPPORT)
        support[0] = ("qleisli-tooling", None, [], ["qleisli-rinf-gmp", "toml"])
        cases.append((COMPILER, support + COMPILER[1:3], "support crate resolves a GMP crate"))
        cases.append((COMPILER + [("libc", REGISTRY, [], [])], SUPPORT, "registry dependency graphs differ"))
        compiler = copy.deepcopy(COMPILER)
        compiler[2] = ("qleisli-gmp", None, [], ["toml"])
        cases.append((compiler, SUPPORT, "qleisli-gmp must have no Rust dependencies"))
        compiler = copy.deepcopy(COMPILER)
        compiler[1] = ("qleisli-rinf-gmp", None, ["allocation-counts"], ["qleisli-gmp"])
        cases.append((compiler, SUPPORT, "qleisli-rinf-gmp must depend only on qleisli-gmp"))
        compiler = copy.deepcopy(COMPILER)
        compiler[0] = ("qleisli", None, [], ["qleisli-gmp", "qleisli-rinf-gmp", "toml"])
        cases.append((compiler, SUPPORT, "add exactly qleisli-rinf-gmp"))
        compiler = copy.deepcopy(COMPILER)
        compiler[0] = ("qleisli", None, ["packaged-kernel"], ["qleisli-rinf-gmp", "toml"])
        cases.append((compiler, SUPPORT, "resolve with no Cargo features"))
        cases.append((COMPILER + [("qleisli-other", None, [], [])], SUPPORT, "local crates are"))
        for compiler, support, message in cases:
            with self.subTest(message=message):
                errors = problems(metadata(compiler), metadata(support))
                self.assertTrue(any(message in problem for problem in errors), errors)


if __name__ == "__main__":
    unittest.main()
