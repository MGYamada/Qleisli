#!/usr/bin/env python3
"""Tests for the wide build's dependency graph check (#823).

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


DEFAULT = [("qleisli", None, [], ["toml"]), ("toml", REGISTRY, ["parse"], [])]
WIDE = [("qleisli", None, ["packaged-kernel", "wide-rinf-gmp"], ["qleisli-rinf-gmp", "toml"]),
        ("qleisli-rinf-gmp", None, [], ["qleisli-gmp"]), ("qleisli-gmp", None, [], []),
        ("toml", REGISTRY, ["parse"], [])]


class WideDependencies(unittest.TestCase):
    def test_the_wide_build_adds_only_the_two_local_crates(self):
        self.assertEqual(problems(metadata(DEFAULT), metadata(WIDE)), [])

    def test_refuses_gmp_in_the_default_build_or_any_other_wide_change(self):
        cases = []
        default = copy.deepcopy(DEFAULT)
        default[0] = ("qleisli", None, [], ["qleisli-rinf-gmp", "toml"])
        cases.append((default + WIDE[1:3], WIDE, "default build resolves a GMP crate"))
        cases.append((DEFAULT, WIDE + [("libc", REGISTRY, [], [])], "registry dependency graph"))
        wide = copy.deepcopy(WIDE)
        wide[2] = ("qleisli-gmp", None, [], ["toml"])
        cases.append((DEFAULT, wide, "qleisli-gmp must have no Rust dependencies"))
        wide = copy.deepcopy(WIDE)
        wide[1] = ("qleisli-rinf-gmp", None, ["allocation-counts"], ["qleisli-gmp"])
        cases.append((DEFAULT, wide, "qleisli-rinf-gmp must depend only on qleisli-gmp"))
        wide = copy.deepcopy(WIDE)
        wide[0] = ("qleisli", None, ["packaged-kernel", "wide-rinf-gmp"], ["qleisli-gmp", "qleisli-rinf-gmp", "toml"])
        cases.append((DEFAULT, wide, "add exactly qleisli-rinf-gmp"))
        wide = copy.deepcopy(WIDE)
        wide[0] = ("qleisli", None, ["wide-rinf-gmp"], ["qleisli-rinf-gmp", "toml"])
        cases.append((DEFAULT, wide, "exactly packaged-kernel and wide-rinf-gmp"))
        cases.append((DEFAULT, WIDE + [("qleisli-other", None, [], [])], "local crates are"))
        for default, wide, message in cases:
            with self.subTest(message=message):
                self.assertTrue(any(message in problem for problem in problems(metadata(default), metadata(wide))),
                                problems(metadata(default), metadata(wide)))


if __name__ == "__main__":
    unittest.main()
