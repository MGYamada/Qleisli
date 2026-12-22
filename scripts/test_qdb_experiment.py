#!/usr/bin/env python3
"""Check retained QDB trials as data, without executing archived sources.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import ast
from hashlib import sha256
import json
from pathlib import Path
import re
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[1]
STUDY = ROOT / "tests/fixtures/authoring_sessions/analysis-v035"
REPORTS = ROOT / "tests/fixtures/authoring_sessions/analysis-v035/reports"


def report(name):
    data = json.loads((REPORTS / f"{name}.json").read_bytes())
    if data["tool"] != "qdb":
        raise ValueError(f"Expected a QDB report for {name}")
    return data["result"]


def word(name):
    layers = (STUDY / f"{name}.layers").read_text().split()
    return layers + ["XX", "ZZ"] + layers[::-1] + ["XX", "ZZ"]


class Experiment(unittest.TestCase):
    def test_recorded_limits(self):
        notes = (STUDY / "README.md").read_text()
        for attempt in ("first", "second", "mirror"):
            source = STUDY / f"{attempt}-generator.py"
            self.assertIn(f"({source.name})", notes)
            functions = ast.parse(source.read_text()).body
            self.assertIn("generate", [f.name for f in functions if isinstance(f, ast.FunctionDef)])
        for attempt, reason in [("first", "10000 tokens"), ("second", "1024 calls"),
                                ("third", "checking capacity"), ("mirror", "checking capacity")]:
            path = STUDY / f"{attempt}-positive.json"
            self.assertIn(f"({path.name})", notes)
            error = json.loads(path.read_bytes())["result"]
            self.assertEqual(error["code"], "work_limit")
            self.assertIn(reason, error["message"])

    def test_chunked_source_preserves_product(self):
        project = ROOT / "tests/fixtures/authoring_sessions/analysis-v035/third-source"
        manifest = tomllib.loads((project / "Qlirgo.toml").read_text())
        self.assertEqual(manifest["qrate"]["edition"], "2026")
        main = (project / "main.qli").read_text()
        chunks = [int(n) for n in re.findall(r"chunk_(\d+)\(a, b\)", main)]
        self.assertEqual(chunks, list(range(0, 1540, 32)))
        gates = (project / "gates.qli").read_text()
        alphabet = set(re.findall(r"fn layer_([hxz]{2})\(", gates))
        calls = []
        for offset in range(0, 1540, 384):
            part = (project / f"part_{offset}.qli").read_text()
            calls.extend(re.findall(r"layer_([hxz]{2})\(a, b\)", part))
        self.assertEqual(set(calls), alphabet)
        self.assertEqual([gate.upper() for gate in reversed(calls)], word("positive"))

    def test_independent_methods_share_the_original_goal(self):
        for case in ("hh", "four", "positive", "negative", "hx", "neg"):
            with self.subTest(case=case):
                direct = report(f"{case}-direct")
                goal = direct["obligation"]
                single = {"hh": list("HH"), "hx": list("HXH"), "neg": list("ZXZX")}
                self.assertEqual(goal["matrix_product"], single[case] if case in single else word(case))
                self.assertEqual(goal["claim"], "Z" if case == "hx" else "I")
                self.assertEqual(goal["axis_order"], "low_first")
                encoded = json.dumps(goal, sort_keys=True, separators=(",", ":")) + "\n"
                self.assertEqual(sha256(encoded.encode()).hexdigest(), direct["obligation_sha256"])
                if case in ("hx", "neg"):
                    continue
                for method in ("enumerate", "live-1", "replay-1"):
                    result = report(f"{case}-{method}")
                    self.assertEqual(result["obligation"], goal)
                    self.assertEqual(result["environment"], direct["environment"])
                if case in ("four", "positive"):
                    supplied = report(f"{case}-supplied")
                    self.assertEqual(supplied["mode"], "replay")
                    self.assertEqual(supplied["obligation"], goal)
                    self.assertEqual(supplied["evidence"], report(f"{case}-enumerate")["evidence"])
                    self.assertEqual(supplied["status"], "proved")


if __name__ == "__main__":
    unittest.main()
