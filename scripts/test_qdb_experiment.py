#!/usr/bin/env python3
"""Check retained QDB trials as data, without executing archived sources.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import ast
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import tomllib
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "qdb/experiments"))
import compare
import survey

STUDY = ROOT / "tests/fixtures/authoring_sessions/analysis-v035"
REPORTS = ROOT / "tests/fixtures/authoring_sessions/analysis-v035/reports"
DISCOVERY = ROOT / "tests/fixtures/authoring_sessions/analysis-v035/discovery"
HIGH = ROOT / "tests/fixtures/authoring_sessions/analysis-v035/high-effort"
SURVEY = ROOT / "tests/fixtures/authoring_sessions/analysis-v035/survey"
SURVEY_REPORTS = ROOT / "tests/fixtures/authoring_sessions/analysis-v035/survey/reports"


def report(name, directory=REPORTS):
    data = json.loads((directory / f"{name}.json").read_bytes())
    if data["tool"] != "qdb":
        raise ValueError(f"Expected a QDB report for {name}")
    return data["result"]


def word(name):
    layers = (STUDY / f"{name}.layers").read_text().split()
    return layers + ["XX", "ZZ"] + layers[::-1] + ["XX", "ZZ"]


class Sampling(unittest.TestCase):
    def setUp(self):
        self.output = self.enterContext(redirect_stdout(StringIO()))
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.reports = Path(temp.name)
        self.cases = ("positive", "negative")
        self.control = dict(mode="direct", environment={"lean": "pin"},
                            worker_sha256="worker", obligation_sha256="goal")
        for case in self.cases:
            (self.reports/f"{case}-direct.json").write_text(json.dumps(dict(result=self.control)))
        self.result = dict(self.control, mode="live", reason="kernel_checked",
                           api=dict(estimated_nanousd=1000))

    def test_independent_samples_are_bounded_and_exclusive(self):
        with patch.object(compare, "trial", return_value=self.result) as run:
            compare.live("binary", None, self.reports, self.cases, samples=3)
            self.assertEqual([call.args[3].name for call in run.call_args_list],
                             [f"{case}-live-{i}.json" for case in self.cases for i in range(1, 4)])
            self.assertIn("USD 0.0000060", self.output.getvalue())
            run.reset_mock()
            (self.reports/"negative-live-2.json").touch()
            with self.assertRaisesRegex(SystemExit, "already exists"):
                compare.live("binary", None, self.reports, self.cases, samples=3)
            run.assert_not_called()

    def test_samples_stop_on_unknown_cost_budget_or_changed_binding(self):
        for edit, message in [(dict(api={}), "No confirmed usage"),
                              (dict(api=dict(estimated_nanousd=150_000_000)), "threshold"),
                              (dict(worker_sha256="changed"), "worker_sha256"),
                              (dict(environment={}), "environment"),
                              (dict(obligation_sha256="other"), "obligation_sha256"),
                              (dict(reason="quota"), "unavailable")]:
            with self.subTest(edit=edit), \
                    patch.object(compare, "trial", return_value=dict(self.result, **edit)) as run:
                with self.assertRaisesRegex(SystemExit, message):
                    compare.live("binary", None, self.reports, self.cases, samples=3)
                run.assert_called_once()

    def test_transport_retries_are_separate_from_samples(self):
        with patch.object(compare, "trial", return_value=dict(self.result, reason="transport")) as run:
            compare.live("binary", None, self.reports, self.cases)
            self.assertEqual([c.args[2] for c in run.call_args_list],
                             ["positive"]*3 + ["negative"])
            run.reset_mock()
            compare.live("binary", None, self.reports, self.cases, samples=2)
            self.assertEqual(run.call_count, 4)

    def test_replay_filters_cases_and_detects_changed_proof(self):
        data = dict(self.result, evidence={"proposal": "original"})
        for case in self.cases:
            (self.reports/f"{case}-live-1.json").write_text(json.dumps(dict(result=data)))
        replay = {k: v for k, v in data.items() if k != "api"}
        replay["mode"] = "replay"
        with patch.object(compare, "trial", return_value=replay) as run:
            compare.replay("binary", None, self.reports, ["positive"])
            run.assert_called_once()
            self.assertEqual(run.call_args.args[3].name, "positive-replay-1.json")
            self.assertTrue(run.call_args.args[4].startswith("--replay="))
            replay["evidence"] = {"proposal": "changed"}
            with self.assertRaisesRegex(SystemExit, "differs on evidence"):
                compare.replay("binary", None, self.reports, ["negative"])


class Experiment(unittest.TestCase):
    def test_survey_scope_and_unsupported_entries(self):
        first = (SURVEY / "first-main.qli").read_text()
        self.assertIn("adjoint(turn)(a, b)", first)
        self.assertIn("take one owner", report("first-rejection", SURVEY)["message"])
        source = ROOT / "tests/fixtures/authoring_sessions/analysis-v035/survey/source"
        manifest = tomllib.loads((source / "Qlirgo.toml").read_text())
        self.assertEqual(manifest["qrate"]["edition"], "2026")
        entries = re.findall(r"pub unitary fn (\w+)", (source / "main.qli").read_text())
        self.assertEqual(set(entries), set(survey.WIRES) | {"control", "eighth", "turn"})
        for name in ("control", "eighth", "turn"):
            refused = report(f"{name}-bound", SURVEY)
            self.assertEqual(refused["code"], "unsupported")
            self.assertNotIn("api", refused)

    def test_survey_live_and_replay_against_basis_vectors(self):
        for name in survey.WIRES:
            with self.subTest(entry=name):
                live = report(f"{name}-live-1", SURVEY_REPORTS)
                replay = report(f"{name}-replay-1", SURVEY_REPORTS)
                self.assertEqual((live["mode"], replay["mode"]), ("live", "replay"))
                self.assertEqual(live["api"]["launches"], 1)
                self.assertNotIn("api", replay)
                survey.check(name, live)
                survey.check(name, replay)
                self.assertIn(live["status"], ("proved", "counterexample"))
                for key in ("obligation", "obligation_sha256", "environment", "worker_sha256",
                            "evidence", "status", "reason", "axioms", "witness"):
                    self.assertEqual(live.get(key), replay.get(key))
        low = report("low-live-1", SURVEY_REPORTS)
        with self.assertRaisesRegex(ValueError, "expected"):
            survey.check("low", dict(low, witness=dict(low["witness"], row=2, column=2)))

    def test_invalid_replay_cannot_claim_a_successful_witness(self):
        before = json.loads((SURVEY / "negative-stale-before.json").read_bytes())
        after = json.loads((SURVEY / "negative-stale-after.json").read_bytes())
        self.assertEqual(before["outcome"], "ok")
        self.assertEqual(before["result"]["reason"], "invalid_proposal")
        self.assertEqual(before["result"]["witness"], report("negative-live-1", HIGH)["witness"])
        self.assertNotIn("evidence", before["result"])
        self.assertEqual(after["outcome"], "error")
        self.assertEqual(after["result"]["code"], "invalid_replay")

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
                prompt = (STUDY / "initial-prompt.txt").read_text() + json.dumps(
                    dict(basis=["Bit"]*goal["width"], product=goal["matrix_product"],
                         target=goal["claim"]*goal["width"], assumptions=[]),
                    sort_keys=True, separators=(",", ":")) + "\n"
                self.assertEqual(sha256(prompt.encode()).hexdigest(),
                                 report(f"{case}-live-1")["api"]["prompt_sha256"])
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

    def test_discovery_and_offline_controls(self):
        live = report("positive-live-1", DISCOVERY)
        replay = report("positive-replay-1", DISCOVERY)
        self.assertEqual((live["mode"], replay["mode"]), ("live", "replay"))
        self.assertEqual(live["api"]["launches"], 1)
        self.assertNotIn("api", replay)
        self.assertEqual((live["status"], live["reason"]), ("proved", "kernel_checked"))
        for field in ("obligation", "obligation_sha256", "environment", "worker_sha256",
                      "evidence", "status", "reason", "axioms"):
            self.assertEqual(live[field], replay[field])
        selection = live["evidence"]["selection"]
        self.assertEqual(selection["rhs"], ["HH", "XX", "ZZ", "HH"])
        self.assertEqual([live["stats"][k] for k in ("lemmas", "applications", "reuse")],
                         [9, 767, 758])
        timeout = report("positive-timeout", DISCOVERY)
        self.assertEqual(timeout["reason"], "provider_timeout")
        self.assertIsNone(timeout["api"]["estimated_nanousd"])
        self.assertNotIn("evidence", timeout)
        for field in ("obligation", "obligation_sha256", "environment"):
            self.assertEqual(live[field], timeout[field])
            self.assertEqual(live[field], report("positive-direct")[field])
        for case in ("positive", "negative"):
            for mode in ("direct", "enumerate"):
                name = f"{case}-{mode}"
                baseline, current = report(name), report(name, DISCOVERY)
                self.assertEqual(current["worker_sha256"], live["worker_sha256"])
                for field in ("obligation", "obligation_sha256", "environment",
                              "reason", "status", "evidence", "witness"):
                    self.assertEqual(current.get(field), baseline.get(field))

    def test_repeated_high_effort_trials(self):
        for case in ("positive", "negative"):
            direct = report(f"{case}-direct", HIGH)
            for mode in ("direct", "enumerate"):
                current = report(f"{case}-{mode}", HIGH)
                initial = report(f"{case}-{mode}", DISCOVERY)
                for key in ("obligation", "environment", "evidence", "status", "reason", "witness"):
                    self.assertEqual(initial.get(key), current.get(key))
            for index in range(1, 4):
                live = report(f"{case}-live-{index}", HIGH)
                for key in ("obligation", "obligation_sha256", "environment", "worker_sha256"):
                    self.assertEqual(live[key], direct[key])
                api = live["api"]
                self.assertEqual((live["mode"], api["model"], api["effort"], api["launches"]),
                                 ("live", "gpt-6-luna", "high", 1))
                self.assertEqual(api["estimated_nanousd"], 100*api["input_tokens"]
                                 - 90*api["cached_input_tokens"] + 500*api["output_tokens"])
                if case == "positive":
                    self.assertEqual((live["status"], live["reason"]), ("proved", "kernel_checked"))
                    self.assertEqual([live["stats"][k] for k in ("lemmas", "applications", "reuse")],
                                     [9, 768, 759])
                else:
                    self.assertEqual((live["status"], live["reason"]), ("counterexample", "abstained"))
                    self.assertEqual(live["witness"], dict(row=0, column=0, actual="-1", expected="1"))
                    self.assertEqual(live["evidence"]["selection"]["action"], "abstain")
                offline = report(f"{case}-replay-{index}", HIGH)
                self.assertEqual(offline["mode"], "replay")
                self.assertNotIn("api", offline)
                for key in ("evidence", "obligation", "environment", "worker_sha256",
                            "status", "reason", "witness", "axioms"):
                    self.assertEqual(offline.get(key), live.get(key))


if __name__ == "__main__":
    unittest.main()
