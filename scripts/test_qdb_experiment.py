#!/usr/bin/env python3
"""Check retained QDB trials as data, without executing archived sources.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import ast
from collections import Counter
from contextlib import redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "qdb/experiments"))
import candidate
import compare
import controls
import fresh
import records
from records import worker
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
        self.reports = Path(self.enterContext(TemporaryDirectory()))
        self.cases = ("positive", "negative")
        self.control = dict(mode="direct", environment={"lean": "pin"}, obligation={"claim": "I"},
                            worker_sha256="worker", obligation_sha256="goal")
        self.result = dict(self.control, mode="live", status="proved", reason="kernel_checked",
                           evidence={"proposal": "original"},
                           api=dict(input_tokens=10, output_tokens=0, cached_input_tokens=0,
                                    launches=1, estimated_nanousd=1000))
        self.enterContext(patch.object(compare, "load_controls",
                                       return_value=dict.fromkeys(compare.ALL_CASES, self.control)))
        self.enterContext(patch.object(records, "reconstruct"))

    def test_independent_samples_are_bounded_and_exclusive(self):
        with patch.object(compare, "trial", return_value=self.result) as run:
            compare.live("binary", None, self.reports, self.cases, samples=3)
            self.assertEqual([call.args[3].name for call in run.call_args_list],
                             [f"{case}-live-{i}.json" for case in self.cases for i in range(1, 4)])
            self.assertIn("USD 0.0000060", self.output.getvalue())
            run.reset_mock()
            with self.assertRaises(FileExistsError):
                compare.live("binary", None, self.reports, self.cases, samples=3)
            (self.reports/"negative-live-2.json").touch()
            with self.assertRaisesRegex(ValueError, "already exists"):
                compare.live("binary", None, self.reports, self.cases, samples=3)
            run.assert_not_called()

    def test_exact_candidate_plan_and_hard_launch_limit(self):
        with patch.object(compare, "trial", return_value=self.result) as run:
            with self.assertRaisesRegex(ValueError, "30-launch"):
                compare.live("binary", None, self.reports, tuple(survey.WIRES), samples=2)
            run.assert_not_called()
            compare.live("binary", None, self.reports, suite=True)
            expected = ["hh", "four"] + ["positive"]*3 + ["negative"]*3 + list(survey.WIRES)
            self.assertEqual(len(expected), 30)
            self.assertEqual([call.args[2] for call in run.call_args_list], expected)
            for call in run.call_args_list:
                self.assertEqual(call.args[4:], ("--thinking", "--codex="+worker.CODEX,
                                                  "--expect-obligation=goal"))
            self.assertEqual(records.read(self.reports/"launch-plan.json")["retries"], 0)

    def test_samples_stop_on_unknown_cost_budget_or_changed_binding(self):
        api = self.result["api"]
        for i, (edit, message) in enumerate([
                (dict(api={}), "No confirmed usage"),
                (dict(api=dict(api, cached_input_tokens=11)), "No confirmed usage"),
                (dict(api=dict(api, estimated_nanousd=True)), "No confirmed usage"),
                (dict(api=dict(api, input_tokens=1_500_000, estimated_nanousd=150_000_000)), "threshold"),
                (dict(worker_sha256="changed"), "worker_sha256"),
                (dict(environment={}), "environment"),
                (dict(obligation_sha256="other"), "obligation_sha256")]):
            reports = self.reports/str(i)
            reports.mkdir()
            with self.subTest(edit=edit), \
                    patch.object(compare, "trial", return_value=dict(self.result, **edit)) as run:
                with self.assertRaisesRegex(ValueError, message):
                    compare.live("binary", None, reports, self.cases, samples=3)
                run.assert_called_once()

    def test_transport_and_provider_failures_never_retry(self):
        for reason in ("transport", "quota", "authentication", "provider_timeout", "invalid_proposal"):
            reports = self.reports/reason
            reports.mkdir()
            result = dict(self.result, reason=reason)
            del result["evidence"]
            with patch.object(compare, "trial", return_value=result) as run:
                with self.assertRaisesRegex(ValueError, "No validated"):
                    compare.live("binary", None, reports, self.cases)
                run.assert_called_once()

    def test_replay_filters_cases_and_detects_changed_proof(self):
        with self.assertRaisesRegex(ValueError, "no matching live"):
            compare.replay("binary", None, self.reports, self.cases)
        for case in self.cases:
            candidate.write(self.reports/f"{case}-live-1.json", envelope(self.result))
        replay = {k: v for k, v in self.result.items() if k != "api"}
        replay["mode"] = "replay"
        with patch.object(compare, "trial", return_value=replay) as run:
            compare.replay("binary", None, self.reports, ["positive"])
            run.assert_called_once()
            self.assertEqual(run.call_args.args[3].name, "positive-replay-1.json")
            self.assertTrue(run.call_args.args[4].startswith("--replay="))
            replay["evidence"] = {"proposal": "changed"}
            with self.assertRaisesRegex(ValueError, "differs on evidence"):
                compare.replay("binary", None, self.reports, ["negative"])


def envelope(result):
    return dict(draft_version=1, tool="qdb", result=result,
                outcome="failed" if result["status"] == "inconclusive" else "ok")


class CandidateStudy(unittest.TestCase):
    """Exercise the complete file protocol on synthetic runs without executing any external tool."""

    def setUp(self):
        self.enterContext(redirect_stdout(StringIO()))
        self.enterContext(patch.object(subprocess, "run", side_effect=AssertionError("external process")))
        root = Path(self.enterContext(TemporaryDirectory()))
        self.args = SimpleNamespace(binary="fake", inputs=root, reports=root/"reports", commit="a"*40,
                                    replay_output=None)
        self.build = {"commit": self.args.commit, "release": records.RELEASE}
        self.enterContext(patch.object(candidate, "identity", return_value=self.build))
        self.enterContext(patch.object(candidate, "environment", return_value=(Path("/pin/bin/lean"), "/oleans")))
        self.enterContext(patch.object(controls, "run", side_effect=self.control))
        self.enterContext(patch.object(compare, "trial", side_effect=self.trial))
        self.enterContext(patch.object(worker, "verify", side_effect=worker.Refusal("proof_failed")))
        for case in ("four", "positive", "negative"):
            (root/f"{case}.layers").write_text(" ".join(records.circuits.layers(case)))
            for suffix in ("ir", "request"):
                (root/f"{case}.{suffix}").write_text(f"fake {case} {suffix}")

    def prepare(self):
        candidate.prepare(self.args, self.build)
        if candidate.RELEASE == "0.3.6":
            self.args.reviewed_controls_sha256 = worker.checksum(self.args.reports/"controls.json")

    def test_036_gate_precedes_reservation_and_replay(self):
        with patch.object(candidate, "RELEASE", "0.3.6"):
            self.prepare()
            self.args.reviewed_controls_sha256 = "0"*64
            with patch.object(compare, "trial", side_effect=AssertionError):
                for operation in (candidate.live, candidate.replay):
                    with self.assertRaisesRegex(ValueError, "different reviewed controls"):
                        operation(self.args, self.build)
            self.assertFalse(any((self.args.reports/name).exists()
                                 for name in ("launch-plan.json", "live.json", "summary.json")))

    def goal(self, case):
        if case in survey.WIRES:
            goal = report(f"{case}-live-1", SURVEY_REPORTS)["obligation"]
        elif case in ("flip-2", "flip-4"):
            goal = report("hh-direct")["obligation"]
            n = int(case[-1])
            goal["subject"].update(entry="main::flip", instance_sha256=str(n)*64)
            goal.update(matrix_product=["X"]*n, nodes=2*n)
        else:
            goal = report(f"{case}-direct")["obligation"]
            if case != "hh":
                goal["subject"].update(artifact_sha256=worker.checksum(self.args.inputs/f"{case}.ir"),
                                       native_request_sha256=worker.checksum(self.args.inputs/f"{case}.request"))
        goal["subject"]["compiler_release"] = records.RELEASE
        return goal

    def simulate(self, case, mode, prior=None):
        goal = self.goal(case)
        job = dict(obligation=goal, obligation_sha256=worker.digest(worker.canonical(goal)), mode=mode,
                   replay=prior, pin=records.PIN, native="", qptl="", codex="", worker_sha256=records.WORKER_SHA)

        def propose(goal, _codex, api, _work, stats):
            api.update(model=worker.MODEL, effort=worker.EFFORT, timeout_seconds=worker.PROVIDER_TIMEOUT,
                       cli_sha256=worker.CODEX_SHA, launches=1, request_count=None, elapsed_ms=1,
                       input_tokens=11, cached_input_tokens=10, output_tokens=4, estimated_nanousd=2200,
                       prompt_sha256=worker.digest(worker.prompt(goal, stats)),
                       schema_sha256=worker.digest(worker.canonical(worker.schema(goal["width"]))))
            if case in ("hh", "four"):
                return dict(action="unitary_equiv", prefix=0, suffix=0, pairs=[], rhs=[])
            data = report(f"{case}-live-1", HIGH if case in compare.CASES else SURVEY_REPORTS)
            return data["evidence"]["selection"]

        def verify(*_):
            if case == "positive" and mode == "direct":
                raise worker.Refusal("tactic_limit")
            if worker.difference(goal):
                raise worker.Refusal("proof_failed")
            return ["Classical.choice", "Quot.sound", "propext"]

        with patch.object(worker, "inventory", return_value=(records.PIN, None, "")), \
                patch.object(worker, "invoke", side_effect=propose), \
                patch.object(worker, "verify", side_effect=verify):
            return worker.execute(job)

    @staticmethod
    def save(dest, result, timings, code):
        candidate.write(dest, envelope(result))
        timings[dest.name] = dict(elapsed_ms=1, exit_code=code, sha256=worker.checksum(dest))
        return result

    def control(self, _binary, args, dest, timings, code=0):
        if dest.stem.startswith("flip-"):
            result = self.simulate(dest.stem, "direct")
        elif dest.stem.startswith("reject-"):
            result = dict(status="inconclusive", reason="stale_trace")
        elif code:
            result = dict(status="inconclusive", code="stale_subject" if dest.stem == "mismatch" else "unsupported")
        else:
            goal = self.goal(dest.stem.removesuffix("-bound"))
            result = dict(status="inconclusive", obligation=goal, obligation_sha256=worker.digest(worker.canonical(goal)))
        return self.save(dest, result, timings, code)

    def trial(self, _binary, inputs, case, dest, *options, timings):
        mode = options[0].removeprefix("--method=")
        prior = None
        if mode == "--thinking":
            mode = "live"
        elif mode.startswith("--replay="):
            prior = records.read(Path(mode.removeprefix("--replay=")))
            mode = "replay"
        result = self.simulate(case, mode, prior)
        return self.save(dest, result, timings, int(result["status"] == "inconclusive"))

    def test_offline_audit_uses_all_controls_and_never_launches_or_replays_a_provider(self):
        self.prepare()
        self.args.audit_controls = self.args.reports.parent/"checked.json"
        with patch.object(compare, "trial", side_effect=AssertionError), \
                patch.object(fresh, "audit", side_effect=lambda checked, *_: {"scripts": checked}):
            candidate.audit_controls(self.args, self.build)
            with self.assertRaisesRegex(ValueError, "new offline audit"):
                candidate.audit_controls(self.args, self.build)
        audit = records.read(self.args.audit_controls)
        self.assertEqual(audit["controls_sha256"], worker.checksum(self.args.reports/"controls.json"))
        self.assertEqual(set(audit["outcomes"]), {"direct", "enumerate"})
        for method in audit["outcomes"].values():
            self.assertEqual(sum(method.values()), len(compare.ALL_CASES))
        linked = {name for script in audit["fresh"]["scripts"].values() for name in script["trials"]}
        self.assertTrue({"positive-enumerate.json", "flip-2.json", "flip-4.json"} <= linked)
        self.assertFalse(any((self.args.reports/name).exists()
                             for name in ("launch-plan.json", "live.json", "summary.json")))

    def test_controls_must_still_match_after_fresh_replay(self):
        self.prepare()
        self.args.audit_controls = self.args.reports.parent/"checked.json"

        def alter(*_):
            capture = self.args.reports/"negative-enumerate.json"
            capture.write_bytes(capture.read_bytes() + b" ")
            return {"scripts": {}}

        with patch.object(fresh, "audit", side_effect=alter), self.assertRaisesRegex(ValueError, "changed capture"):
            candidate.audit_controls(self.args, self.build)
        self.assertFalse(self.args.audit_controls.exists())

    def test_complete_comparison_and_offline_audit(self):
        self.prepare()
        candidate.live(self.args, self.build)
        with self.assertRaisesRegex(ValueError, "already started"):
            candidate.live(self.args, self.build)

        def replay(cmd, *, cwd, env, timeout, **_):
            self.assertEqual(env["PATH"], "/pin/bin")
            if cmd[0] == Path("/pin/bin/lean"):
                self.assertEqual(timeout, 120)
                source = (cwd/"QDBChecked.lean").read_text()
                (cwd/"QDBChecked.olean").write_bytes(b"synthetic")
                names = re.findall(r"namespace (Trial[0-9]+)", source)
                output = "\n".join(f"'{n}.QDB.original' depends on axioms: [propext, Classical.choice, Quot.sound]"
                                   for n in names)
            else:
                self.assertEqual(cmd, [Path("/pin/bin/leanchecker"), "--fresh", "--verbose", "QDBChecked"])
                self.assertEqual(timeout, 900)
                output = "replaying QDBChecked with --fresh"
            return subprocess.CompletedProcess(cmd, 0, output.encode())

        with patch.object(subprocess, "run", side_effect=replay) as calls:
            candidate.replay(self.args, self.build)
            self.assertEqual(calls.call_count, 2)
        reports = self.args.reports
        summary = records.read(reports/"summary.json")
        self.assertTrue(summary["complete"])
        self.assertEqual(summary["usage"]["confirmed_launches"], 30)
        self.assertEqual(summary["usage"]["confirmed_estimate_nanousd"], 66_000)
        self.assertIsNone(summary["usage"]["request_count"])
        self.assertEqual(summary["outcomes"]["live"], {"proved": 17, "counterexample": 13})
        self.assertEqual(summary["outcomes"]["live"], summary["outcomes"]["replay"])
        checks = summary["fresh"]["scripts"]
        linked = {n for check in checks.values() for n in check["trials"]}
        for i in range(1, 4):
            self.assertIn(f"positive-live-{i}.json", linked)
            self.assertIn(f"positive-replay-{i}.json", linked)
        self.assertLess(len(checks), len(linked))
        with self.assertRaisesRegex(ValueError, "new --replay-output"):
            candidate.replay(self.args, self.build)
        altered = reports/"positive-live-1.json"
        altered.write_bytes(altered.read_bytes()+b" ")
        with self.assertRaisesRegex(ValueError, "changed capture"):
            candidate.replay(self.args, self.build)

    def test_stop_on_missing_usage_retains_unattempted_trials(self):
        self.prepare()

        def interrupted(_binary, inputs, case, dest, *options, timings):
            result = self.simulate(case, "live")
            del result["api"]["estimated_nanousd"]
            return self.save(dest, result, timings, 0)

        with patch.object(compare, "trial", side_effect=interrupted) as run:
            with self.assertRaisesRegex(ValueError, "No confirmed usage"):
                candidate.live(self.args, self.build)
            run.assert_called_once()
        live = records.read(self.args.reports/"live.json")
        self.assertFalse(live["finished"])
        self.assertEqual(live["usage"]["unknown_usage"], ["hh-live-1.json"])
        self.assertEqual(len(live["usage"]["unattempted"]), 29)
        with self.assertRaisesRegex(ValueError, "already started"):
            candidate.live(self.args, self.build)
        self.args.replay_output = self.args.inputs/"review"
        with patch.object(fresh, "audit", return_value={}), patch.object(compare, "trial", side_effect=AssertionError):
            with self.assertRaisesRegex(ValueError, "incomplete comparison"):
                candidate.replay(self.args, self.build)
        summary = records.read(self.args.replay_output/"summary.json")
        self.assertFalse(summary["complete"])
        self.assertEqual(len(summary["unreplayed"]), 30)
        self.assertFalse((self.args.reports/"summary.json").exists())

    def test_reject_changed_history_and_proof_metadata(self):
        result = self.simulate("positive", "live")
        records.reconstruct("positive", result, self.args.inputs)
        for location, value in [
            ("obligation.subject.compiler_release", "0.3.3"), ("worker_sha256", "stale"),
            ("environment.packages.mathlib", "other"), ("evidence.lean_sha256", "other"),
            ("evidence.selection.rhs", ["II"]), ("obligation.assumptions", ["false"]),
            ("status", "inconclusive"), ("reason", "proof_failed"), ("axioms", ["sorryAx"]),
            ("stats.work", 0), ("stats.applications", 769), ("api.launches", 2),
            ("api.effort", "medium"), ("api.model", "different"), ("api.request_count", 1),
            ("api.raw_message", "sensitive-marker"),
            ("api.prompt_sha256", "different"), ("api.schema_sha256", "different")
        ]:
            changed = deepcopy(result)
            obj = changed
            *keys, last = location.split(".")
            for key in keys:
                obj = obj[key]
            obj[last] = value
            with self.subTest(location=location), self.assertRaises((ValueError, worker.Refusal)):
                records.reconstruct("positive", changed, self.args.inputs)
        with self.assertRaisesRegex(ValueError, "stale|wrong subject"):
            records.reconstruct("positive", report("positive-live-1", HIGH), self.args.inputs)

    def test_cross_binding_before_launch_and_failed_fresh_audit(self):
        self.prepare()
        with patch.object(compare, "trial", side_effect=AssertionError):
            with self.assertRaisesRegex(ValueError, "different candidate"):
                candidate.live(self.args, dict(self.build, commit="other"))
            path = self.args.reports/"negative-enumerate.json"
            path.write_bytes(path.read_bytes()+b" ")
            with self.assertRaisesRegex(ValueError, "changed capture"):
                candidate.live(self.args, self.build)
        result = self.simulate("hh", "direct")
        checked = fresh.collect([("hh", "hh-direct.json", result)], self.args.inputs)
        forged = b"'Trial0.QDB.original' depends on axioms: [sorryAx]"
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, forged)):
            with self.assertRaisesRegex(ValueError, "axiom audit"):
                fresh.audit(checked, Path("/pin/bin/lean"), "/oleans")


class Retained036(unittest.TestCase):
    """Read the reviewed experiment as data. Never launch a prover, provider or archived program."""

    def setUp(self):
        self.root = ROOT / "tests/fixtures/authoring_sessions/qdb-live-v036"
        self.inputs = self.root / "input"
        self.reports = self.root / "reports"
        index = self.root / "checksums.json"
        self.assertEqual(worker.checksum(index), "4092237d0c85c2fa97750c4de1be1d6cefde076dead064fb88b0a0d757f503ac")
        contents = {str(p.relative_to(self.root)): worker.checksum(p) for p in self.root.rglob("*")
                    if p.is_file() and p not in (index, self.root/"README.md")}
        self.assertEqual(contents, records.read(index))
        self.assertEqual(contents["reports/controls.json"],
                         "a4b626ea72070f6a39881724e05833a3617c88abfbca0b30eb13f1e315522f49")
        self.build = records.read(self.reports/"controls.json")["build"]
        self.assertEqual(self.build["release"], "0.3.6")
        self.assertEqual(self.build["worker_sha256"], records.WORKER_SHA)
        # Only the data reader sees this independently pinned historical inventory.
        # The active CLI and candidate selection retain their own release checks.
        self.enterContext(patch.object(records, "RELEASE", "0.3.6"))
        self.enterContext(patch.object(records, "PIN", self.build["environment"]))
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("external execution")))

    def test_retained_inputs_and_candidate_history(self):
        import hashlib
        history = records.read(self.root/"sources.json")
        parent = history["base"]
        self.assertEqual(parent, "849f8465c5366b77d05d57f786c589ebe3eb45fa")
        self.assertEqual(len(history["stages"]), 3)
        self.assertEqual(history["stages"][0]["commit"], self.build["environment"]["qptl_commit"])
        for stage in history["stages"]:
            raw = stage["raw"].encode()
            self.assertEqual(stage["raw"].splitlines()[1], "parent " + parent)
            oid = hashlib.sha1(f"commit {len(raw)}\0".encode() + raw, usedforsecurity=False).hexdigest()
            self.assertEqual(stage["commit"], oid)
            parent = oid
        self.assertEqual(parent, self.build["commit"])
        self.assertEqual(history["stages"][-1]["raw"].splitlines()[0], "tree " + self.build["tree"])
        self.assertEqual(self.build["inputs"], {
            f"{case}.{ext}": worker.checksum(self.inputs/f"{case}.{ext}")
            for case in ("four", "positive", "negative") for ext in ("layers", "ir", "request")})

    def check_audit(self, audit, trials, modes):
        self.assertEqual(audit["build"], self.build)
        source, scripts = fresh.combined(fresh.collect(trials, self.inputs))
        self.assertEqual(audit["fresh"]["scripts"], scripts)
        self.assertEqual(audit["fresh"]["source_sha256"], worker.digest(source))
        self.assertEqual(audit["fresh"]["fresh_module"], "QDBChecked")
        self.assertEqual(audit["outcomes"], {
            mode: dict(Counter(r["status"] for case, _, r in trials
                               if r["mode"] == mode and case in compare.ALL_CASES)) for mode in modes})
        return len(scripts), sum(len(g["trials"]) for g in scripts.values())

    def test_controls_live_proposals_and_independent_replay(self):
        args = SimpleNamespace(inputs=self.inputs, reports=self.reports)
        baseline = candidate.load_preparation(args, self.build)
        trials = candidate.control_trials(self.reports)
        offline = records.read(self.root/"offline.json")
        self.assertEqual(self.check_audit(offline, trials, ("direct", "enumerate")), (24, 31))
        live = records.read(self.reports/"live.json")
        summary = records.read(self.reports/"summary.json")
        self.assertIs(live["finished"], True)
        self.assertIs(summary["complete"], True)
        self.assertEqual(summary["unreplayed"], [])
        self.assertEqual(live["build"], self.build)
        for audit in (offline, live):
            self.assertEqual(audit["controls_sha256"], worker.checksum(self.reports/"controls.json"))
        self.assertEqual(summary["live_sha256"], worker.checksum(self.reports/"live.json"))
        self.assertEqual((self.reports/"launch-plan.json").read_text(),
                         worker.canonical(dict(trials=candidate.PLAN, retries=0, threshold_nanousd=150_000_000)))
        for arm, audit in (("live", live), ("replay", summary)):
            self.assertEqual(set(audit["timings"]), {f"{c}-{arm}-{i}.json" for c, i in candidate.PLAN})
            candidate.check_files(self.reports, audit["timings"])
        usage = candidate.usage(self.reports)
        self.assertEqual(live["usage"], usage)
        self.assertEqual(summary["usage"], usage)
        self.assertEqual(usage, dict(confirmed_launches=30, request_count=None, not_launched=[],
                                    unknown_usage=[], unattempted=[], confirmed_estimate_nanousd=54_137_400,
                                    confirmed_tokens=dict(input_tokens=257629, cached_input_tokens=0,
                                                          output_tokens=56749)))
        attempts = {}
        for case, index in candidate.PLAN:
            original = None
            for mode in ("live", "replay"):
                name = f"{case}-{mode}-{index}.json"
                result = records.report(self.reports/name, mode)
                records.same(baseline[case], result, records.BINDING)
                if mode == "live":
                    attempts[case, index] = original = result
                else:
                    records.same(original, result, records.OUTCOME)
                trials.append((case, name, result))
        self.assertEqual(self.check_audit(summary, trials, ("direct", "enumerate", "live", "replay")),
                         (30, 63))
        self.assertEqual([sum(records.cost(attempts[c, i]["api"]) for c in group for i in range(1, n+1))
                          for group, n in compare.SUITE], [2_747_600, 24_328_600, 27_061_200])
        self.assertEqual([key for key, r in attempts.items() if r["status"] == "inconclusive"], [("signs", 1)])
        # Trial three leaves the outer pair for the final unitary_equiv call.
        for case, i, count, distinct, prefix, suffix in (
                ("four", 1, 4, 3, 0, 2), ("positive", 1, 768, 9, 0, 2),
                ("positive", 2, 768, 9, 0, 2), ("positive", 3, 767, 9, 1, 3)):
            r = attempts[case, i]
            self.assertEqual(r["status"], "proved")
            self.assertEqual([r["evidence"]["selection"][k] for k in ("prefix", "suffix")], [prefix, suffix])
            self.assertEqual([r["stats"][k] for k in ("applications", "lemmas", "reuse")],
                             [count, distinct, count - distinct])

    def test_reconstructed_live_trial_refuses_changes(self):
        result = records.report(self.reports/"positive-live-1.json", "live")
        for section, field, value in (("api", "estimated_nanousd", 0), ("api", "prompt_sha256", "0"*64),
                                      ("evidence", "lean_sha256", "0"*64), ("evidence", "proposal", {}),
                                      ("stats", "applications", 767), ("obligation", "phase", "projective")):
            altered = deepcopy(result)
            altered[section][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                records.reconstruct("positive", altered, self.inputs)


class Experiment(unittest.TestCase):
    def test_new_release_requires_separately_selected_controls(self):
        with patch.object(candidate, "RELEASE", "0.3.6"), \
                patch.object(candidate, "checkout", side_effect=AssertionError), TemporaryDirectory() as tmp:
            manifest = Path(tmp)/"controls.json"
            manifest.write_bytes(b"earlier controls")
            digest = worker.checksum(manifest)
            for action in ("thinking", "replay"):
                args = SimpleNamespace(thinking=action == "thinking", replay=action == "replay", reports=Path(tmp))
                for wrong in (None, digest.upper(), digest[:-1], digest+"0", "x"*64, "a"*64):
                    args.reviewed_controls_sha256 = wrong
                    with self.subTest(action=action, pin=wrong), self.assertRaisesRegex(ValueError, "reviewed"):
                        candidate.identity(args)
                args.reviewed_controls_sha256 = digest
                candidate.check_study(args)
                manifest.write_bytes(b"other controls")
                with self.assertRaisesRegex(ValueError, "different reviewed controls"):
                    candidate.identity(args)
                manifest.write_bytes(b"earlier controls")
            args.thinking = args.replay = False
            with self.assertRaisesRegex(ValueError, "only to 0.3.6"):
                candidate.identity(args)
            args.reviewed_controls_sha256 = None
            candidate.check_study(args, paid_or_replay=False)
        with patch.object(candidate, "RELEASE", "0.3.5"):
            args.thinking = True
            candidate.check_study(args)
            args.reviewed_controls_sha256 = digest
            with self.assertRaisesRegex(ValueError, "only to 0.3.6"):
                candidate.check_study(args)
        with patch.object(candidate, "RELEASE", "0.3.7"), self.assertRaisesRegex(ValueError, "unsupported"):
            candidate.check_study(args)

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
