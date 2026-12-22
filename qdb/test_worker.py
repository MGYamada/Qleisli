"""Offline regressions for the same module embedded by the Rust QDB driver."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
FIX = ROOT.parent/"tests/fixtures/authoring_sessions/analysis-v035"
PARTS = ("environment", "search", "proof", "provider", "worker")
worker = types.ModuleType("embedded_qdb")
SOURCE = "\n".join((ROOT/f"{name}.py").read_text() for name in PARTS)
# These live trials and their original replays predate the low-first fix.
RECORDED_WORKER = "6779bb0aa8744c7d1afc3985a039a9edde9f7efcbe90f96977e4a77f106f7d97"
# Only the fixed, checked-in Python sources above are executable.
exec(compile(SOURCE, "embedded_qdb", "exec"), worker.__dict__)


def trace(case):
    return json.loads((FIX/"reports"/f"{case}.json").read_bytes())


def stats():
    return dict(candidates=0, work=0)


class TestWorker(unittest.TestCase):
    def test_low_first_witness_coordinates(self):
        for layer, index in [("ZI", 1), ("IZ", 2)]:
            with self.subTest(layer=layer):
                goal = dict(matrix_product=[layer], width=2, claim="I", axis_order="low_first")
                self.assertEqual(worker.difference(goal),
                                 dict(row=index, column=index, actual="-1", expected="1"))

    def test_low_first_off_diagonal_entries(self):
        # XZ flips the selected bit and negates columns where it was set.
        for flip, phase, mask in [("XI", "ZI", 1), ("IX", "IZ", 2)]:
            with self.subTest(flip=flip):
                entries, exponent = worker.matrix([flip, phase])
                self.assertEqual(exponent, 0)
                for row in range(4):
                    for col in range(4):
                        sign = -1 if col & mask else 1
                        self.assertEqual(entries[4*row+col], sign if row == (col ^ mask) else 0)

    def test_phase_sensitive(self):
        self.assertEqual(worker.matrix("HXH"), worker.matrix("Z"))
        self.assertEqual(worker.matrix("HH"), worker.matrix("I"))
        negative, exponent = worker.matrix("ZXZX")
        self.assertEqual(exponent, 0)
        self.assertEqual(negative, (-1, 0, 0, -1))
        # Prepare |+>|0>. The controlled block changes only the second
        # branch. A final H on the control gives the integer amplitudes below.
        def control(block):
            a, _, b, _ = block
            return ((1+a)//2, b//2, (1-a)//2, -b//2)
        self.assertEqual(control(worker.GATES["I"]), (1, 0, 0, 0))
        self.assertEqual(control(negative), (0, 0, 1, 0))

    def test_obligations(self):
        for name, count, distinct in (("four", 4, 3), ("positive", 768, 9), ("negative", 768, 10)):
            layers = (FIX/f"{name}.layers").read_text().split()
            self.assertEqual((len(layers), len(set(layers))), (count, distinct))
            rows = layers + ["XX", "ZZ"] + layers[::-1] + ["XX", "ZZ"]
            result = trace(f"{name}-enumerate")["result"]
            goal = result["obligation"]
            self.assertEqual(rows, goal["matrix_product"])
            self.assertEqual(goal["nodes"], 8*count+16)
            self.assertEqual(worker.difference(goal), result.get("witness"))
            if name == "negative":
                self.assertEqual(layers[384], "IH")
                self.assertEqual(result["witness"], dict(row=0, column=0, actual="-1", expected="1"))
            else:
                summary = stats()
                plan = worker.enumerate_plans(rows, summary)
                self.assertEqual(result["evidence"]["proposal"], plan)
                worker.render(goal, plan, summary)
                self.assertEqual(summary["reuse"], count-distinct)
                self.assertEqual(summary["work"], result["stats"]["work"])

    def test_forbidden_data_and_reuse(self):
        result = trace("four-enumerate")["result"]
        plan = result["evidence"]["proposal"]
        rows = result["obligation"]["matrix_product"]
        for edit in [dict(start=12), dict(count=5), dict(start=True), dict(assumptions=["False"]),
                     dict(action="sorry"), dict(lean="axiom fake : False"), dict(action="run_tac"),
                     dict(lemmas=plan["lemmas"][:-1]), dict(lemmas=2*plan["lemmas"])]:
            with self.assertRaises(worker.Refusal):
                worker.decode(rows, dict(plan, **edit), stats())
        misplaced = deepcopy(plan)
        misplaced["lemmas"][0]["lhs"][0] = "HH"
        with self.assertRaisesRegex(worker.Refusal, "wrong_site"):
            worker.decode(rows, misplaced, stats())
        with self.assertRaisesRegex(worker.Refusal, "abstained"):
            worker.render(result["obligation"], worker.simple("abstain"), stats())
        with self.assertRaisesRegex(worker.Refusal, "work_limit"):
            worker.decode(rows, plan, dict(work=worker.MAX_WORK))

    def test_deny_axioms_and_elaboration_failure(self):
        with worker.tempfile.TemporaryDirectory() as directory:
            for text, code in [("sorryAx", 0), ("Custom", 0), ("propext", 1)]:
                log = f"'QDB.original' depends on axioms: [{text}]".encode()
                with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], code, log)):
                    with self.assertRaises(worker.Refusal):
                        worker.verify("lean", "", "", Path(directory))

    def test_rebuild_replay(self):
        for name in ("hh", "four", "positive", "negative"):
            prior = trace(f"{name}-live-1")
            result = prior["result"]
            checked = trace(f"{name}-replay-1")["result"]
            self.assertEqual(result["worker_sha256"], RECORDED_WORKER)
            self.assertEqual(checked["worker_sha256"], RECORDED_WORKER)
            # Historical evidence can be inspected, but a new worker must
            # refuse credit for a trace generated with a different identity.
            with self.assertRaisesRegex(worker.Refusal, "stale_trace"):
                worker.replay(dict(checked, worker_sha256=worker.digest(SOURCE)), prior)
            for field in ["obligation", "status", "reason", "environment", "evidence", "witness"]:
                self.assertEqual(checked.get(field), result.get(field))
            self.assertNotIn("api", checked)
            evidence = worker.replay(checked, prior)
            goal = checked["obligation"]
            rendered = worker.render(goal, evidence["proposal"], stats())
            self.assertEqual(worker.digest(rendered), evidence["lean_sha256"])
            self.assertEqual(worker.digest(worker.prompt(goal)), result["api"]["prompt_sha256"])
            self.assertEqual(worker.digest(worker.canonical(goal)), result["obligation_sha256"])

    def test_stale_trace_fails_before_proof(self):
        original = trace("hh-live-1")
        result = original["result"]
        job = dict(mode="replay", obligation=result["obligation"], worker_sha256=worker.digest(SOURCE),
                   obligation_sha256=result["obligation_sha256"], qptl="", native="", pin=result["environment"])
        with patch.object(worker, "inventory", return_value=(result["environment"], None, "")), \
                patch.object(worker, "verify", side_effect=AssertionError), \
                patch.object(worker, "invoke", side_effect=AssertionError):
            # Use a fresh, locally rendered direct case as the matching control.
            with patch.object(worker, "verify", return_value=[]):
                control = dict(tool="qdb", result=worker.execute(dict(job, mode="direct")))
                self.assertEqual(worker.execute(dict(job, replay=control))["status"], "proved")
            self.assertEqual(worker.execute(dict(job, replay=original))["reason"], "stale_trace")
            for path in ["obligation.claim", "obligation.assumptions", "obligation.subject.artifact_sha256",
                         "obligation.subject.native_request_sha256", "obligation.subject.instance_sha256",
                         "obligation.subject.stdlib_sha256", "environment.packages.mathlib",
                         "evidence.lean_sha256", "evidence.proposition_sha256", "worker_sha256"]:
                prior = deepcopy(control)
                obj = prior["result"]
                *keys, last = path.split(".")
                for key in keys:
                    obj = obj[key]
                obj[last] = "changed"
                self.assertEqual(worker.execute(dict(job, replay=prior))["reason"], "stale_trace")
            changed = dict(job, pin={}, mode="live")
            self.assertEqual(worker.execute(changed)["reason"], "environment_unavailable")

    def test_provider_receipts(self):
        api = {}
        proposal = worker.simple("unitary_equiv")
        msg = dict(type="item.completed", item=dict(type="agent_message", text=json.dumps(proposal)))
        usage = dict(type="turn.completed", usage=dict(input_tokens=20, cached_input_tokens=10, output_tokens=5))
        self.assertEqual(worker.receipt([msg, usage], api), proposal)
        self.assertEqual(api["estimated_nanousd"], 3600)
        with self.assertRaises(worker.Refusal):
            worker.receipt([msg, msg], {})
        with self.assertRaises(worker.Refusal):
            worker.receipt([dict(type="item.completed", item=dict(type="command_execution"))], {})
        with self.assertRaises(worker.Refusal):
            worker.unique([("action", "abstain"), ("action", "unitary_equiv")])


if __name__ == "__main__":
    unittest.main()
