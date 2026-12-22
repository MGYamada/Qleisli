"""Offline regressions for the same module embedded by the Rust QDB driver."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT/"experiments"))
import survey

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


def envelope(result):
    return dict(tool="qdb", draft_version=1, result=result,
                outcome="failed" if result["status"] == "inconclusive" else "ok")


class TestWorker(unittest.TestCase):
    def test_short_products_against_basis_vector_evolution(self):
        for width, bound in [(1, 6), (2, 3)]:
            alphabet = ["".join(p) for p in product("IHXZ", repeat=width)]
            for length in range(1, bound+1):
                for rows in product(alphabet, repeat=length):
                    wires = ["".join(w) for w in zip(*rows, strict=True)]
                    self.assertEqual(worker.matrix(rows), survey.reference(wires), rows)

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
            # The original wire format did not carry the factored selection.
            # Reconstruct its direct proof and prompt as historical data only.
            with self.assertRaisesRegex(worker.Refusal, "stale_trace"):
                worker.replay(checked, prior)
            evidence = result["evidence"]
            goal = checked["obligation"]
            rendered = worker.render(goal, evidence["proposal"], stats())
            self.assertEqual(worker.digest(rendered), evidence["lean_sha256"])
            self.assertEqual(worker.digest(worker.canonical(goal)), result["obligation_sha256"])

    def test_reconstruct_discovered_proof_without_enumeration(self):
        report = json.loads((FIX/"discovery/positive-live-1.json").read_bytes())["result"]
        goal, api, evidence = report["obligation"], report["api"], report["evidence"]
        summary = stats()
        with patch.object(worker, "enumerate_plans", side_effect=AssertionError), \
                patch.object(worker, "invoke", side_effect=AssertionError):
            self.assertEqual(worker.digest(worker.prompt(goal, summary)), api["prompt_sha256"])
            schema = worker.canonical(worker.schema(goal["width"]))
            self.assertEqual(worker.digest(schema), api["schema_sha256"])
            chosen = evidence["selection"]
            plan = worker.expand_selection(len(goal["matrix_product"]), chosen)
            self.assertEqual(plan, evidence["proposal"])
            source = worker.render(goal, plan, summary)
            self.assertEqual(worker.digest(source), evidence["lean_sha256"])
            for field in ("lemmas", "applications", "reuse", "tactic_calls_reserved", "work"):
                self.assertEqual(summary[field], report["stats"][field])
            # Independently check the local equations and the final residual
            # using exact arithmetic, even on hosts without QPTL installed.
            for lemma in plan["lemmas"]:
                self.assertEqual(worker.matrix(lemma["lhs"]), worker.matrix(lemma["rhs"]))
            _, prefix, core, suffix = worker.decode(goal["matrix_product"], plan, stats())
            self.assertEqual(worker.matrix(prefix + core + suffix), worker.matrix(["II"]))
            mutant = trace("negative-direct")["result"]["obligation"]
            with self.assertRaisesRegex(worker.Refusal, "wrong_site"):
                worker.render(mutant, plan, stats())
            self.assertNotEqual(worker.matrix(["IH", *core, "IH"]), worker.matrix(core))

    def test_high_effort_selection_and_prompt(self):
        first = None
        for index in range(1, 4):
            path = FIX / "high-effort" / f"positive-live-{index}.json"
            r = json.loads(path.read_bytes())["result"]
            api, goal, evidence = r["api"], r["obligation"], r["evidence"]
            self.assertEqual((api["effort"], api["timeout_seconds"]),
                             (worker.EFFORT, worker.PROVIDER_TIMEOUT))
            summary = stats()
            self.assertEqual(worker.digest(worker.prompt(goal, summary)), api["prompt_sha256"])
            choice = evidence["selection"]
            plan = worker.expand_selection(len(goal["matrix_product"]), choice)
            self.assertEqual(plan, evidence["proposal"])
            self.assertEqual(worker.digest(worker.render(goal, plan, summary)), evidence["lean_sha256"])
            self.assertEqual(summary["work"], r["stats"]["work"])
            if first is None:
                first = evidence
            self.assertEqual(evidence, first)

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
                control = envelope(worker.execute(dict(job, mode="direct")))
                self.assertEqual(worker.execute(dict(job, replay=control))["status"], "proved")
            self.assertEqual(worker.execute(dict(job, replay=original))["reason"], "stale_trace")
            for path in ["obligation.claim", "obligation.assumptions", "obligation.phase",
                         "obligation.axis_order", "obligation.matrix_product",
                         "obligation.subject.source_sha256", "obligation.subject.artifact_sha256",
                         "obligation.subject.native_request_sha256", "obligation.subject.instance_sha256",
                         "obligation.subject.stdlib_sha256", "obligation.subject.compiler_release",
                         "obligation.subject.coefficient_paradigm", "environment.packages.mathlib",
                         "environment.checker", "environment.native", "environment.modules",
                         "environment.qptl_commit", "environment.runtime", "environment.lean",
                         "evidence.lean_sha256", "evidence.proposition_sha256", "worker_sha256",
                         "obligation_sha256", "reason", "status"]:
                prior = deepcopy(control)
                obj = prior["result"]
                *keys, last = path.split(".")
                for key in keys:
                    obj = obj[key]
                obj[last] = "changed"
                self.assertEqual(worker.execute(dict(job, replay=prior))["reason"], "stale_trace")
            for edit in (dict(tool="qlt"), dict(draft_version=True), dict(outcome="failed")):
                self.assertEqual(worker.execute(dict(job, replay=dict(control, **edit)))["reason"],
                                 "stale_trace")
            for field in job["pin"]:
                with self.subTest(pin=field):
                    changed = dict(job, pin={**job["pin"], field: "changed"}, mode="live")
                    self.assertEqual(worker.execute(changed)["reason"], "environment_unavailable")

    def test_provider_receipts(self):
        api = {}
        proposal = dict(action="unitary_equiv", prefix=0, suffix=0, rhs=[], pairs=[])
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
        for event in ("item.started", "item.completed"):
            with self.assertRaisesRegex(worker.Refusal, "unapproved_item"):
                worker.receipt([dict(type=event, item=dict(type="command_execution")), msg, usage], {})
        for cause, reason in (("401", "authentication"), ("quota", "quota"),
                              ("connection reset", "transport"), ("model_not_found", "model_unavailable")):
            with self.assertRaisesRegex(worker.Refusal, reason):
                worker.receipt([msg, dict(type="turn.failed", message=cause), usage], {})
        for stream in ([msg], [msg, usage, usage],
                       [msg, dict(type="turn.completed", usage=dict(usage["usage"], cached_input_tokens=21))],
                       [msg, dict(type="turn.completed", usage=dict(usage["usage"], input_tokens=True))]):
            with self.assertRaisesRegex(worker.Refusal, "usage_unavailable"):
                worker.receipt(stream, {})

    def test_provider_failure_does_not_change_the_next_ordinary_result(self):
        ref = trace("hh-direct")["result"]
        job = dict(mode="live", obligation=ref["obligation"], worker_sha256=worker.digest(SOURCE),
                   obligation_sha256=ref["obligation_sha256"], qptl="", native="", codex="",
                   pin=ref["environment"])
        with patch.object(worker, "inventory", return_value=(job["pin"], None, "")), \
                patch.object(worker, "verify", return_value=ref["axioms"]) as verify, \
                patch.object(worker, "invoke") as fake:
            for reason in ("provider_timeout", "quota", "credential_unavailable", "authentication",
                           "provider_failed", "usage_unavailable", "invalid_proposal", "work_limit"):
                fake.side_effect = worker.Refusal(reason)
                rejected = worker.execute(job)
                self.assertEqual((rejected["status"], rejected["reason"]), ("inconclusive", reason))
                self.assertNotIn("evidence", rejected)
                verify.assert_not_called()
                ordinary = worker.execute(dict(job, mode="direct"))
                self.assertEqual(ordinary["status"], "proved")
                self.assertEqual(ordinary["evidence"], ref["evidence"])
                self.assertNotIn("api", ordinary)
                fake.assert_called_once()
                fake.reset_mock()
                verify.reset_mock()
            fake.side_effect = None
            for text in ("unsafe def", "sorry", "axiom", "run_tac", "import X", "secret-marker"):
                fake.return_value = dict(action=text, prefix=0, suffix=0, rhs=[], pairs=[])
                rejected = worker.execute(job)
                self.assertEqual(rejected["reason"], "invalid_proposal")
                self.assertNotIn(text, worker.canonical(rejected))
            verify.assert_not_called()

    def test_mismatched_environment_never_reaches_a_proposal_or_proof(self):
        ref = trace("hh-direct")["result"]
        job = dict(mode="live", obligation=ref["obligation"], worker_sha256=worker.digest(SOURCE),
                   obligation_sha256=ref["obligation_sha256"], qptl="/missing", native="/missing",
                   codex="", pin=ref["environment"])
        with patch.object(worker, "verify", side_effect=AssertionError), \
                patch.object(worker, "invoke", side_effect=AssertionError), \
                patch.object(subprocess, "run", side_effect=AssertionError):
            self.assertEqual(worker.execute(job)["reason"], "environment_unavailable")
            with patch.object(worker, "inventory", side_effect=subprocess.TimeoutExpired("git", 30)):
                self.assertEqual(worker.execute(job)["reason"], "environment_timeout")
        with worker.tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root/"lakefile.toml").write_text('version = "0.3.5"')
            with patch.object(worker, "git", side_effect=[b"qptl/", b"", b"a"*40]):
                self.assertEqual(worker.qptl_revision(root, "0.3.5"), "a"*40)
            for git, release in (([b"qptl/", b""], "0.3.4"), ([b"qptl/", b" M QPTL.lean"], "0.3.5"),
                                 ([b"qptl/", b"", b""], "0.3.5")):
                with patch.object(worker, "git", side_effect=git), self.assertRaises(ValueError):
                    worker.qptl_revision(root, release)

    def test_discovery_input_contains_only_indexed_word_and_goal(self):
        instructions = None
        for case in ("hh", "four", "positive", "negative"):
            goal = trace(f"{case}-direct")["result"]["obligation"]
            summary = stats()
            with patch.object(worker, "enumerate_plans", side_effect=AssertionError), \
                    patch.object(worker, "matrix", side_effect=AssertionError):
                text = worker.prompt(goal, summary)
            header, encoded = text.rstrip().rsplit("\n", 1)
            if instructions is None:
                instructions = header
            self.assertEqual(instructions, header)
            data = json.loads(encoded)
            rows = goal["matrix_product"]
            profiles = []
            for shift in range(-4, 5):
                axis = len(rows)-1+shift
                pairs = [(a, rows[axis-i]) for i, a in enumerate(rows) if i < axis-i < len(rows)]
                if pairs:
                    profiles.append(dict(shift=shift, pairs=len(pairs), distinct=len(set(pairs)),
                                         unequal=sum(a != b for a, b in pairs)))
            self.assertEqual(summary["work"], len(rows)+2*sum(a["pairs"] for a in profiles))
            self.assertEqual(data, dict(basis=["Bit"]*goal["width"], assumptions=[],
                                        target=goal["claim"]*goal["width"], length=len(rows),
                                        alignments=profiles,
                                        frequencies={x: rows.count(x) for x in set(rows)},
                                        product=[dict(offset=i, layers=" ".join(rows[i:i+16]))
                                                 for i in range(0, len(rows), 16)]))
        with self.assertRaisesRegex(worker.Refusal, "work_limit"):
            worker.prompt(goal, dict(work=worker.MAX_WORK-len(rows)))

    def test_selection_is_checked_for_asymmetric_pairs_and_margins(self):
        # H X H = Z gives X H Z = H. Leave a prefix H to finish at I.
        rows = list("HXHZ")
        pair = dict(left="X", right="Z")
        selection = dict(action="reduce", prefix=1, suffix=0, rhs=["H"], pairs=[pair])

        def unfold(data):
            plan = worker.expand_selection(len(rows), data)
            return worker.decode(rows, plan, stats())

        self.assertEqual(unfold(selection), ([0], ["H"], ["H"], []))
        for edit in [dict(prefix=True), dict(suffix=-1), dict(prefix=0), dict(prefix=5),
                     dict(rhs=["Z"]), dict(pairs=[]), dict(pairs=[pair, pair]),
                     dict(pairs=[dict(left="Z", right="X")]), dict(action="unitary_equiv"),
                     dict(assumptions=[]), dict(pairs=[dict(pair, tactic="sorry")]),
                     dict(pairs=[dict(pair, right="sorry")])]:
            with self.subTest(edit=edit), self.assertRaises(worker.Refusal):
                unfold(dict(selection, **edit))
        for action in ("unitary_equiv", "abstain"):
            data = dict(action=action, prefix=0, suffix=0, rhs=[], pairs=[])
            self.assertEqual(worker.expand_selection(2, data), worker.simple(action))

    def test_live_requires_the_proposed_lemmas_even_if_enumeration_could_succeed(self):
        ref = trace("four-direct")["result"]
        goal = ref["obligation"]
        job = dict(mode="live", obligation=goal, worker_sha256=worker.digest(SOURCE),
                   obligation_sha256=ref["obligation_sha256"], qptl="", native="", codex="",
                   pin=ref["environment"])
        selection = dict(action="reduce", prefix=0, suffix=2, rhs=["XX", "ZZ"],
                         pairs=[dict(left=g, right=g) for g in ["XZ", "ZZ", "HZ"]])
        with patch.object(worker, "inventory", return_value=(job["pin"], None, "")), \
                patch.object(worker, "enumerate_plans", side_effect=AssertionError), \
                patch.object(worker, "invoke", return_value=selection) as invoke, \
                patch.object(worker, "verify", return_value=[]) as verify:
            result = worker.execute(job)
            self.assertEqual(result["status"], "proved")
            self.assertEqual(result["evidence"]["selection"], selection)
            self.assertEqual(result["stats"]["reuse"], 1)
            stored = envelope(deepcopy(result))
            replay = dict(job, mode="replay", replay=stored)
            self.assertEqual(worker.execute(replay)["evidence"], result["evidence"])
            invoke.assert_called_once()
            verify.reset_mock()
            stored["result"]["evidence"]["proposal"]["count"] -= 1
            self.assertEqual(worker.execute(replay)["reason"], "stale_trace")
            for edit in [dict(pairs=selection["pairs"][1:]), dict(rhs=["ZZ", "XX"])]:
                invoke.return_value = dict(selection, **edit)
                rejected = worker.execute(job)
                self.assertEqual(rejected["reason"], "wrong_site")
                self.assertNotIn("evidence", rejected)
            verify.assert_not_called()


if __name__ == "__main__":
    unittest.main()
