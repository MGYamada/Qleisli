#!/usr/bin/env python3
"""Test the coverage gate and independent oracles without spawning a compiler.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from copy import deepcopy
from dataclasses import replace
import json
import math
from pathlib import Path
import unittest
from unittest.mock import patch

from check_route_matrix import (
    book_with_table, matrix, mixed_matrix, mixed_target, ratchet, read_record, require_mixed, summarize,
)
from route_commands import cli, distribution, doctests, qcp, qlt, refusal, verify_probabilities
from route_corpus import (
    BOOK, CASES, CORPUS, ENTRY, FINITE, LIMITS, MIXED, PROFILES, QLT, R3, RECORD, ROOT,
    WIDE, profiles, scope, sha256,
)

CASES_BY_NAME = {case.name: case for case in CORPUS}
COMMANDS = {p.key: p for p in PROFILES}


def changed(previous, *changes):
    candidate = deepcopy(previous)
    for name, key, status in changes:
        candidate["cells"][name][key] = status
        cell = f"{name}/{key}"
        if status == "accepted":
            candidate["diagnostics"].pop(cell)
        else:
            candidate["diagnostics"][cell] = "test refusal"
    candidate.update(summarize(candidate["scope"], candidate["cells"]))
    return candidate


class Comparison(unittest.TestCase):
    def setUp(self):
        self.record = read_record((ROOT / RECORD).read_bytes())
        # Force a gap in this copy so the tests remain meaningful once fixed.
        self.base = changed(self.record, ("phase4", "project-run-R_infty", "unsupported"))

    def test_new_refusal_with_updated_record(self):
        for status in ("unsupported", "budget", "other_failure"):
            head = changed(self.base, ("phase3", "qlt", status))
            errors = ratchet(self.base, head, head)
            self.assertIn("mismatch count increased", errors)
            self.assertIn("previously passing cell regressed phase3/qlt", errors)

    def test_applicability_precedes_the_outcome(self):
        named = COMMANDS["entry-run-R_infty"]
        self.assertIsNone(named.exclusion(CASES_BY_NAME["narrow7"]))
        self.assertIn("six-bit", named.exclusion(CASES_BY_NAME["word8"]))
        self.assertIn("eight", named.exclusion(CASES_BY_NAME["word9"]))
        self.assertIsNone(COMMANDS["project-run-R_infty"].exclusion(CASES_BY_NAME["phase4"]))
        self.assertIn("grid", COMMANDS["project-run-R_3"].exclusion(CASES_BY_NAME["phase4"]))
        for key in ("qcp", "qcp-wide", "lifetimes"):
            for name in ("basis", "computed", "wrapped", "ctrl", "unused"):
                self.assertIsNone(COMMANDS[key].exclusion(CASES_BY_NAME[name]))
            missing_metric = replace(CASES_BY_NAME["basis"], logical=None, workspace=None)
            self.assertIsNone(COMMANDS[key].exclusion(missing_metric))

    def test_work_and_width_limits_are_distinct(self):
        static = refusal("work_limit", "main.qli:16:5: limit: carrier profile exceeds six physical bits")
        self.assertEqual(static["status"], "capacity")
        self.assertEqual(refusal("work_limit", "analysis budget exhausted")["status"], "budget")
        self.assertEqual(refusal("unsupported", "missing implementation")["status"], "unsupported")
        self.assertEqual(refusal("invalid_ir", "invalid program")["status"], "other_failure")

    def test_diagnostics_cannot_be_dropped(self):
        del self.base["diagnostics"]["phase4/project-run-R_infty"]
        with self.assertRaisesRegex(ValueError, "refusal diagnostic"):
            read_record(json.dumps(self.base))

    def test_offset_is_a_regression(self):
        head = changed(self.base, ("phase4", "project-run-R_infty", "accepted"),
                       ("phase3", "qcp", "unsupported"))
        self.assertEqual(self.base["ceiling"], head["ceiling"])
        self.assertIn("previously passing cell regressed phase3/qcp", ratchet(self.base, head, head))

    def test_improvement_requires_new_ceiling_and_exact_set(self):
        head = changed(self.base, ("phase4", "project-run-R_infty", "accepted"))
        errors = ratchet(self.base, self.base, head)
        self.assertIn("stale mismatch ceiling", errors)
        self.assertIn("stale mismatch set", errors)
        stale = dict(head, ceiling=self.base["ceiling"])
        self.assertIn("stale mismatch ceiling", ratchet(self.base, stale, head))
        with self.assertRaisesRegex(ValueError, "inconsistent matrix ceiling"):
            read_record(json.dumps(stale))
        self.assertEqual(ratchet(self.base, head, head), [])

    def test_lifted_carrier_limit_needs_passing_cells_and_original_oracles(self):
        observed = self.observations()
        with patch.dict(LIMITS["selected"], carrier_bits=8):
            contract = scope(ROOT)
            head, errors = matrix(contract, observed)
            self.assertIn("word8/entry-check-R_3: required support refused", errors)
            self.assertTrue(ratchet(self.base, head, head))
            for p in profiles(CASES_BY_NAME["word8"]):
                if p.route in ("entry", "qlt", "doc"):
                    observed["word8"][p.key] = dict(status="accepted")
            head, errors = matrix(contract, observed)
            self.assertFalse(errors, errors)
            self.assertEqual(ratchet(self.base, head, head), [])
            self.assertTrue(ratchet(head, self.base, self.base))
            for mutation in (
                lambda c: c["fixtures"]["word8"].update(expectation={"00000000": 1}),
                lambda c: c["limits"]["comparison"].update(absolute_tolerance=0.5),
                lambda c: c["limits"]["selected"].update(typed_word_bits=12),
                lambda c: c["limits"]["selected"].update(producer_work=200_000),
            ):
                altered = deepcopy(head)
                mutation(altered["scope"])
                self.assertTrue(ratchet(self.base, altered, altered))

    def test_applicable_cell_cannot_be_excluded_even_if_still_passing(self):
        head = deepcopy(self.base)
        head["scope"]["fixtures"]["word6"]["applicable"]["entry-check-R_3"] = "new exclusion"
        self.assertIn("removed or changed comparison scope for word6", ratchet(self.base, head, head))
        head = deepcopy(self.base)
        head["scope"]["limits"]["selected"]["carrier_bits"] = 8
        self.assertIn("changed comparison scope for limits", ratchet(self.base, head, head))

    def test_old_inputs_and_profiles_cannot_be_weakened(self):
        for mutate in (
            lambda c: c["fixtures"].pop("phase4"),
            lambda c: c["fixtures"]["computed"].update(required=False),
            lambda c: c["fixtures"]["computed"].update(sha256="0" * 64),
            lambda c: c["fixtures"]["basis"].update(profile_entry=ENTRY),
            lambda c: c["fixtures"]["wrapped"].update(logical=None),
            lambda c: c["fixtures"]["phase4"]["applicable"].update({"project-run-R_infty": "unsupported"}),
            lambda c: c["profiles"]["entry-run-R_infty"].update(argv=["qleisli", "check", "."]),
            lambda c: c["profiles"].pop("qcp"),
            lambda c: c["limits"]["selected"].update(carrier_bits=1),
        ):
            head = changed(self.base, ("phase4", "project-run-R_infty", "accepted"))
            mutate(head["scope"])
            self.assertTrue(any("comparison scope" in e for e in ratchet(self.base, head, head)))

    def observations(self):
        """Only for exercising aggregation. Real result parsers are tested separately."""
        rows = {}
        for name, commands in self.base["cells"].items():
            rows[name] = {}
            for key, status in commands.items():
                rows[name][key] = dict(status=status, metrics=dict(work_used=1),
                                      diagnostic=self.base["diagnostics"].get(f"{name}/{key}", ""))
        return rows

    def test_mandatory_support_and_missing_observation(self):
        observed = self.observations()
        self.assertEqual(matrix(self.base["scope"], observed)[1], [])
        for name, key in (("basis", "qcp"), ("wrapped", "lifetimes"), ("computed", "doc"),
                          ("if", "entry-run-R_3"), ("ctrl", "qlt")):
            observed = self.observations()
            observed[name][key] = refusal("work_limit", "test cap")
            head, errors = matrix(self.base["scope"], observed)
            self.assertIn(f"{name}/{key}: required support refused", errors)
            self.assertIn(f"{name}/{key}", head["mismatches"])
        observed = self.observations()
        del observed["ctrl"]["doc"]
        _, errors = matrix(self.base["scope"], observed)
        self.assertIn("ctrl: missing or unexpected command", errors)
        with self.assertRaisesRegex(ValueError, "missing or unexpected cell"):
            summarize(self.base["scope"], observed)

    def test_common_failures_and_skips_do_not_earn_credit(self):
        observed = self.observations()
        for key in observed["phase3"]:
            observed["phase3"][key] = refusal("unsupported", "shared failure")
        observed["phase4"]["hierarchy"] = dict(status="invalid", diagnostic="skipped")
        observed["unused"]["qcp"]["metrics"]["work_used"] += 1
        observed["double-move"]["qlt"] = dict(status="accepted")
        _, errors = matrix(self.base["scope"], observed)
        self.assertIn("phase3: no applicable route succeeded in R_3", errors)
        self.assertIn("phase4/hierarchy: invalid skipped", errors)
        self.assertIn("unreachable ctrl changed qcp metrics", errors)
        self.assertIn("double-move/qlt: expected an ownership refusal", errors)

    def test_book_is_generated_and_history_is_inert(self):
        text = (ROOT / BOOK).read_text(encoding="utf-8")
        self.assertEqual(text, book_with_table(text, self.record))
        first = ROOT / "tests/fixtures/authoring_sessions/command-routes-v035/before.json"
        study = ROOT / "tests/fixtures/authoring_sessions/command-routes-v035/README.md"
        self.assertIn("before.json", study.read_text(encoding="utf-8"))
        record = json.loads(first.read_bytes())
        self.assertEqual(record["manifest"], "Qlirgo.toml")
        self.assertEqual(len(record["refusals"]), 8)
        for item in record["refusals"]:
            self.assertEqual(item["exit"], 1)
            self.assertTrue(item["diagnostic"])
            self.assertEqual(sha256((ROOT / CASES / item["source"]).read_bytes()), item["sha256"])


class MixedTarget(unittest.TestCase):
    def setUp(self):
        self.contract = scope(ROOT, mixed=True)
        self.positive = {p.key for p in profiles(MIXED) if p.domain == WIDE}
        self.rows = {p.key: (dict(status="accepted", distribution={"10": 1.0})
                             if p.key in self.positive else refusal("coefficient_domain", "outside R_3"))
                     for p in profiles(MIXED)}

    def test_predeclared_scope_and_flag_free_commands(self):
        record = read_record((ROOT / RECORD).read_bytes())
        self.assertEqual(record["m3_target"], mixed_target(self.contract))
        self.assertEqual(self.positive, {"project-check-R_infty", "project-entry-R_infty",
                                        "project-run-R_infty", "entry-check-R_infty",
                                        "entry-run-R_infty", "qcp-wide"})
        self.assertNotIn("--ir-profile", json.dumps(record["m3_target"]))
        self.assertEqual(MIXED.probabilities(), {"10": 1.0})
        self.assertIn("distribution([0, 1, 0, 0], 1)", MIXED.qlt())
        head = deepcopy(record)
        del head["m3_target"]
        self.assertTrue(ratchet(record, head, head))
        self.assertFalse(require_mixed("0.3.5"))
        for version in ("0.4.0-alpha.1", "0.4.0", "0.10.0", "1.0.0"):
            self.assertTrue(require_mixed(version))

    def test_no_accepting_peer_is_zero_mismatches_but_fails_the_target(self):
        for key in self.positive:
            self.rows[key] = refusal("unsupported", "finite Raw phase requires an eighth turn")
        tracked, errors = mixed_matrix(self.contract, self.rows, strict=False)
        self.assertEqual(errors, [])
        self.assertEqual(set(tracked["missing"]), self.positive)
        relative = summarize(self.contract, {MIXED.name: tracked["cells"]})
        self.assertEqual(relative["ceiling"], 0)
        _, errors = mixed_matrix(self.contract, self.rows, strict=True)
        self.assertEqual(len(errors), len(self.positive))
        self.rows["entry-run-R_infty"] = dict(status="accepted", distribution={"10": 1.0})
        self.assertEqual(len(mixed_matrix(self.contract, self.rows, strict=True)[1]), 5)

    def test_missing_wrong_and_out_of_domain_results_fail_even_in_tracking(self):
        self.assertEqual(mixed_matrix(self.contract, self.rows, strict=True)[1], [])
        for key, item in (("entry-check-R_infty", None),
                          ("project-run-R_infty", dict(status="accepted", distribution={"00": 1})),
                          ("entry-run-R_infty", dict(status="accepted", distribution={"01": 1})),
                          ("qcp-wide", refusal("unsupported", "unrelated syntax failure")),
                          ("project-run-R_3", dict(status="accepted")),
                          ("qlt", refusal("limit", "budget exhausted"))):
            rows = dict(self.rows)
            if item is None:
                del rows[key]
            else:
                rows[key] = item
            self.assertTrue(mixed_matrix(self.contract, rows, strict=False)[1], key)


def sample_subject(entry=ENTRY):
    return dict(entry=entry, edition="2026", compiler_release="test", coefficient_paradigm=R3,
                **{f"{k}_sha256": "1" * 64 for k in ("instance", "source", "stdlib", "artifact", "native_request")})


def doc_examples(cases):
    return [dict(document="examples.md", entry=ENTRY, id=case.name, line=1 + i * 20,
                 source_id="sha256:" + "a" * 64, verification="passed", execution="passed", comparison="matched",
                 expected=dict(kind="distribution", probabilities=case.probabilities()), observed=case.probabilities())
            for i, case in enumerate(cases)]


def doc_report(cases, examples, diagnostics):
    tool = Path(__file__)
    digest = "sha256:" + sha256(tool.read_bytes())
    summary = dict(selected=len(cases), matched=sum(item["comparison"] == "matched" for item in examples),
                   status="failed" if diagnostics else "passed")
    result = dict(doctest_version=1, checker_sha256=digest, limits=LIMITS["doc"],
                  tool=dict(executable_sha256=digest, profile="finite-v0"),
                  effective_std=dict(std=dict(edition="2026")), examples=examples, summary=summary)
    data = dict(format="qlirgo.result", version=2, command="doc-test", outcome="error" if diagnostics else "ok",
                result=result, diagnostics=diagnostics)
    return doctests(cases, tool, digest[7:], int(bool(diagnostics)), data)


class Observations(unittest.TestCase):
    def test_bad_action_lost_phase_missing_branch_and_destroyed_control(self):
        for name, outcomes in (
            ("basis", dict.fromkeys(("0000", "1010", "0101", "1111"), 0.25)),
            ("computed", {"0": 1.0}), ("wrapped", {"0": 1.0}),
            ("if", {"00": 1.0}), ("ctrl", {"000": 0.5, "101": 0.5}),
            ("ctrl", {"000": 0.5, "110": 0.5}), ("plain", {"0": math.nan}),
            ("plain", {"0": 0.5, "1": float("inf")}), ("computed", {"1": True}),
        ):
            with self.assertRaises(ValueError, msg=name):
                verify_probabilities(CASES_BY_NAME[name], outcomes)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            distribution(dict(distribution=[dict(bits=[True], probability=0.5)] * 2))
        result = dict(measured_bits=1, residual_bits=0, branches=[[[0, 0]], [[0, 1]]])
        verify_probabilities(CASES_BY_NAME["phase4"], distribution(result))
        result["branches"].reverse()
        with self.assertRaisesRegex(ValueError, "wrong probability"):
            verify_probabilities(CASES_BY_NAME["phase4"], distribution(result))

    def test_qlt_compares_every_weight_in_basis_order(self):
        case = CASES_BY_NAME["basis"]
        weights = ["0"] * 16
        for ordinal in (0, 7, 10, 13):
            weights[ordinal] = "0.25"
        simulation = LIMITS["qlt"] | dict(probability_order="basis_ordinal", evaluator="qleisli::sim::run_closed")
        row = dict(entry=ENTRY, test="checked", assertion=1, file="tests/test.qlt", profile=QLT,
                   assurance="numerical_observation", simulation=simulation, subject=sample_subject(),
                   outcome="passed", simulation_steps_reserved=1_000_000, probabilities=weights,
                   difference=None, case_id="0" * 64, reference_sha256="1" * 64)
        result = dict(passed=1, cases=[row], simulation_step_limit=10_000_000)
        data = dict(draft_version=1, tool="qlt", outcome="ok", result=result)
        self.assertEqual(qlt(case, COMMANDS["qlt"], 0, data)["distribution"], case.probabilities())
        weights[7], weights[14] = weights[14], weights[7]
        with self.assertRaisesRegex(ValueError, "wrong probability"):
            qlt(case, COMMANDS["qlt"], 0, data)
        result["cases"] = []
        with self.assertRaises(ValueError):
            qlt(case, COMMANDS["qlt"], 0, data)

    def test_checked_qcp_schedule_and_bound_subject_required(self):
        case = CASES_BY_NAME["computed"]
        result = dict(deepcopy(case.logical), profile=FINITE, assurance="structural_measurement",
                      logical_width=1, subject=sample_subject(case.profile_entry), work_used=11,
                      work_limit=8192, target_t_count=None)
        data = dict(draft_version=1, tool="qcp", outcome="ok", result=result)
        self.assertEqual(qcp(case, COMMANDS["qcp"], 0, data)["status"], "accepted")
        for key, value in (("logical_actions", 1), ("dependency_depth", 1), ("peak_workspace", 0),
                           ("lifetimes", []), ("work_used", 8193), ("profile", "hierarchy-logical-v1"),
                           ("subject", sample_subject()), ("subject", dict(sample_subject(case.profile_entry),
                                                                        native_request_sha256=None))):
            with self.assertRaises(ValueError, msg=key):
                qcp(case, COMMANDS["qcp"], 0, dict(data, result=dict(result, **{key: value})))

    def test_named_check_cannot_claim_weaker_scope(self):
        result = dict(coefficient_paradigm=R3, entry=ENTRY, ir_profile="raw",
                      execution_authority="checked-produced-ir", native_check_scope="selected-specialization",
                      source_check_scope="all-supplied-module-declarations",
                      verification=dict(scope="native-validity", request_origin="none",
                                        source_meaning_verified=False, source_steps_checked=True))
        data = dict(format="qleisli.result", version=1, command="check", outcome="ok",
                    diagnostics=[], result=result)
        with self.assertRaisesRegex(ValueError, "scope"):
            cli(CASES_BY_NAME["if"], COMMANDS["entry-check-R_3"], 0, data, Path("kernel"))

    def test_documentation_runner_cannot_skip_or_misreport(self):
        cases = [CASES_BY_NAME["if"]]
        examples = doc_examples(cases)
        examples[0]["observed"] = {"00": 1.0}
        self.assertEqual(doc_report(cases, examples, [])["if"]["status"], "invalid")
        with self.assertRaises(ValueError):
            doc_report(cases, [], [])

    def test_documentation_mismatch_is_local_to_the_failed_example(self):
        cases = [CASES_BY_NAME[name] for name in ("computed", "if", "word8", "wrapped")]
        examples = doc_examples(cases)
        examples[0].update(comparison="mismatched", observed={"0": 1.0})
        examples[2].update(verification="failed", execution="not_run", comparison="not_run", observed=None)
        examples[3].update(comparison="mismatched", observed={"0": 1.0})
        mismatch = dict(id="doc_test_mismatch", primary=dict(path="examples.md", line=1),
                        message='Example "computed": Expected 1. Observed 0.')
        limit = dict(id="doc_test_compile", primary=dict(path="examples.md", line=41),
                     message='Example "word8": main.qli:16:5: limit: carrier profile exceeds six physical bits')
        wrapped = dict(id="doc_test_mismatch", primary=dict(path="examples.md", line=61),
                       message='Example "wrapped": Missing phase.')
        invalid = dict(status="invalid", diagnostic="Expected 1. Observed 0.")
        self.assertEqual(doc_report(cases[:1], examples[:1], [mismatch]), {"computed": invalid})
        rows = doc_report(cases, examples, [mismatch, limit, wrapped])
        self.assertEqual(rows["computed"], invalid)
        self.assertEqual(rows["if"]["status"], "accepted")
        self.assertEqual(rows["word8"]["status"], "capacity")
        self.assertEqual(rows["wrapped"], dict(status="invalid", diagnostic="Missing phase."))
        for name, diagnostics in (
                ("reordered", [wrapped, limit, mismatch]),
                ("duplicate", [mismatch, limit, mismatch]),
                ("trailing", [mismatch, limit, wrapped, wrapped]),
                ("missing", [mismatch, limit]),
                ("foreign", [dict(mismatch, message='Example "if": Wrong result.'), limit, wrapped])):
            with self.subTest(name=name), self.assertRaises(ValueError):
                doc_report(cases, examples, diagnostics)

    def test_documentation_failure_stage_binds_the_diagnostic(self):
        cases = [CASES_BY_NAME["if"]]
        examples = doc_examples(cases)
        for stage, code, expected in (
                (("failed", "not_run", "not_run"), "doc_test_limit", "budget"),
                (("failed", "not_run", "not_run"), "doc_test_native", "invalid"),
                (("passed", "failed", "not_run"), "doc_test_execution", "invalid"),
                (("passed", "passed", "uncertain"), "doc_test_uncertain", "invalid")):
            examples[0].update(verification=stage[0], execution=stage[1], comparison=stage[2],
                               observed=None if stage[1] != "passed" else {"00": 0.5, "11": 0.5})
            item = dict(id=code, primary=dict(path="examples.md", line=1), message='Example "if": refusal')
            self.assertEqual(doc_report(cases, examples, [item])["if"]["status"], expected)
            with self.assertRaises(ValueError):
                doc_report(cases, examples, [dict(item, id="doc_test_mismatch")])


if __name__ == "__main__":
    unittest.main()
