"""Ordinary CLI controls and negative challenges for the candidate study."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
import time

import compare
import records
from records import ROOT, require, worker
import survey

SPECIAL = Path("tests/fixtures/authoring_sessions/analysis-v033/first-source")
HISTORY = Path("tests/fixtures/authoring_sessions/analysis-v035/high-effort/positive-live-1.json")
UNSUPPORTED = ("control", "eighth", "turn")
SUBSTITUTIONS = ("claim", "specialization", "artifact", "historical")


def run(binary, args, out, timings, code=0):
    start = time.monotonic()
    with out.open("xb") as output:
        call = subprocess.run([binary, "debug", *args, "--format=json"],
                              stdin=subprocess.DEVNULL, stdout=output, check=False)
    timings[out.name] = dict(elapsed_ms=int((time.monotonic()-start)*1000),
                             exit_code=call.returncode, sha256=worker.checksum(out))
    data = records.read(out)
    require(call.returncode == code and data["tool"] == "qdb" and "api" not in data["result"],
            f"unexpected CLI outcome for {out.name}")
    return data["result"]


def ordinary(binary, inputs, reports, timings):
    for case in compare.ALL_CASES:
        result = run(binary, compare.subject(inputs, case), reports/f"{case}-bound.json", timings)
        require(result["status"] == "inconclusive" and "evidence" not in result, "unexpected proof")
    for case in UNSUPPORTED:
        result = run(binary, [str(survey.SOURCE), f"--entry=main::{case}", "--claim=I"],
                     reports/f"{case}-bound.json", timings, code=1)
        require(result["code"] == "unsupported", f"{case}: expected unsupported entry")
    result = run(binary, [*compare.subject(inputs, "hh"), "--expect-obligation="+"0"*64],
                 reports/"mismatch.json", timings, code=1)
    require(result["code"] == "stale_subject", "changed control binding was accepted")


def baselines(inputs, reports):
    controls = compare.load_controls(inputs, reports, compare.ALL_CASES)
    for case, control in controls.items():
        bound = records.read(reports/f"{case}-bound.json")["result"]
        require(bound["status"] == "inconclusive" and "api" not in bound and "evidence" not in bound,
                f"unexpected proof in {case} control")
        records.same(bound, control, ("obligation", "obligation_sha256"))
    for case, count, distinct in (("four", 4, 3), ("positive", 768, 9)):
        result = records.report(reports/f"{case}-enumerate.json", "enumerate")
        stats = result["stats"]
        require(result["status"] == "proved" and stats["applications"] == count
                and stats["lemmas"] == distinct and stats["reuse"] == count-distinct,
                f"{case}: missing checked cuts, local proofs or reuse")
    require(controls["hh"]["status"] == "proved", "H² control failed")
    return controls


def reject_substitutions(binary, inputs, reports, timings):
    qptl = f"--qptl={ROOT/'qptl'}"
    flip = [str(SPECIAL), "--entry=main::flip", "--claim=I"]
    for n in (2, 4):
        result = run(binary, [*flip, f"--nat=n={n}", qptl, "--method=direct"],
                     reports/f"flip-{n}.json", timings)
        require(result["status"] == "proved" and result["obligation"]["matrix_product"] == ["X"]*n,
                f"missing valid specialization n={n}")
    for label, subject, other in (
        ("claim", [str(compare.SOURCE), "--entry=main::hh", "--claim=Z"], reports/"hh-direct.json"),
        ("specialization", [*flip, "--nat=n=4"], reports/"flip-2.json"),
        ("artifact", compare.subject(inputs, "four"), reports/"hh-direct.json"),
        ("historical", compare.subject(inputs, "positive"), HISTORY),
    ):
        rejected = run(binary, [*subject, qptl, f"--replay={other}"], reports/f"reject-{label}.json",
                       timings, code=1)
        require(rejected.get("reason") == "stale_trace" and "evidence" not in rejected,
                f"did not reject {label} before proof")


def false_lemma(reports):
    # Extend the positive proposal with precisely the missing application.
    # Its sites all match and the additional local equality is false.
    negative = records.report(reports/"negative-direct.json", "direct")
    false = records.report(reports/"positive-enumerate.json", "enumerate")["evidence"]["proposal"]
    core = false["lemmas"][0]["rhs"]
    lhs = ["IH", *core, "IH"]
    require(worker.matrix(lhs) != worker.matrix(core), "mutant must change the phase")
    false["lemmas"].append(dict(lhs=lhs, rhs=core))
    source = worker.render(negative["obligation"], false, dict(work=0))
    return source, dict(reason="proof_failed", lean_sha256=worker.digest(source),
                        obligation_sha256=negative["obligation_sha256"])


def check_challenges(inputs, reports, mutations):
    require(mutations == dict(invalid_cut="rejected", wrong_site="rejected", false_lemma=false_lemma(reports)[1]),
            "missing or changed mutation checks")
    for case in UNSUPPORTED:
        rejected = records.read(reports/f"{case}-bound.json")["result"]
        require(rejected["code"] == "unsupported" and "api" not in rejected, "unsupported control changed")
    require(records.read(reports/"mismatch.json")["result"]["code"] == "stale_subject",
            "stale input accepted")
    instances = set()
    for case in ("flip-2", "flip-4"):
        result = records.report(reports/f"{case}.json", "direct")
        require(records.reconstruct(case, result, inputs), "missing proof of the other specialization")
        instances.add(result["obligation"]["subject"]["instance_sha256"])
    require(len(instances) == 2, "static instances collapsed")
    for label in SUBSTITUTIONS:
        rejected = records.read(reports/f"reject-{label}.json")["result"]
        require(rejected["status"] == "inconclusive" and rejected["reason"] == "stale_trace"
                and "evidence" not in rejected and "api" not in rejected, "trace substitution accepted")


def mutation_checks(reports, lean, path):
    short = records.report(reports/"four-enumerate.json", "enumerate")
    plan = short["evidence"]["proposal"]
    wrong = deepcopy(plan)
    # HH C HH = C is valid, but the requested cut uses HZ on both sides.
    lemma = wrong["lemmas"][0]
    lemma["lhs"][0] = lemma["lhs"][-1] = "HH"
    require(worker.matrix(lemma["lhs"]) == worker.matrix(lemma["rhs"]), "invalid test lemma")
    result = {}
    for reason, mutant in (("invalid_cut", dict(plan, start=100)), ("wrong_site", wrong)):
        try:
            worker.render(short["obligation"], mutant, dict(work=0))
        except worker.Refusal as failure:
            require(str(failure) == reason, "unexpected cut rejection")
            result[reason] = "rejected"
        else:
            raise ValueError(f"accepted {reason}")
    source, evidence = false_lemma(reports)
    with tempfile.TemporaryDirectory() as work:
        try:
            worker.verify(lean, path, source, Path(work))
        except worker.Refusal as failure:
            require(str(failure) == "proof_failed", "expected a rejected proof, not an exhausted tactic")
            result["false_lemma"] = evidence
        else:
            raise ValueError("accepted false local equality")
    return result
