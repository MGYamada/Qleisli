"""Invoke the real command routes, validate their evidence and compare observables.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_pr_size import unique_object
from route_corpus import (
    CASES, COHERENT, CORPUS, ENTRY, FINITE, INSTRUMENT, LIFETIMES, LIMITS, LOGICAL, MIXED, QLT, RAW, TYPED, WORKSPACE,
    profiles, sha256,
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fields(value, expected):
    """Keep JSON booleans, numeric fields, missing keys and null distinct."""
    require(type(value) is dict, "expected a JSON object")
    for key, required in expected.items():
        if key not in value or json.dumps(value[key], sort_keys=True) != json.dumps(required, sort_keys=True):
            raise ValueError(f"expected {key}={required!r}, received {value.get(key)!r}")


def refusal(code, message):
    require(type(message) is str and message.strip(), "missing diagnostic")
    if code in {"limit", "work_limit"}:
        # The analysis commands wrap static type-width refusals in work_limit
        # as well. No dynamic work exhaustion is implied by a width check.
        fixed = ("carrier profile exceeds six physical bits", "selected ordinary words exceed eight bits")
        status = "capacity" if any(reason in message for reason in fixed) else "budget"
    elif code in {"coefficient_domain", "unsupported"}:
        status = "unsupported"
    elif code == "ownership" or code == "source_error" and "ownership:" in message:
        status = "ownership"
    else:
        status = "other_failure"
    return dict(status=status, code=code, diagnostic=message)


def verify_probabilities(case, values):
    expected = case.probabilities()
    require(expected and type(values) is dict and values, "missing or empty distribution")
    width = len(next(iter(expected)))
    for key, p in values.items():
        require(re.fullmatch(f"[01]{{{width}}}", key) and type(p) in (int, float)
                and math.isfinite(p) and 0 <= p <= 1 + LIMITS["comparison"]["absolute_tolerance"],
                f"invalid outcome {key!r} with weight {p!r}")
    tolerance = LIMITS["comparison"]["absolute_tolerance"]
    require(abs(math.fsum(values.values()) - 1) <= tolerance, "distribution is not normalized")
    for key in values.keys() | expected.keys():
        require(abs(values.get(key, 0) - expected.get(key, 0)) <= tolerance,
                f"wrong probability for {key}, expected {expected.get(key, 0)}, received {values.get(key, 0)}")
    return dict(status="accepted", distribution={bits: p for bits, p in values.items() if p})


def distribution(result):
    values = {}
    if "distribution" in result:
        require("branches" not in result, "unexpected second distribution")
        for row in result["distribution"]:
            bits = row["bits"]
            require(type(bits) is list and all(type(b) is bool for b in bits), "invalid bits")
            key = "".join("1" if b else "0" for b in bits)
            require(key not in values, "duplicate measurement key")
            values[key] = row["probability"]
    else:
        fields(result, {"measured_bits": 1, "residual_bits": 0})
        require(len(result["branches"]) == 2, "incomplete instrument")
        for bit, branch in enumerate(result["branches"]):
            ((real, imag),) = branch
            require(type(real) in (float, int) and type(imag) in (float, int), "invalid amplitude")
            values[str(bit)] = real ** 2 + imag ** 2
    return values


def cli(case, profile, code, data, kernel):
    fields(data, dict(format="qleisli.result", version=1, command=profile.command,
                      outcome="error" if code else "ok"))
    result = data["result"]
    if code:
        require(result is None, "refusal also reported success")
        item, = data["diagnostics"]
        where = item["primary"]
        location = f"{where['path']}:{where['line']}:{where['column']}: " if where else ""
        return refusal(item["code"], location + item["message"])
    fields(data, {"diagnostics": []})
    fields(result, dict(coefficient_paradigm=profile.domain))
    if profile.route == "entry":
        expected = case.verification
        fields(result, dict(entry=ENTRY, execution_authority="checked-produced-ir",
                            source_check_scope="all-supplied-module-declarations",
                            native_check_scope="selected-specialization"))
        if case != MIXED:
            fields(result, dict(ir_profile="hierarchy" if expected == INSTRUMENT else "raw"))
        fields(result["verification"], dict(scope=expected, source_meaning_verified=False,
                                            request_origin="none" if expected == RAW else "producer"))
        runtime = expected in (COHERENT, WORKSPACE)
        if expected != INSTRUMENT:
            fields(result["verification"], dict(source_steps_checked=expected == RAW or runtime))
        if runtime:
            fields(result, dict(source_body_scope=expected, runtime_result_checked=True))
        if profile.command == "check" or expected == TYPED or runtime:
            fields(result, dict(request_checked=expected != RAW, checker_path=str(kernel),
                                ordinary_result_checked=expected == TYPED, source_preservation_verified=False))
        if profile.command == "check":
            fields(result, dict(status="checked"))
    elif profile.command == "check":
        fields(result, dict(checker_paths=[str(kernel)], source_preservation_verified=False,
                            source_scope="project", concrete_scope=ENTRY if "--entry-only" in profile.flags else "project"))
        nominal = case.feature == "affine"
        # Project checking requests a source-body context for an inline
        # arm or explicit workspace. A named selection requests it for all four.
        runtime = case.name in ("qif-block", "clean")
        fields(result["entry"], dict(present=True, ordinary_result_checked=nominal,
                                     request_checked=nominal or runtime, runtime_result_checked=runtime))
        if runtime:
            fields(result["entry"], dict(source_body_scope=case.verification))
        fields(result["native_decisions"], dict(complete=True))
        require(result["native_decisions"]["count"] > 0 and result["concrete_ir_roots"]["local"] > 0,
                "project check has no native entry decision")
        if runtime or case.name in ("computed", "wrapped", "ctrl", "affine"):
            require(result["native_decisions"]["requests_checked"] > 0,
                    "project check lost all native requests")
    if profile.command == "run":
        require(("branches" in result) == (profile.route == "entry" and case.verification == INSTRUMENT),
                "unexpected execution representation")
        return verify_probabilities(case, distribution(result))
    return dict(status="accepted")


def digest(value):
    return type(value) is str and re.fullmatch("[0-9a-f]{64}", value)


def subject(data, entry, domain):
    fields(data, dict(edition="2026", coefficient_paradigm=domain, entry=entry))
    require(type(data["compiler_release"]) is str and data["compiler_release"], "missing compiler release")
    for name in ("instance", "source", "stdlib", "artifact", "native_request"):
        require(digest(data[name + "_sha256"]), f"missing {name} identity")


def qlt(case, profile, code, data):
    fields(data, dict(draft_version=1, tool="qlt"))
    result = data["result"]
    if code and data["outcome"] == "error":
        return refusal(result["code"], result["message"])
    fields(data, dict(outcome="failed" if code else "ok"))
    fields(result, dict(passed=0 if code else 1, simulation_step_limit=LIMITS["qlt_suite"]["steps"]))
    test, = result["cases"]
    fields(test, dict(entry=ENTRY, test="checked", file="tests/test.qlt", assertion=1,
                      profile=QLT, assurance="numerical_observation"))
    fields(test["simulation"], LIMITS["qlt"] | dict(probability_order="basis_ordinal",
                                                     evaluator="qleisli::sim::run_closed"))
    if code:
        require(test["outcome"] != "mismatch", f"QLT mismatch {test['difference']}")
        return refusal(test["outcome"], test["message"])
    fields(test, dict(outcome="passed", difference=None,
                      simulation_steps_reserved=LIMITS["qlt"]["max_execution_steps"]))
    subject(test["subject"], ENTRY, profile.domain)
    require(digest(test["case_id"]) and digest(test["reference_sha256"]), "missing QLT test identity")
    width = len(case.outcomes[0])
    weights = test["probabilities"]
    require(len(weights) == 1 << width and all(type(n) is str for n in weights), "incomplete QLT vector")
    values = {f"{i:0{width}b}"[::-1]: float(weight) for i, weight in enumerate(weights)}
    return verify_probabilities(case, values) | dict(subject=test["subject"])


def qcp(case, profile, code, data):
    fields(data, dict(draft_version=1, tool="qcp", outcome="error" if code else "ok"))
    result = data["result"]
    if code:
        return refusal(result["code"], result["message"])
    metric = case.workspace if profile.key == "lifetimes" else case.logical
    require(metric, "received an undefined metric")
    name = LIFETIMES if profile.key == "lifetimes" else FINITE if "data_width" in metric else LOGICAL
    fields(result, dict(assurance="structural_measurement", profile=name, work_limit=LIMITS["qcp"]["work"]))
    fields(result, metric)
    if name == FINITE:
        fields(result, dict(logical_width=metric["data_width"]))
    if name != LIFETIMES:
        fields(result, dict(target_t_count=None))
    require(type(result["work_used"]) is int and 0 < result["work_used"] <= result["work_limit"],
            "invalid analysis work")
    subject(result["subject"], case.profile_entry, profile.domain)
    return dict(status="accepted", subject=result["subject"],
                metrics={k: v for k, v in result.items() if k != "subject"})


def invoke(command, cwd, kernel):
    proc = subprocess.run(command, cwd=cwd, env=dict(os.environ, QLEISLI_KERNEL=str(kernel)),
                          capture_output=True, timeout=180)
    require(proc.returncode in (0, 1) and not proc.stderr,
            f"unexpected exit {proc.returncode} or stderr {proc.stderr[:300]!r}")
    return proc.returncode, json.loads(proc.stdout, object_pairs_hook=unique_object)


# qlirgo emits one diagnostic for each failed example in document order.
# A wrong or uncertain answer must fail the comparison on that example,
# even when a neighboring example has an expected compile-time refusal.
DOC_FAILURES = {
    ("failed", "not_run", "not_run"): {"doc_test_compile", "doc_test_limit", "doc_test_native", "doc_test_input"},
    ("passed", "failed", "not_run"): {"doc_test_execution"},
    ("passed", "passed", "mismatched"): {"doc_test_mismatch"},
    ("passed", "passed", "uncertain"): {"doc_test_uncertain"},
}


def doc_failure(example, stage, item):
    require(item and item["id"] in DOC_FAILURES.get(stage, ()), f"unexpected doc diagnostic {item}")
    fields(item["primary"], dict(path=example["document"], line=example["line"]))
    prefix = f'Example "{example["id"]}": '
    require(item["message"].startswith(prefix), "diagnostic belongs to a different example")
    message = item["message"][len(prefix):]
    require(message.strip(), "empty doc diagnostic")
    if example["execution"] != "passed":
        fields(example, dict(observed=None))
    if item["id"] == "doc_test_limit":
        return refusal("limit", message)
    if item["id"] == "doc_test_compile":
        match = re.search(r"\b(unsupported|coefficient_domain|limit|ownership): ", message)
        return refusal(match[1] if match else item["id"], message)
    return dict(status="invalid", diagnostic=message)


def doctests(cases, doc, kernel_hash, code, data):
    """One native checker capture. No skipped, extra, mismatched or unverified example may pass."""
    fields(data, dict(format="qlirgo.result", version=2, command="doc-test", outcome="error" if code else "ok"))
    result = data["result"]
    fields(result, dict(doctest_version=1, checker_sha256="sha256:" + kernel_hash, limits=LIMITS["doc"]))
    fields(result["tool"], dict(executable_sha256="sha256:" + sha256(doc.read_bytes()), profile="finite-v0"))
    fields(result["effective_std"]["std"], dict(edition="2026"))
    rows, errors = {}, iter(data["diagnostics"])
    matched = sum(item["comparison"] == "matched" for item in result["examples"])
    fields(result["summary"], dict(selected=len(cases), matched=matched, status="failed" if code else "passed"))
    require((matched != len(cases)) == bool(code), "inconsistent doc test exit")
    for case, example in zip(cases, result["examples"], strict=True):
        fields(example, dict(document="examples.md", entry=ENTRY, id=case.name,
                             expected=dict(kind="distribution", probabilities=case.probabilities() or {"0": 1.0})))
        require(re.fullmatch("sha256:[0-9a-f]{64}", example["source_id"]), "missing example source identity")
        stage = example["verification"], example["execution"], example["comparison"]
        if stage == ("passed", "passed", "matched"):
            try:
                rows[case.name] = verify_probabilities(case, example["observed"])
            except ValueError as error:
                rows[case.name] = dict(status="invalid", diagnostic=str(error))
        else:
            rows[case.name] = doc_failure(example, stage, next(errors, None))
    require(len(rows) == len(cases) and next(errors, None) is None, "inconsistent doc test count")
    return rows


def run(root, compiler, doc, kernel, cases=CORPUS):
    """All source bytes are shared. Only the QLT and Markdown envelopes are generated."""
    results = {}
    manifest = (root / CASES / "Qlirgo.toml").read_bytes()
    caught = (OSError, ValueError, KeyError, IndexError, TypeError, ArithmeticError, subprocess.SubprocessError)
    with tempfile.TemporaryDirectory(prefix="qleisli-routes-") as work:
        base = Path(work)
        text = []
        for case in cases:
            source = (root / case.source()).read_bytes()
            directory = base / case.name
            (directory / "tests").mkdir(parents=True)
            (directory / "main.qli").write_bytes(source)
            (directory / "Qlirgo.toml").write_bytes(manifest)
            (directory / "tests/test.qlt").write_bytes(case.qlt().encode())
            text.append(case.markdown(source.decode()))
            results[case.name] = {}
            for p in profiles(case):
                if p.route == "doc":
                    continue
                try:
                    code, data = invoke([compiler, *p.args(case)], directory, kernel)
                    result = (qlt(case, p, code, data) if p.route == "qlt"
                              else qcp(case, p, code, data) if p.route == "qcp"
                              else cli(case, p, code, data, kernel))
                except caught as error:
                    result = dict(status="invalid", diagnostic=str(error))
                results[case.name][p.key] = result
            require((directory / "main.qli").read_bytes() == source
                    and (directory / "Qlirgo.toml").read_bytes() == manifest
                    and (directory / "tests/test.qlt").read_bytes() == case.qlt().encode(),
                    f"{case.name}: command changed its inputs")
        examples = "".join(text).encode()
        (base / "examples.md").write_bytes(examples)
        doc_profile, = (p for p in profiles(cases[0]) if p.route == "doc")
        try:
            code, data = invoke([doc, *doc_profile.args(None)], base, kernel)
            require((base / "examples.md").read_bytes() == examples, "doc command changed its input")
            rows = doctests(cases, doc, sha256(kernel.read_bytes()), code, data)
        except caught as error:
            rows = {c.name: dict(status="invalid", diagnostic=str(error)) for c in cases}
        for name, row in rows.items():
            results[name]["doc"] = row
    return results
