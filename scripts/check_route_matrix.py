#!/usr/bin/env python3
"""Compare real Qleisli commands with shared observables and a versioned support baseline.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from collections import Counter
import difflib
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

from check_pr_size import exact_commit, git, unique_object
from route_commands import require, run, verify_probabilities
from route_corpus import BOOK, CORPUS, ENTRY, FINITE, MIXED, RECORD, ROOT, WIDE, profiles, scope, sha256

OUTCOMES = frozenset(("accepted", "unsupported", "budget", "capacity", "ownership"))


def summarize(contract, cells):
    """Count refusals once per applicable cell with a comparable acceptance.

    A profile need not return the same metric as another to require the same
    source construct. The profile-specific oracles have already run.
    """
    counts = {row["feature"]: 0 for row in contract["fixtures"].values()}
    mismatches = []
    by_profile = Counter({key: 0 for key in contract["profiles"]})
    by_route = Counter({p["route"]: 0 for p in contract["profiles"].values()})
    by_stage = Counter({p["stage"]: 0 for p in contract["profiles"].values()})
    for name, row in contract["fixtures"].items():
        statuses = cells[name]
        require(set(statuses) == set(row["applicable"]), f"{name}: missing or unexpected cell")
        if row["expectation"] == "ownership":
            continue
        applicable = {p for p, reason in row["applicable"].items() if reason is True}
        domains = {p: contract["profiles"][p]["domain"] for p in applicable}
        passing = {domains[p] for p in applicable if statuses[p] == "accepted"}
        for p in applicable:
            if statuses[p] not in ("accepted", "invalid") and domains[p] in passing:
                counts[row["feature"]] += 1
                by_profile[p] += 1
                by_route[contract["profiles"][p]["route"]] += 1
                by_stage[contract["profiles"][p]["stage"]] += 1
                mismatches.append(f"{name}/{p}")
    return dict(ceiling=len(mismatches), mismatches=sorted(mismatches),
                per_feature=counts, per_profile=dict(by_profile), per_route=dict(by_route),
                per_stage=dict(by_stage))


def expected_refusal(case, p, observation):
    status, diagnostic = observation["status"], observation.get("diagnostic", "")
    if not case.outcomes:
        require(status == "ownership", "expected an ownership refusal")
        position = "main:261..262:" if p.route in ("qlt", "qcp") else "main.qli:9:13:"
        require(diagnostic.startswith(position) and "use of moved classical value `t`" in diagnostic,
                "ownership diagnostic lost its original location")
        if p.route in ("qlt", "qcp"):
            require("main:258..259: classical value moved here" in diagnostic,
                    "analysis diagnostic lost the first move")
        return
    if p.route == "qcp" and case.profile_entry == ENTRY and status == "unsupported":
        require("unitary" in diagnostic, "expected the unitary metric restriction")
        return
    if case.word in (8, 9):
        require(status == "capacity" and f"main.qli:{case.word + 8}:5:" in diagnostic
                and f"runtime `if` returns Q<Bits<{case.word}>>" in diagnostic
                and ("six physical bits" if case.word == 8 else "exceed eight bits") in diagnostic
                and "<source>:0..0" not in diagnostic, "missing or misplaced typed width refusal")
        return
    require(case.name == "phase4" and status == "unsupported"
            and ("eighth" in diagnostic or "coefficient" in diagnostic),
            "expected the exact coefficient or Raw phase restriction")


def matrix(contract, observations):
    errors, cells, diagnostics = [], {}, {}
    if set(observations) != set(contract["fixtures"]):
        errors.append("missing or unexpected fixture")
    for case in CORPUS:
        name = case.name
        row = observations.get(name, {})
        cells[name] = {}
        if set(row) != set(contract["fixtures"][name]["applicable"]):
            errors.append(f"{name}: missing or unexpected command")
        for p in profiles(case):
            key = f"{name}/{p.key}"
            item = row.get(p.key, dict(status="invalid", diagnostic="missing command"))
            status = cells[name][p.key] = item["status"]
            if status != "accepted":
                diagnostics[key] = item.get("diagnostic", "")
            try:
                require(status in OUTCOMES,
                        f"{status} {item.get('diagnostic', '')}")
                if not case.outcomes or p.exclusion(case):
                    expected_refusal(case, p, item)
                elif status != "accepted":
                    require(not contract["fixtures"][name]["required"], "required support refused")
                    require(status != "ownership", "valid source rejected")
                    require(status != "capacity", "fixed width refused inside declared capacity")
            except ValueError as error:
                errors.append(f"{key}: {error}")
        if case.outcomes:
            eligible = [p for p in profiles(case) if not p.exclusion(case)]
            for domain in sorted({p.domain for p in eligible}):
                if not any(cells[name][p.key] == "accepted" for p in eligible if p.domain == domain):
                    errors.append(f"{name}: no applicable route succeeded in {domain}")
            subjects = [item["subject"] for item in row.values() if "subject" in item]
            for field in ("source_sha256", "stdlib_sha256", "compiler_release"):
                if len({subject[field] for subject in subjects}) > 1:
                    errors.append(f"{name}: analyses disagree on {field}")
            if (row.get("qcp", {}).get("metrics", {}).get("profile") == FINITE
                    and row["qcp"].get("subject") != row.get("lifetimes", {}).get("subject")):
                errors.append(f"{name}: logical and lifetime checks selected different finite subjects")
    # An added declaration necessarily changes the source digest. Everything
    # measured by the two profilers must remain identical.
    for key in ("qcp", "qcp-wide", "lifetimes"):
        metrics = [observations.get(name, {}).get(key, {}).get("metrics") for name in ("plain", "unused")]
        if not metrics[0] or metrics[0] != metrics[1]:
            errors.append(f"unreachable ctrl changed {key} metrics")
    record = dict(version=1, scope=contract, cells=cells, diagnostics=diagnostics,
                  **summarize(contract, cells), m3_target=mixed_target(scope(ROOT, mixed=True)))
    return record, errors


def require_mixed(version):
    # Apply to prereleases too, starting with 0.4.0-alpha.
    return tuple(map(int, version.split(".")[:2])) >= (0, 4)


def mixed_target(contract):
    """The M3 row is a requirement, never a fabricated observation."""
    return dict(name=MIXED.name, fixture=contract["fixtures"][MIXED.name],
                profiles={key: dict(argv=p["argv"], expected=(
                    "accepted" if p["domain"] == WIDE else "coefficient_domain"))
                          for key, p in contract["profiles"].items()})


def mixed_matrix(contract, observations, *, strict):
    """Compare the M3 target with its own oracle, even with no accepting peer."""
    expected = contract["fixtures"][MIXED.name]
    targets = {k: v["expected"] for k, v in mixed_target(contract)["profiles"].items()}
    errors, cells, met = [], {}, set()
    if set(observations) != set(targets):
        errors.append(f"{MIXED.name}: missing or unexpected command")
    for key, target in targets.items():
        item = observations.get(key, {})
        status = cells[key] = item.get("status", "invalid")
        label = f"{MIXED.name}/{key}"
        profile = contract["profiles"][key]
        require((expected["applicable"][key] is True) == (target == "accepted"),
                f"{label}: unexpected applicability")
        if status == "accepted":
            # The real command adapters already check the full result or metric.
            if target != "accepted":
                errors.append(f"{label}: sixteenth turn accepted in R_3")
            elif profile["stage"] == "execution":
                try:
                    verify_probabilities(MIXED, item.get("distribution"))
                    met.add(key)
                except ValueError as error:
                    errors.append(f"{label}: {error}")
            else:
                met.add(key)
            continue
        message = item.get("diagnostic", "")
        if status != "unsupported" or not message:
            errors.append(f"{label}: {status} {message}")
            continue
        if target == "coefficient_domain" and item.get("code") == target:
            met.add(key)
            continue
        # Only documented legacy phase/table restrictions can be tracked as
        # pending on 0.3.x. All other errors (including bad input) fail CI.
        if not any(s in message.lower() for s in ("eighth", "coefficient", "basis table")):
            errors.append(f"{label}: unexpected refusal {message}")
        if strict:
            errors.append(f"{label}: expected {target}, got {status}: {message}")
    missing = sorted(targets.keys() - met)
    return dict(scope=contract, targets=targets, cells=cells, missing=missing,
                strict=strict, observations=observations), errors


def diff(before, after, label):
    def lines(value):
        return json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False).splitlines()
    return "\n".join(difflib.unified_diff(lines(before), lines(after), label + " (base)",
                                           label + " (current)", lineterm="", n=2))


def retained_scope(previous, actual):
    """Allow a prior exclusion to become a tested success, never the reverse."""
    old, new = previous["scope"], actual["scope"]
    errors, widths = [], set()
    for key in ("fixtures", "profiles"):
        for name, row in old[key].items():
            proposed = new[key].get(name, {})
            if key == "fixtures" and "applicable" in proposed:
                # New profiles have no predecessor. Every old cell keeps
                # its scope or must now have passed the live command oracle.
                comparable = {}
                for p, reason in row["applicable"].items():
                    now = proposed["applicable"].get(p)
                    status = actual["cells"].get(name, {}).get(p)
                    if isinstance(reason, str) and now is True and status == "accepted":
                        comparable[p] = reason
                        if old["profiles"][p]["route"] in ("entry", "qlt", "doc"):
                            widths.add(row["word"])
                    else:
                        comparable[p] = now
                proposed = dict(proposed, applicable=comparable)
            if diff(row, proposed, name):
                errors.append(f"removed or changed comparison scope for {name}")

    # Only these two bounds define width exclusions. Never loosen tolerances,
    # change a work budget or pay for a different limit with a passing cell.
    selected = old["limits"]["selected"].copy()
    for field in ("carrier_bits", "typed_word_bits"):
        after = new.get("limits", {}).get("selected", {}).get(field)
        if type(after) is int and any(selected[field] < width <= after for width in widths):
            selected[field] = after
    for key, value in old.items():
        if key == "limits":
            value = dict(value, selected=selected)
        if key not in ("fixtures", "profiles") and diff(value, new.get(key), key):
            errors.append(f"changed comparison scope for {key}")
    return errors


def ratchet(previous, recorded, actual):
    """Compare against both the immutable base and the proposed checked-in record."""
    errors = []
    if previous is not None:
        if "m3_target" in previous and previous["m3_target"] != actual.get("m3_target"):
            errors.append("removed or changed the M3 target, retain its predecessor")
        errors.extend(retained_scope(previous, actual))
        if actual["ceiling"] > previous["ceiling"]:
            errors.append("mismatch count increased")
        added = sorted(set(actual["mismatches"]) - set(previous["mismatches"]))
        if added:
            errors.append(f"new mismatches {added}")
        for name, row in previous["cells"].items():
            for key, state in row.items():
                if state in ("accepted", "ownership") and actual["cells"].get(name, {}).get(key) != state:
                    errors.append(f"previously passing cell regressed {name}/{key}")
    if recorded["ceiling"] != actual["ceiling"]:
        errors.append("stale mismatch ceiling")
    if recorded["mismatches"] != actual["mismatches"]:
        errors.append("stale mismatch set")
    if diff(recorded, actual, "matrix"):
        errors.append("checked-in matrix differs from the live commands")
    return errors


def table(record):
    contract, cells = record["scope"], record["cells"]
    lines = [f"CI counts **{record['ceiling']} mismatches** across the following command profiles.", ""]
    layouts = (
        ("Eighth-turn profiles", [
            ("Project check", "project-check-R_3"), ("Entry only", "project-entry-R_3"),
            ("Project run", "project-run-R_3"),
            ("Named check", "entry-check-R_3"), ("Named run", "entry-run-R_3"),
            ("QLT", "qlt"), ("QCP", "qcp"), ("Lifetimes", "lifetimes"), ("Doc test", "doc"),
        ]),
        ("Wider dyadic profiles", [
            ("Project check", "project-check-R_infty"), ("Entry only", "project-entry-R_infty"),
            ("Project run", "project-run-R_infty"), ("Named check", "entry-check-R_infty"),
            ("Named run", "entry-run-R_infty"), ("QCP", "qcp-wide"),
        ]),
        ("Explicit wider phase commands", [
            ("Named hierarchy run", "hierarchy"),
        ]),
    )
    published = [key for _, columns in layouts for _, key in columns]
    require(sorted(published) == sorted(contract["profiles"]), "missing or duplicate Book command column")
    for title, columns in layouts:
        lines += [f"### {title}", "", "| Fixture | " + " | ".join(label for label, _ in columns) + " |",
                  "| --- |" + " --- |" * len(columns)]
        for name, row in contract["fixtures"].items():
            if columns[0][1] not in cells[name]:
                continue
            marks = []
            for _, key in columns:
                if row["applicable"][key] is not True:
                    mark = "N"
                else:
                    route = contract["profiles"][key]["route"]
                    conditional = name == "phase4" or name in ("word6", "narrow7") and route != "project"
                    mark = {"accepted": "C" if conditional else "S",
                            "unsupported": "U", "ownership": "R", "budget": "B"}[cells[name][key]]
                marks.append(mark)
            url = "https://github.com/MGYamada/Qleisli/blob/main/" + row["source"]
            lines.append(f"| [{name}]({url}) | " + " | ".join(marks) + " |")
        lines.append("")
    return "\n".join(lines)


def book_with_table(text, record):
    start, end = "<!-- route-matrix:start -->", "<!-- route-matrix:end -->"
    require(text.count(start) == text.count(end) == 1 and text.index(start) < text.index(end),
            "missing Book matrix markers")
    return text.split(start)[0] + start + "\n\n" + table(record) + "\n" + end + text.split(end)[1]


def read_record(raw):
    data = json.loads(raw, object_pairs_hook=unique_object)
    require(type(data["version"]) is int and data["version"] == 1, "unknown route comparison format")
    require(set(data["cells"]) == set(data["scope"]["fixtures"]), "incomplete fixture record")
    refused = set()
    for name, row in data["cells"].items():
        for key, status in row.items():
            require(status in OUTCOMES, "invalid command outcome")
            if status != "accepted":
                refused.add(f"{name}/{key}")
    require(set(data["diagnostics"]) == refused and all(type(s) is str and s for s in data["diagnostics"].values()),
            "missing or unexpected refusal diagnostic")
    for key, value in summarize(data["scope"], data["cells"]).items():
        require(not diff(data[key], value, key), f"inconsistent matrix {key}")
    return data


def baseline(root, revision):
    revision = exact_commit(root, revision)
    if not git(root, "ls-tree", revision, "--", str(RECORD)):
        require(not git(root, "ls-tree", revision, "--", "scripts/check_route_matrix.py"),
                "comparison base has a runner but no support record")
        print(f"Comparison predates the initial matrix at {revision}.")
        return None
    return read_record(git(root, "show", f"{revision}:{RECORD}"))


def review_scope(root, revision, recorded, current):
    errors = []
    previous = baseline(root, revision)
    if previous is not None:
        changes = diff(previous, current, "route matrix")
        if changes:
            print(changes)
    errors.extend(ratchet(previous, recorded, current))
    return errors


def summary(record, errors, mixed):
    lines = ["### Qleisli command support", "",
             f"Measured {record['ceiling']} mismatches in "
             f"{sum(map(len, record['cells'].values()))} command cells.",
             "", "| Construct | Mismatches |", "| --- | ---: |"]
    for feature, count in record["per_feature"].items():
        lines.append(f"| {feature} | {count} |")
    for name in ("route", "profile", "stage"):
        lines.extend(["", f"| {name.title()} | Mismatches |", "| --- | ---: |"])
        for key, count in record[f"per_{name}"].items():
            lines.append(f"| {key} | {count} |")
    if record["mismatches"]:
        lines.append("")
        for key in record["mismatches"]:
            name, profile = key.split("/", 1)
            lines.append(f"- {key} ({record['cells'][name][profile]}) — {record['diagnostics'][key]}")
    lines.extend(["", f"### M3 target — {MIXED.name}", "",
                  f"Unmet targets: {len(mixed['missing'])}. "
                  + ("Required." if mixed["strict"] else "Tracked for v0.4.0."),
                  "", "| Profile | Required | Observed |", "| --- | --- | --- |"])
    for key, target in mixed["targets"].items():
        item = mixed["observations"].get(key, {})
        observed = item.get("code", mixed["cells"][key])
        lines.append(f"| {key} | {target} | {observed} |")
    if errors:
        lines.extend(["", "Validation failed.", "", *[f"- {error}" for error in errors]])
    text = "\n".join(lines) + "\n"
    print(text)
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        with open(path, "a", encoding="utf-8") as stream:
            stream.write(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-ref", help="exact earlier commit with the reviewed scope and passing cells")
    parser.add_argument("--check-scope", action="store_true", help="compare records and fixtures without running the tools")
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/debug/qleisli")
    parser.add_argument("--qlirgo", type=Path, help="same-source companion from check_maintained_support.py")
    parser.add_argument("--report", type=Path, help="save all observations even on regression")
    parser.add_argument("--write", action="store_true", help="refresh the checked matrix and Book after an improvement")
    parser.add_argument("--require-mixed", action="store_true",
                        help="enforce the mixed M3 target early (automatic from v0.4.0)")
    args = parser.parse_args()
    if args.check_scope and args.require_mixed:
        parser.error("--require-mixed requires live commands")
    if args.write and (args.check_scope or os.environ.get("GITHUB_ACTIONS") == "true"):
        parser.error("--write requires a live local comparison")
    if args.check_scope and args.base_ref is None:
        parser.error("--check-scope requires --base-ref")
    if not args.check_scope and (not args.qlirgo or not os.environ.get("QLEISLI_KERNEL")):
        parser.error("select --qlirgo and QLEISLI_KERNEL for the executable comparison")
    contract = scope(ROOT)
    mixed_contract = scope(ROOT, mixed=True)
    version = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))["package"]["version"]
    path, page = ROOT / RECORD, ROOT / BOOK
    issue = None
    try:
        recorded = read_record(path.read_bytes()) if path.exists() or not args.write else None
        text = page.read_text(encoding="utf-8")
    except (ValueError, KeyError, TypeError, OSError) as error:
        if args.check_scope or args.write:
            raise
        # A stale ceiling or missing page must not suppress live CI findings.
        recorded, issue = None, f"invalid comparison record or Book page: {error}"
    if args.check_scope:
        changes = diff(recorded["scope"], contract, "scope")
        require(not changes, "fixture bytes, wrappers, profiles or limits changed\n" + changes)
        changes = diff(recorded.get("m3_target"), mixed_target(mixed_contract), "M3 target")
        require(not changes, "changed mixed target\n" + changes)
        require(book_with_table(text, recorded) == text, "stale Book support matrix")
        revision = args.base_ref or git(ROOT, "rev-parse", "HEAD^").decode().strip()
        errors = review_scope(ROOT, revision, recorded, recorded)
        if errors:
            raise ValueError("\n".join(errors))
        print(f"Checked comparison scope and prior passing cells against {revision}.")
        return
    compiler, doc = (p.resolve(strict=True) for p in (args.compiler, args.qlirgo))
    kernel = Path(os.environ["QLEISLI_KERNEL"]).resolve(strict=True)
    tools = {"compiler": compiler, "qlirgo": doc, "kernel": kernel}
    hashes = {key: sha256(path.read_bytes()) for key, path in tools.items()}
    observations = run(ROOT, compiler, doc, kernel, CORPUS + (MIXED,))
    mixed, mixed_errors = mixed_matrix(mixed_contract, observations.pop(MIXED.name, {}),
                                      strict=args.require_mixed or require_mixed(version))
    actual, errors = matrix(contract, observations)
    errors.extend(mixed_errors)
    if contract != scope(ROOT) or mixed_contract != scope(ROOT, mixed=True):
        errors.append("comparison inputs changed during execution")
    if hashes != {key: sha256(path.read_bytes()) for key, path in tools.items()}:
        errors.append("tool changed during comparison")
    if issue:
        errors.append(issue)
    elif args.write:
        errors.extend(ratchet(recorded, actual, actual))
    else:
        errors.extend(ratchet(None, recorded, actual))
        if not errors and book_with_table(text, actual) != text:
            errors.append("stale Book support matrix")
    if args.base_ref and not issue:
        errors.extend(review_scope(ROOT, args.base_ref, actual if args.write else recorded, actual))
    summary(actual, errors, mixed)
    if args.report:
        payload = dict(matrix=actual, observations=observations, mixed=mixed, tools=hashes, errors=errors)
        args.report.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if errors:
        if recorded is not None:
            print(diff(recorded, actual, "live matrix"))
        raise SystemExit(1)
    if args.write:
        path.write_text(json.dumps(actual, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        page.write_text(book_with_table(text, actual), encoding="utf-8")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Route matrix failed: {error}")
