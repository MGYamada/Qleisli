"""Read-only v0.3.6 pair review, with no release, signing or dispatch authority.

The caller supplies trusted revisions, the current owner decision, fresh
revocations and a verifier of the original native observations. Nothing in
a proposed plan, an upstream package or a result selects those trust roots.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from dataclasses import dataclass
import json
from pathlib import Path
import re
import time
from types import SimpleNamespace

from check_ratification_packet import exact_keys, json_object
from check_release_ready import COMMIT, require
from verify_v032_acquisition import TARGETS, bounded, digest, verify_statement
from verify_v033_acquisition import ARCHIVES, BUILDS, IDENTITIES, natural, pin
from verify_v036_acquisition import VERSION, signed_pair_inputs

DAY = 86_400
PHASES = {"pair_initial": ("online", "fresh_offline"), "pair_replay": ("replay",),
          "installed": ("online", "fresh_offline")}
ROUTES = ("crates_io", "prebuilt")
READS = ("approval", "release", "latest", "artifact")
REVISIONS = ("qleisli", "qlirgo", "qleisli_controller", "qlirgo_controller")
DECISION = "qleisli-v036-rehearsal-review"
OBSERVATION = "qleisli-v036-rehearsal-observation"


def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                       allow_nan=False) + "\n").encode()


def identity(value):
    return digest(encode(value))


def describe(args, phase, route, target, source):
    """Use the actual acquisition verifier, including the signature and lineage checks."""
    signature = bounded(args.signature)
    p, s, rev, _ = signed_pair_inputs(args, phase=phase, route=route, target=target)
    require(bounded(args.signature) == signature, "signature changed during review")
    require(p["source_commit"] == source, "different Qleisli product revision")
    start, end = max(s["issued_at"], rev["issued_at"]), min(s["expires_at"], rev["expires_at"])
    archives = {k: s[k] for k in ARCHIVES}
    builds = {k: p[k] for k in sorted(BUILDS) if k in p}
    signed = dict(policy=args.policy_sha256, snapshot=p["snapshot_sha256"],
                  revocations=p["revocations_sha256"], key=p["key_sha256"],
                  signature=digest(signature), compatibility=s["compatibility_id"],
                  requirements=p["requirements_sha256"])
    parents = {k: s[k] for k in IDENTITIES if k in s}
    if "replay_sha256" in p:
        parents["issued"] = p["replay_sha256"]
    if "test_scope" in s:
        parents["previous_replay"] = s["test_scope"]["previous_replay_id"]
    windows = {kind: {k: record[k] for k in ("issued_at", "expires_at")}
               for kind, record in (("snapshot", s), ("revocations", rev))}
    return dict(target=target, companion_target=p["companion_target"], os_abi=p["os_abi"], windows=windows,
                modes=list(PHASES[phase]), signed=signed, parents=parents, issued_at=start,
                expires_at=end, offline_seconds=p["max_offline_seconds"], packages=archives,
                package_id=identity(archives), build_id=identity([builds, s["executables"]]),
                build_inputs=builds, executables=s["executables"], std=s["std_content_id"])


def plan(revisions, phase, route, documents, *, attempts=3, seconds=30, resources=()):
    """One phase, one route and complete host coverage, independent of partial results."""
    require(phase in PHASES and route in ROUTES, "unknown operation")
    exact_keys(revisions, set(REVISIONS), "product and controller pins")
    require(all(type(c) is str and COMMIT.fullmatch(c) for c in revisions.values()), "invalid revision")
    require(natural(attempts) and attempts <= 3 and natural(seconds) and seconds <= 30,
            "read scope exceeds rehearsal bounds")
    permitted = []
    for item in resources:
        exact_keys(item, {"category", "url_id", "sha256", "limit"}, "read permission")
        require(item["category"] in READS and natural(item["limit"]) and item["limit"] <= 512 << 20,
                "unsupported public read")
        pin(item["url_id"])
        pin(item["sha256"])
        permitted.append(dict(item))
    require(len(permitted) <= 64 and len({x["url_id"] for x in permitted}) == len(permitted),
            "too many or duplicate resources")
    exact_keys(documents, set(TARGETS), "selected hosts")
    hosts = {t: describe(documents[t], phase, route, t, revisions["qleisli"]) for t in TARGETS}
    for field in ("key", "requirements"):
        require(len({h["signed"][field] for h in hosts.values()}) == 1, "different signing or review roots")
    require(len({h["std"] for h in hosts.values()}) == 1, "different standard libraries across hosts")
    common = ["support_crate"]
    if route == "crates_io":
        common.append("companion_asset")
    for name in common:
        require(len({identity(h["packages"][name]) for h in hosts.values()}) == 1,
                f"different {name} across hosts")
    issued, expires = max(h["issued_at"] for h in hosts.values()), min(h["expires_at"] for h in hosts.values())
    require(issued < expires <= issued + DAY, "no common validity window")
    return dict(format="qleisli.v036-pair-review", version=1, product_version=VERSION,
                release_authority=False, revisions=dict(revisions), phase=phase, route=route,
                hosts=hosts, issued_at=issued, expires_at=expires,
                reads=dict(categories=list(READS), attempts=attempts, seconds=seconds,
                           stage="acquisition", method="GET", resources=permitted))


def changes(old, new, prefix=""):
    if isinstance(new, dict) and isinstance(old, dict):
        result = []
        for k in sorted(old.keys() | new.keys()):
            path = prefix + "/" + k.replace("~", "~0").replace("/", "~1")
            if k not in old or k not in new:
                result.append(path)
            else:
                result.extend(changes(old[k], new[k], path))
        return result
    if isinstance(new, list) and isinstance(old, list):
        return [path for i in range(max(len(old), len(new)))
                for path in ([f"{prefix}/{i}"] if i >= min(len(old), len(new))
                             else changes(old[i], new[i], f"{prefix}/{i}"))]
    return [] if encode(old) == encode(new) else [prefix or "/"]


def predecessor(current, parent, expected):
    """Check the selected prior plan as historical input. This grants no new permission."""
    require(identity(parent) == pin(expected), "wrong independently selected parent plan")
    phase = current["phase"]
    prior = {"pair_replay": "pair_initial", "installed": "pair_replay"}
    require(phase in prior and parent["phase"] == prior[phase] and parent["route"] == current["route"]
            and parent["format"] == current["format"] and encode(parent["version"]) == encode(current["version"])
            and parent["product_version"] == VERSION and parent["release_authority"] is False,
            "wrong parent phase, route or format")
    require(all(parent["revisions"][k] == current["revisions"][k] for k in ("qleisli", "qlirgo")),
            "different product revision from parent")
    exact_keys(parent["hosts"], set(TARGETS), "parent hosts")
    for target in TARGETS:
        old, new = parent["hosts"][target], current["hosts"][target]
        for field in ("target", "companion_target", "os_abi", "packages", "executables", "std"):
            require(encode(old[field]) == encode(new[field]), f"{target}: different {field} from parent")
        for field in ("requirements", "compatibility"):
            require(old["signed"][field] == new["signed"][field], f"{target}: different {field} from parent")
        for field in ("candidate_id", "public_id"):
            require(old["parents"][field] == new["parents"][field], f"{target}: different {field} from parent")
        if phase == "pair_replay":
            require(old["signed"]["snapshot"] == new["signed"]["snapshot"]
                    and old["build_id"] == new["build_id"]
                    and old["parents"]["previous_replay"] == new["parents"]["previous_replay"]
                    and pin(new["parents"]["issued"]), f"{target}: changed initial trial")
        else:
            require(pin(old["parents"]["issued"]) == new["parents"]["pair_id"],
                    f"{target}: installed pair differs from issued record")
    return dict(plan_id=expected, phase=parent["phase"], changed=changes(parent, current))


def review(current, previous=None):
    return dict(plan=current, plan_id=identity(current),
                previous_id=identity(previous) if previous is not None else None,
                changed=changes(previous, current),
                decisions=["review controller and product revisions, packages and actual builds",
                           "approve the bounded reads, expiry and each selected job",
                           "approve each prior receipt and any cross-run combination separately",
                           "signing, publication and promotion require separate decisions"])


def cells(current):
    return [(t, m) for t in TARGETS for m in PHASES[current["phase"]]]


def review_set(plans):
    """Compare six freshly verified plans. These internal links are not external pins or approvals."""
    by_route = {}
    for current in plans:
        key = current["route"], current["phase"]
        require(key not in by_route, "duplicate route and phase")
        by_route[key] = current
    require(set(by_route) == {(r, p) for r in ROUTES for p in PHASES}, "incomplete plan set")
    rows = []
    for route in ROUTES:
        previous = None
        for phase in PHASES:
            current = by_route[route, phase]
            row = review(current)
            if previous is not None:
                row["parent"] = predecessor(current, previous, identity(previous))
            rows.append(row)
            previous = current
    # A different companion build is expected across routes. Both install the
    # same upstream archive for this target and use the same support crate.
    left, right = [by_route[r, "pair_initial"] for r in ROUTES]
    for name in ("qleisli", "qlirgo"):
        require(left["revisions"][name] == right["revisions"][name], "different products across routes")
    for target in TARGETS:
        a, b = [p["hosts"][target] for p in (left, right)]
        require(a["std"] == b["std"] and a["signed"]["requirements"] == b["signed"]["requirements"],
                "different standard library or requirements across routes")
        for section, names in (("packages", ("upstream_asset", "support_crate")),
                               ("executables", ("qleisli", "kernel")), ("parents", ("candidate_id", "public_id"))):
            for name in names:
                require(encode(a[section][name]) == encode(b[section][name]),
                        f"{target}: different {name} across routes")
    return dict(reviews=rows, required_observations=sum(len(cells(p)) for p in by_route.values()),
                release_authority=False)


@dataclass(frozen=True)
class Signed:
    raw: bytes
    signature: bytes

    def verify(self, namespace, key):
        require(0 < len(self.raw) <= 1 << 20 and 0 < len(self.signature) <= 8192, "oversized record")
        verify_statement(namespace, key, self.signature, self.raw)
        return json_object(self.raw, namespace)


def authorize(current, signed, owner_key, review_id, now):
    """Re-evaluate an independently pinned decision. Never derive the pin from the response."""
    require(digest(signed.raw) == pin(review_id), "withdrawn or changed approval")
    d = signed.verify(DECISION, owner_key)
    exact_keys(d, {"plan_id", "issued_at", "expires_at", "combine", "accepted", "jobs", "history_id",
                   "observer", "reads", "operation"}, "review decision")
    require(d["plan_id"] == identity(current) and d["operation"] == "read_and_measure"
            and encode(d["reads"]) == encode(current["reads"]), "different plan or read permission")
    require(natural(d["issued_at"]) and natural(d["expires_at"]) and natural(now)
            and current["issued_at"] <= d["issued_at"] <= now < d["expires_at"] <= current["expires_at"]
            and d["expires_at"] - d["issued_at"] <= DAY, "approval not active")
    require(type(d["combine"]) is bool and type(d["accepted"]) is list
            and len(d["accepted"]) <= len(cells(current))
            and len({pin(v) for v in d["accepted"]}) == len(d["accepted"])
            and d["combine"] == bool(d["accepted"])
            and (pin(d["history_id"]) != identity([])) == d["combine"],
            "invalid cross-run permission")
    pin(d["observer"])
    require(type(d["jobs"]) is list and d["jobs"]
            and len(d["jobs"]) + len(d["accepted"]) == len(cells(current)), "invalid job list")
    for job in d["jobs"]:
        exact_keys(job, {"target", "mode"}, "job")
        require((job["target"], job["mode"]) in cells(current), "job outside operation")
    require(len({identity(j) for j in d["jobs"]}) == len(d["jobs"]), "duplicate job")
    return d


def observation(current, signed, key, raw, verify_original, now):
    """Retain the actual native bytes. A statement without an independent recheck cannot count."""
    r = signed.verify(OBSERVATION, key)
    exact_keys(r, {"plan_id", "phase", "route", "target", "mode", "package_id", "build_id",
                   "receipt", "run", "job", "attempt", "runner", "fresh", "started",
                   "completed", "outcome"}, "observation")
    cell = (r["target"], r["mode"])
    require(r["plan_id"] == identity(current) and r["phase"] == current["phase"]
            and r["route"] == current["route"] and cell in cells(current), "wrong phase, mode or route")
    host = current["hosts"][cell[0]]
    require(r["package_id"] == host["package_id"] and r["build_id"] == host["build_id"]
            and 0 < len(raw) <= 1 << 20 and r["receipt"] == digest(raw), "different package, build or receipt")
    require(all(natural(r[k]) for k in ("run", "job", "attempt", "started", "completed"))
            and r["attempt"] == 1 and r["fresh"] is True and type(r["runner"]) is str
            and re.fullmatch("[A-Za-z0-9._-]{1,128}", r["runner"])
            and current["issued_at"] <= r["started"] <= r["completed"] <= now < current["expires_at"],
            "stale, reused or invalid host")
    require(r["outcome"] == "success" and verify_original(raw, r.copy(), host) is True,
            "unverified observation")
    return r


def _coverage(current, decision, records, key, verify_original, now, events, *, complete, unavailable,
              interrupted=None):
    """Validate previous or final coverage. Log failed, duplicate and missing observations."""
    require(digest(key) == decision["observer"], "wrong observer key")
    jobs, runners, raw_ids, runs, passed, accepted = set(), set(), set(), set(), set(), set()
    for stopped in unavailable:
        require(stopped["job"] not in jobs and stopped["runner"] not in runners,
                "duplicate stopped job or runner")
        jobs.add(stopped["job"])
        runners.add(stopped["runner"])
    approved = set(decision["accepted"])
    new_cells, new_runs, previous_runs = set(), set(), set()
    require(natural(now) and decision["plan_id"] == identity(current)
            and decision["issued_at"] <= now < decision["expires_at"], "stale review")
    for signed, raw in records:
        record_id = digest(signed.raw)
        event = dict(record=record_id, outcome="failed")
        events.append(event)
        r = observation(current, signed, key, raw, verify_original, now)
        cell = r["target"], r["mode"]
        event.update({k: r[k] for k in ("target", "mode", "run", "job", "runner")})
        if cell in passed or r["job"] in jobs or r["runner"] in runners or r["receipt"] in raw_ids:
            event["outcome"] = "duplicate"
            raise ValueError("duplicate observation, job, runner or original receipt")
        if record_id in approved:
            require(r["completed"] <= decision["issued_at"], "receipt postdates the new decision")
            previous_runs.add(r["run"])
            accepted.add(record_id)
        else:
            require(complete and dict(target=cell[0], mode=cell[1]) in decision["jobs"]
                    and decision["issued_at"] <= r["started"] <= r["completed"] < decision["expires_at"],
                    "observation outside the approved jobs or time")
            new_cells.add(cell)
            new_runs.add(r["run"])
        jobs.add(r["job"])
        runners.add(r["runner"])
        runs.add(r["run"])
        raw_ids.add(r["receipt"])
        passed.add(cell)
        event["outcome"] = "accepted"
    require(accepted == approved and len(new_runs) <= 1 and new_runs.isdisjoint(previous_runs)
            and (decision["combine"] or len(runs) <= 1),
            "missing prior receipt or cross-run permission")
    missing = []
    for t, m in cells(current):
        if (t, m) in passed:
            events.append(dict(target=t, mode=m, outcome="skip_verified"))
        else:
            missing.append(dict(target=t, mode=m))
            events.append(dict(target=t, mode=m, outcome="missing"))
    if interrupted is not None:
        require(complete and new_cells and missing and missing == interrupted, "invalid interrupted coverage")
    else:
        require(not complete or not missing, "incomplete coverage")
    remaining = new_cells | {(j["target"], j["mode"]) for j in missing}
    expected = [dict(target=t, mode=m) for t, m in cells(current) if (t, m) in remaining]
    require(expected == decision["jobs"], "approved jobs differ from verified remaining coverage")
    return missing


@dataclass(frozen=True)
class Interrupted:
    """Controller observations from an independently rechecked original owner dispatch.

    The run identity, still-current approval pin and unmeasured job outcomes
    must come from the trusted controller, never from a downloaded job result.
    """
    run: int
    approval_id: str
    approval: Signed
    records: tuple
    unmeasured: tuple


@dataclass(frozen=True)
class Recovery:
    """Keep the checked dispatch trail alongside the fields offered for approval."""
    proposal: dict
    trail: tuple


def recovery(current, history, owner_key, observer_key, verify_original, now, events):
    """Derive a read-only proposal from the entire verified prefix, before asking the owner."""
    require(type(history) is tuple and len(history) < len(cells(current)), "invalid history length")
    require(natural(now) and current["issued_at"] <= now < current["expires_at"], "stale plan")
    remaining = [dict(target=t, mode=m) for t, m in cells(current)]
    accepted, trail, records, unavailable = [], [], [], []
    expiry = current["expires_at"]
    for prior in history:
        audit = dict(stage="history", outcome="failed")
        events.append(audit)
        require(natural(prior.run) and all(r["run"] != prior.run for r in trail),
                "invalid or repeated original run")
        decision = authorize(current, prior.approval, owner_key, prior.approval_id, now)
        require(decision["expires_at"] <= expiry and decision["history_id"] == identity(trail)
                and decision["accepted"] == accepted
                and decision["jobs"] == remaining, "different original dispatch scope")
        expiry = decision["expires_at"]
        require(type(prior.records) is tuple and type(prior.unmeasured) is tuple
                and 0 < len(prior.records) < len(remaining)
                and len(prior.records) + len(prior.unmeasured) == len(remaining),
                "incomplete dispatch accounting")
        interrupted = []
        for job in prior.unmeasured:
            fields = {"target", "mode", "reason"}
            if job["reason"] == "not_started":
                exact_keys(job, fields, "unstarted job")
            else:
                exact_keys(job, fields | {"job", "attempt", "runner"}, "interrupted job")
                require(job["reason"] == "acquisition_interrupted" and natural(job["job"])
                        and natural(job["attempt"]) and job["attempt"] == 1
                        and type(job["runner"]) is str and re.fullmatch("[A-Za-z0-9._-]{1,128}", job["runner"]),
                        "cannot resume a failed product or an unknown outcome")
                unavailable.append(job)
            interrupted.append(dict(target=job["target"], mode=job["mode"]))
        records.extend(prior.records)
        observed = []
        try:
            remaining = _coverage(current, decision, records, observer_key, verify_original, now,
                                  observed, complete=True, interrupted=interrupted, unavailable=unavailable)
        finally:
            events.extend(observed)
        fresh = [e for e in observed if e["outcome"] == "accepted" and e["record"] not in accepted]
        require(all(e["run"] == prior.run for e in fresh), "observation from a different dispatch")
        ids = sorted(e["record"] for e in fresh)
        accepted.extend(ids)
        for job in prior.unmeasured:
            events.append(dict(stage="history", run=prior.run, outcome=job["reason"], **job))
        trail.append(dict(run=prior.run, approval=prior.approval_id, records=ids,
                          unmeasured=[job.copy() for job in prior.unmeasured]))
        audit.update(run=prior.run, outcome="verified")
    proposal = dict(plan_id=identity(current), history_id=identity(trail), accepted=accepted,
                    combine=bool(accepted), jobs=remaining, observer=digest(observer_key), expires_at=expiry)
    return Recovery(proposal, tuple(trail))


def check_recovery(scope, decision):
    """A proposal has no authority. Compare it with an independently verified grant."""
    require(isinstance(scope, Recovery) and identity(scope.trail) == decision["history_id"]
            and decision["expires_at"] <= scope.proposal["expires_at"]
            and all(encode(decision[k]) == encode(scope.proposal[k])
                    for k in ("plan_id", "history_id", "accepted", "combine", "jobs", "observer")),
            "decision differs from verified history or remaining jobs")


def verify_set(current, decision, records, key, verify_original, now, events, *, scope, complete=False):
    """Bind both the remaining matrix and the final union to the same verified reservations."""
    check_recovery(scope, decision)
    stopped = [job for dispatch in scope.trail for job in dispatch["unmeasured"]
               if job["reason"] == "acquisition_interrupted"]
    return _coverage(current, decision, records, key, verify_original, now, events,
                     complete=complete, unavailable=stopped)


def read_plan(directory):
    spec = json_object(bounded(directory / "inputs.json"), "selection")
    exact_keys(spec, {"phase", "route", "revisions", "policies", "attempts", "seconds", "resources"}, "selection")
    exact_keys(spec["policies"], set(TARGETS), "policy pins")
    docs = {}
    for target in TARGETS:
        folder = directory / target
        docs[target] = SimpleNamespace(records=folder, key=folder / "authority.pub",
            policy=folder / "policy.json", signature=folder / "policy.sig",
            policy_sha256=spec["policies"][target])
    return plan(spec["revisions"], spec["phase"], spec["route"], docs,
                attempts=spec["attempts"], seconds=spec["seconds"], resources=spec["resources"])


def check_completion(plans):
    """Reading later hosts or parents can outlast the first signed window."""
    now = int(time.time())
    require(all(plan["issued_at"] <= now < plan["expires_at"] for plan in plans),
            "review expired or not yet active at completion")


def rehearsal_set(directory, plan_ids):
    """Rebuild all six reviews from signed inputs and check separately retained plan IDs."""
    expected = json_object(bounded(plan_ids), "rehearsal plan IDs")
    exact_keys(expected, set(ROUTES), "rehearsal routes")
    plans = []
    for route in ROUTES:
        exact_keys(expected[route], set(PHASES), f"{route} rehearsal phases")
        for phase in PHASES:
            current = read_plan(directory / route / phase)
            require((current["route"], current["phase"]) == (route, phase),
                    f"{route}/{phase}: wrong selection for directory")
            require(identity(current) == pin(expected[route][phase]),
                    f"{route}/{phase}: different plan from the selected review")
            plans.append(current)
    result = dict(review_set(plans), checked_plan_ids=expected, installed_qualified=False)
    check_completion(plans)
    return result


def saved_plan(path, current):
    prior = json_object(bounded(path), "saved review")
    previous = prior.get("plan")
    require(isinstance(previous, dict) and previous.get("format") == current["format"]
            and encode(previous.get("version")) == encode(current["version"])
            and previous.get("product_version") == VERSION and previous.get("release_authority") is False
            and prior.get("plan_id") == identity(previous), "wrong or inconsistent previous plan")
    return previous


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--previous", type=Path)
    parser.add_argument("--previous-id")
    parser.add_argument("--parent", type=Path)
    parser.add_argument("--parent-id")
    parser.add_argument("--rehearsal-set", type=Path, metavar="PLAN_IDS",
                        help="recheck all route/phase directories against six independent plan IDs")
    options = parser.parse_args()
    if options.rehearsal_set is not None:
        require(all(v is None for v in (options.previous, options.previous_id, options.parent, options.parent_id)),
                "single-plan comparisons cannot select a rehearsal set")
        print(json.dumps(rehearsal_set(options.directory, options.rehearsal_set), indent=2, sort_keys=True))
        return
    require((options.parent is None) == (options.parent_id is None), "supply the parent and its independent pin")
    require(options.previous_id is None or options.previous, "missing previous plan")
    current = read_plan(options.directory)
    previous = saved_plan(options.previous, current) if options.previous else None
    if options.previous_id is not None:
        require(pin(options.previous_id) == identity(previous), "wrong previous plan pin")
    result = review(current, previous)
    if options.parent:
        result["parent"] = predecessor(current, saved_plan(options.parent, current), options.parent_id)
    check_completion([current])
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
