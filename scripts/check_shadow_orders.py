#!/usr/bin/env python3
"""Reopen both orders of one manual native shadow job, on its original runner.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import math
import os
from pathlib import Path
import re
import sys

import ci_experiment_host as host
import shadow_maintained_support as support
import shadow_native_drivers as drivers
from check_distribution import require
from check_ratification_packet import json_object

MODES = ("standalone", "shared")


def read(path):
    return json_object(path.read_bytes(), path.name)


def seconds(value):
    require(type(value) in (int, float) and math.isfinite(value) and value > 0, "invalid elapsed time")
    return value


def check_pair(driver, audit, first, context):
    """Check the identity, order, coverage and measurements of a single pass."""
    require(first in MODES and driver["format"] == "qleisli.native-driver-shadow"
            and driver["version"] == 2 and driver["case_profile"] == "small-qubit"
            and driver["workers"] == 4 and driver["mismatches"] == []
            and audit["format"] == "qleisli.support-smoke-shadow" and audit["version"] == 1,
            "wrong comparison format or scope")
    order = [first, next(mode for mode in MODES if mode != first)]
    for entry in (driver, audit):
        require(entry["run_id"] == context["run_id"] and entry["attempt"] == context["attempt"]
                and entry["status"] == "matched" and entry["first"] == first
                and list(entry["arms"]) == order, "wrong attempt, result or execution order")
    require(driver["binding"]["head"] == context["head"] and audit["selection"] == context["selection"]
            and driver["manifest_sha256"] == context["manifest"] and driver["expected_ids"] == context["ids"],
            "changed source, manifest or case")
    registry = audit["registry"]
    require(registry["state"] == audit["dependencies"] == context["dependencies"]
            and type(registry["files"]) is int and re.fullmatch("[0-9a-f]{64}", registry["sha256"])
            and ((registry["state"] == "cold" and registry["files"] == 0
                  and registry["sha256"] == support.digest({}))
                 or (registry["state"] == "primed" and registry["files"] > 0)), "wrong Cargo inputs")
    observations = []
    times = {}
    for mode in order:
        d, s = driver["arms"][mode], audit["arms"][mode]
        require(d["status"] == "executed" and s["status"] == "checked" and s["exit_code"] == 0
                and s["profile"] == "release" and s["opt_level"] == ("0" if mode == "shared" else "default")
                and d["rust_dependency_targets"] == (1 if mode == "shared" else len(drivers.RUST_CLIENTS)),
                "unexpected profile, targets or status")
        counts, hashes = d["oracle_comparisons"], d["observations_sha256"]
        require(set(counts) == set(hashes) == set(context["ids"])
                and all(type(n) is int and n > 0 for n in counts.values())
                and all(re.fullmatch("[0-9a-f]{64}", value) for value in (*hashes.values(), s["observation_sha256"])),
                "incomplete or invalid observations")
        observations.append(dict(counts=counts, drivers=hashes, support=s["observation_sha256"]))
        times[mode] = dict(driver_seconds=seconds(d["elapsed_seconds"]), support_seconds=seconds(s["seconds"]))
    require(observations[0] == observations[1], "different observations within an order")
    return dict(binding=driver["binding"], registry=registry, **observations[0]), times


def reopen(driver_dir, support_dir, tasks, kernel, runtime):
    """Re-read the actual inputs, process streams and outputs, including the earlier pass."""
    driver, audit = (read(p/"comparison.json") for p in (driver_dir, support_dir))
    prepared = driver_dir/"shared/drivers/drivers.json"
    bundle = read(prepared)
    sha = drivers.native_harness.digest
    require(bundle["source"]["sha256"] == sha(prepared.parent/"driver/Main.lean")
            and bundle["build"]["sha256"] == sha(driver_dir/"native-build.json")
            and bundle["invocation_binding"]["head"] == driver["binding"]["head"],
            "changed driver build")
    for mode in MODES:
        arm = driver["arms"][mode]
        drivers.verify_coverage(driver | dict(tasks=arm["tasks"]), tasks, driver["binding"], sha(drivers.MANIFEST))
        shared = (sha(prepared), bundle["binary"]["sha256"]) if mode == "shared" else None
        times = {}
        results = {t["id"]: drivers.paired_observation(driver_dir/mode/t["id"], t["id"], shared, times)
                   for t in tasks}
        require(arm["observations_sha256"] == {k: support.digest(v) for k, v in results.items()}
                and arm["oracle_comparisons"] == {k: v["oracle"][drivers.ORACLE_COUNTS[k]] for k, v in results.items()}
                and times == arm["process_seconds"], "changed driver trace or count")
        observed = support.checked_observation(support_dir/mode, drivers.ROOT, driver["binding"]["head"],
                                               kernel, runtime)
        require(support.digest(observed) == audit["arms"][mode]["observation_sha256"],
                "changed maintained-source observation")
    return driver, audit


def compare(pairs, first, context):
    require(len(pairs) == 2 and first in MODES, "expected two orders")
    second = next(m for m in MODES if m != first)
    left, original = check_pair(*pairs[0], first, context)
    right, reverse = check_pair(*pairs[1], second, context)
    require(left == right, "orders disagree on host inputs, dependency state or behavior")
    return dict(first=first, common_sha256=support.digest(left), registry=left["registry"],
                oracle_counts=left["counts"], orders={first: original, second: reverse})


def main(env):
    root = Path(env["RUNNER_TEMP"])
    facts = host.host(env)
    host.validate_host(facts)
    identity = host.identity("drivers", env["GITHUB_SHA"], env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"])
    require(env["GITHUB_JOB"] == identity["job"] and env["GITHUB_EVENT_NAME"] == "workflow_dispatch"
            and env["GITHUB_REPOSITORY"] == "MGYamada/Qleisli"
            and read(root/"comparison-host.json") == identity | {"host": facts},
            "different runner, job or attempt")
    selection = support.selection(drivers.ROOT, env["SOURCE_COMMIT"], env["COMPARISON_BASE"], env["CASE"])
    tasks = drivers.shadow_tasks(drivers.load_tasks(drivers.MANIFEST))
    context = dict(**identity, selection=selection, dependencies=env["DEPENDENCIES"],
                   manifest=drivers.native_harness.digest(drivers.MANIFEST), ids=[t["id"] for t in tasks])
    kernel = Path(env["QLEISLI_KERNEL"]).resolve()
    runtime = root/"native-runtime/results.json"
    pairs = [reopen(root/f"driver-{suffix}", root/f"support-{suffix}", tasks, kernel, runtime)
             for suffix in ("shadow", "reverse")]
    result = compare(pairs, env["FIRST"], context)
    with (root/"both-orders.json").open("x") as stream:
        json.dump(dict(format="qleisli.shadow-orders", version=1, context=context, host=facts, **result),
                  stream, indent=2)
        stream.write("\n")
    print("Both orders agree on", len(result["oracle_counts"]), "drivers and",
          sum(result["oracle_counts"].values()), "primary comparisons per arm.")


if __name__ == "__main__":
    try:
        main(os.environ)
    except (OSError, ValueError, TypeError, KeyError) as error:
        sys.exit(str(error))
