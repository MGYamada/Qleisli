#!/usr/bin/env python3
"""Collect only the host facts needed to compare two experimental jobs.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
from pathlib import Path
import platform
import re


def host(env, system=Path("/")):
    """Read the Linux guest and its effective cgroup memory limit in bytes."""
    cpu = (system / "proc/cpuinfo").read_text()
    models = set(re.findall(r"^model name[ \t]*:[ \t]*(.+)$", cpu, re.MULTILINE))
    memory = (system / "proc/meminfo").read_text()
    total = re.search(r"^MemTotal:[ \t]+([0-9]+) kB$", memory, re.MULTILINE)
    if len(models) != 1 or not total:
        raise ValueError("missing or inconsistent CPU or memory information")
    capacity = int(total[1]) * 1024
    for name in ("memory.max", "memory/memory.limit_in_bytes"):
        limit = system / "sys/fs/cgroup" / name
        if limit.exists():
            value = limit.read_text().strip()
            if value != "max":
                capacity = min(capacity, int(value))
            break
    return dict(image_version=env["ImageVersion"], architecture=platform.machine(),
                cpu_model=models.pop().strip(), logical_cpus=len(os.sched_getaffinity(0)),
                memory_limit_bytes=capacity)


def validate_host(facts):
    if (type(facts) is not dict or set(facts) != {"image_version", "architecture", "cpu_model",
                                                 "logical_cpus", "memory_limit_bytes"}
            or type(facts["image_version"]) is not str
            or not re.fullmatch(r"[0-9]+(?:\.[0-9]+)+", facts["image_version"])
            or facts["architecture"] != "x86_64"
            or type(facts["cpu_model"]) is not str
            or not re.fullmatch(r"[A-Za-z0-9 ()@+.,_:/-]{1,180}", facts["cpu_model"])
            or not facts["cpu_model"].strip()
            or any(type(facts[k]) is not int or facts[k] <= 0 for k in ("logical_cpus", "memory_limit_bytes"))):
        raise ValueError("invalid comparison host")


def identity(profile, head, run_id, attempt):
    if (profile not in ("baseline", "opt0", "drivers") or not re.fullmatch("[a-f0-9]{40}", head)
            or any(not re.fullmatch("[1-9][0-9]*", str(n)) for n in (run_id, attempt))):
        raise ValueError("invalid host comparison identity")
    return dict(format="qleisli.comparison-host", version=1, profile=profile, head=head,
                run_id=str(run_id), attempt=str(attempt), job="shadow" if profile == "drivers" else "check-qleisli")


def write(env, profile):
    record = identity(profile, env["GITHUB_SHA"], env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"])
    if (env["GITHUB_EVENT_NAME"] != "workflow_dispatch" or env["GITHUB_JOB"] != record["job"]
            or env["GITHUB_REPOSITORY"] != "MGYamada/Qleisli"):
        raise ValueError("wrong comparison job")
    facts = host(env)
    validate_host(facts)
    with (Path(env["RUNNER_TEMP"]) / "comparison-host.json").open("x") as stream:
        json.dump(record | {"host": facts}, stream, indent=2)
        stream.write("\n")


def verify(record, run, entries, profile):
    expected = identity(profile, run["head_sha"], run["id"], run["run_attempt"])
    workflow = "native-driver-shadow" if profile == "drivers" else "ci"
    jobs = [job for job in entries if job["name"] == expected["job"]]
    if (run["event"] != "workflow_dispatch" or run["path"] != f".github/workflows/{workflow}.yml"
            or run["repository"]["full_name"] != "MGYamada/Qleisli"
            or len(jobs) != 1 or jobs[0].get("labels") != ["ubuntu-24.04"]
            or any(type(row.get(key)) is not int for row, key in (
                (run, "id"), (run, "run_attempt"), (jobs[0], "run_id"), (jobs[0], "run_attempt")))
            or jobs[0].get("run_id") != run["id"] or jobs[0].get("run_attempt") != run["run_attempt"]
            or type(record) is not dict or type(record.get("version")) is not int
            or record != expected | {"host": record.get("host")}):
        raise ValueError("comparison host is not bound to the measured job and attempt")
    validate_host(record["host"])
    return record["host"]


if __name__ == "__main__":
    write(os.environ, "drivers")
