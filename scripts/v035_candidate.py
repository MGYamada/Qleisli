#!/usr/bin/env python3
"""Acquire, install and observe a v0.3.5 candidate on one new native host.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_distribution import clean_candidate
from check_qleisli_sources import PIN
from check_qlirgo_support import support_pin
from check_release_ready import require
import v034_clock as clock
import v034_inputs as hosted
import v034_install as install
import v034_native as native
from v034_transfer import put
from v035_companion import SUPPORT, VERSION, build, encode
import v035_inputs as inputs
import v035_measure as measure
import v035_public as public
from v035_transfer import SECRET
from verify_v035_acquisition import verify, verify_public


def context(plan, plan_sha256, target, mode, run_id, *, published=False):
    stage = "public" if published else "candidate"
    return dict(format=f"qleisli.v035-{stage}-observation", version=1, phase=plan["phase"], release_authority=False,
                target=target, mode=mode, run_id=run_id, attempt=1, plan_sha256=plan_sha256,
                **{key: plan[key] for key in (*measure.OBJECTS, "challenge", "requirements_sha256")})


def check_build(plan, report, locks):
    host = plan["hosts"][report["target"]]
    measured = measure.compare(report["build"], report["platform"], plan, report["target"], locks)
    require(all(host[k] == v for k, v in measured.items()), "build or host differs from the two prior measurements")


def run(plan, *, published=False):
    target, mode, work = inputs.job(plan)
    require(plan["phase"] in (inputs.PHASES if published else inputs.MODES), "wrong native trial stage")
    require(work == work.resolve(strict=True) and work.stat().st_uid == os.getuid() != 0
            and work.stat().st_mode & 0o077 == 0, "unprotected native workspace")
    product = work / "product"
    require(clean_candidate(product) == dict(commit=plan["source"], tree=plan["tree"], clean=True),
            "unexpected product checkout")
    pair = support_pin((product / PIN).read_bytes(), VERSION)
    require(pair["commit"] == plan["companion"], "unexpected companion commit")
    run_id = hosted.positive(int(os.environ["GITHUB_RUN_ID"]))
    report = context(plan, os.environ["PLAN_SHA256"], target, mode, run_id, published=published)
    if published:
        report["public"] = public.observation(plan, target, work, report["plan_sha256"], run_id)
    report.update(started=int(time.time()), platform=native.platform_record(work, target))
    report["build"] = build(work, product, hosted.CONTROLLER / "companion", Path(os.environ["RUST_BIN"]),
                            dict(plan, target=target))
    check_build(plan, report, pair["locks"])
    verifier = verify_public if published else verify
    snapshot = native.select_trial(work, report, plan["hosts"][target], VERSION, SUPPORT, verifier)
    if published:
        public.check_selection(plan, target, snapshot)
    else:
        inputs.check_selection(plan, target, snapshot)
    report["trial"] = install.launch(work, report, snapshot)
    report["clock_finished"] = clock.sample()
    clock.check(report["clock_reference"], report["acquisition"], report["clock_acquired"], report["clock_finished"])
    report["completed"] = int(time.time())
    require(report["completed"] >= report["started"], "clock moved backwards")
    put(work / "observation.json", encode(report))


def main(action):
    os.umask(0o077)
    require(not any(os.environ.get(k) for k in (SECRET, "QLEISLI_KERNEL", "GITHUB_TOKEN"))
            and (action in ("plan", "fetch") or not os.environ.get("GH_TOKEN")),
            "unexpected credential or checker override")
    plan, rows = inputs.protected()
    if action == "run":
        run(plan)
        return
    outputs = inputs.prepare(action, plan, rows)
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        for name, value in outputs.items():
            print(f"{name}={value}", file=output)


if __name__ == "__main__":
    [_, command] = sys.argv
    main(command)
