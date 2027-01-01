#!/usr/bin/env python3
"""Acquire, install and observe a selected native trial on one new native host.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from functools import partial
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
from native_companion import Pair, build, encode
import v035_inputs as inputs
from native_measurement import OBJECTS
import v035_public as public
from v035_transfer import KEYS
from v034_transfer import SECRET as EARLIER_KEY
from verify_v033_acquisition import verify


def context(plan, plan_sha256, target, mode, run_id, *, published=False, profile=inputs.V035):
    stage = profile.stage(published)
    return dict(format=f"qleisli.{profile.label}-{stage}-observation", version=1, phase=plan["phase"], release_authority=False,
                target=target, mode=mode, run_id=run_id, attempt=1, plan_sha256=plan_sha256,
                **{key: plan[key] for key in (*OBJECTS, "challenge", "requirements_sha256")})


def check_build(plan, report, locks, *, profile=inputs.V035):
    host = plan["hosts"][report["target"]]
    measured = profile.measurement.compare(report["build"], report["platform"], plan, report["target"], locks)
    require(all(host[k] == v for k, v in measured.items()), "build or host differs from the two prior measurements")


def run(plan, *, published=False, profile=inputs.V035):
    profile.stage(published)
    target, mode, work = inputs.job(plan)
    require(plan["phase"] in (inputs.PHASES if published else inputs.MODES), "wrong native trial stage")
    require(work == work.resolve(strict=True) and work.stat().st_uid == os.getuid() != 0
            and work.stat().st_mode & 0o077 == 0, "unprotected native workspace")
    product = work / "product"
    require(clean_candidate(product) == dict(commit=plan["source"], tree=plan["tree"], clean=True),
            "unexpected product checkout")
    pair = support_pin((product / PIN).read_bytes(), profile.version)
    require(pair["commit"] == plan["companion"], "unexpected companion commit")
    run_id = hosted.positive(int(os.environ["GITHUB_RUN_ID"]))
    report = context(plan, os.environ["PLAN_SHA256"], target, mode, run_id, published=published, profile=profile)
    if published:
        report["public"] = public.observation(plan, target, work, report["plan_sha256"], run_id)
    report.update(started=int(time.time()), platform=native.platform_record(work, target))
    report["build"] = build(work, product, hosted.CONTROLLER / "companion", Path(os.environ["RUST_BIN"]),
                            dict(plan, target=target), Pair(profile.version, plan["companion"], plan["companion_tree"]))
    check_build(plan, report, pair["locks"], profile=profile)
    verifier = partial(verify, version=profile.version, published=published)
    snapshot = native.select_trial(work, report, plan["hosts"][target], profile.version, profile.support, verifier)
    if published:
        public.check_selection(plan, target, snapshot)
    else:
        inputs.check_selection(plan, target, snapshot, profile=profile)
    report["trial"] = install.launch(work, report, snapshot)
    report["clock_finished"] = clock.sample()
    clock.check(report["clock_reference"], report["acquisition"], report["clock_acquired"], report["clock_finished"])
    report["completed"] = int(time.time())
    require(report["completed"] >= report["started"], "clock moved backwards")
    put(work / "observation.json", encode(report))


def main(action, *, profile=inputs.V035):
    os.umask(0o077)
    require(not any(os.environ.get(k) for k in (EARLIER_KEY, *KEYS.values(), "QLEISLI_KERNEL", "GITHUB_TOKEN"))
            and (action in ("plan", "fetch") or not os.environ.get("GH_TOKEN")),
            "unexpected credential or checker override")
    plan, rows = inputs.protected(profile=profile)
    if action == "run":
        run(plan, profile=profile)
        return
    outputs = inputs.prepare(action, plan, rows, profile=profile)
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        for name, value in outputs.items():
            print(f"{name}={value}", file=output)


if __name__ == "__main__":
    [_, command] = sys.argv
    main(command)
