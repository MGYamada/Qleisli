#!/usr/bin/env python3
"""Run the public trial selected by a versioned, owner-dispatched entry point.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_release_ready import require
import v034_inputs as hosted
from v034_transfer import SECRET as EARLIER_KEY, digest, put
import v035_candidate as native
import v035_inputs as inputs
from v035_transfer import KEYS


def execute(action, plan, rows, plan_sha256, run_id, *, profile=inputs.V035):
    profile.stage(True)
    public = profile.publication
    if action in ("plan", "fetch"):
        return inputs.prepare(action, plan, rows, published=True, profile=profile)
    if action == "audit":
        for target in plan["hosts"]:
            inputs.documents(plan, target, published=True, profile=profile)
        record = public.audit(plan, plan_sha256, run_id)
        put(Path(os.environ["RUNNER_TEMP"]) / "downloads.json", record)
        return dict(audit_sha256=digest(record))
    if action == "download":
        target, _, work = inputs.job(plan)
        inputs.documents(plan, target, published=True, profile=profile)
        public.acquire(plan, target, work, plan_sha256, run_id, os.environ["AUDIT_SHA256"])
        return {}
    require(action == "run", "unsupported public trial action")
    native.run(plan, published=True, profile=profile)
    return {}


def main(action, *, profile=inputs.V035):
    os.umask(0o077)
    env = os.environ
    blocked = (EARLIER_KEY, *KEYS.values(), "VERIFICATION_DER_BASE64", "QLEISLI_KERNEL", "GITHUB_TOKEN")
    require(not any(env.get(k) for k in blocked)
            and (action in ("plan", "fetch") or not env.get("GH_TOKEN")),
            "unexpected credential, transfer or checker override")
    workflow = f"{hosted.REPO}/.github/workflows/{profile.label}-public-qualification.yml@refs/heads/main"
    require(env["GITHUB_WORKFLOW_REF"] == workflow, "wrong public controller")
    plan, rows = inputs.protected(published=True, profile=profile)
    outputs = execute(action, plan, rows, env["PLAN_SHA256"], hosted.positive(int(env["GITHUB_RUN_ID"])),
                      profile=profile)
    if outputs:
        with open(env["GITHUB_OUTPUT"], "a") as output:
            for name, value in outputs.items():
                print(f"{name}={value}", file=output)


if __name__ == "__main__":
    [_, command] = sys.argv
    main(command)
