#!/usr/bin/env python3
"""Handle only the owner-dispatched v0.3.5 public download and native trial workflow.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_release_ready import require
import v034_inputs as hosted
from v034_transfer import digest, put
import v035_candidate as native
import v035_inputs as inputs
import v035_public as public
from v035_transfer import SECRET

WORKFLOW = hosted.REPO + "/.github/workflows/v035-public-qualification.yml@refs/heads/main"


def execute(action, plan, rows, plan_sha256, run_id):
    if action in ("plan", "fetch"):
        return inputs.prepare(action, plan, rows, published=True)
    if action == "audit":
        for target in plan["hosts"]:
            inputs.documents(plan, target, published=True)
        record = public.audit(plan, plan_sha256, run_id)
        put(Path(os.environ["RUNNER_TEMP"]) / "downloads.json", record)
        return dict(audit_sha256=digest(record))
    if action == "download":
        target, _, work = inputs.job(plan)
        inputs.documents(plan, target, published=True)
        public.acquire(plan, target, work, plan_sha256, run_id, os.environ["AUDIT_SHA256"])
        return {}
    require(action == "run", "unsupported public trial action")
    native.run(plan, published=True)
    return {}


def main(action):
    os.umask(0o077)
    env = os.environ
    require(not any(env.get(k) for k in (SECRET, "VERIFICATION_DER_BASE64", "QLEISLI_KERNEL", "GITHUB_TOKEN"))
            and (action in ("plan", "fetch") or not env.get("GH_TOKEN")),
            "unexpected credential, transfer or checker override")
    require(env["GITHUB_WORKFLOW_REF"] == WORKFLOW, "wrong public controller")
    plan, rows = inputs.protected(published=True)
    outputs = execute(action, plan, rows, env["PLAN_SHA256"], hosted.positive(int(env["GITHUB_RUN_ID"])))
    if outputs:
        with open(env["GITHUB_OUTPUT"], "a") as output:
            for name, value in outputs.items():
                print(f"{name}={value}", file=output)


if __name__ == "__main__":
    [_, command] = sys.argv
    main(command)
