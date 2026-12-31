#!/usr/bin/env python3
"""Allow a paired smoke measurement only on an isolated, exact dispatch.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

EXPERIMENT_BRANCH = re.compile(r"refs/heads/codex/ci-shadow-[a-z0-9][a-z0-9-]*")


def conditions(inputs, head):
    """Only a complete explicit comparison can select a separate Cargo home."""
    state = inputs.get("support_registry", "unchanged")
    case = inputs.get("support_case", "none")
    base = inputs.get("support_base", "")
    if (state, case, base) == ("unchanged", "none", ""):
        return None
    if (state not in ("cold", "primed") or case not in ("source-proof", "descriptive")
            or not isinstance(base, str) or not re.fullmatch("[0-9a-f]{40}", base)
            or base in ("0"*40, head) or inputs.get("support_profile") not in ("baseline", "opt0")):
        raise ValueError("specify the registry, change category and distinct base for a support experiment")
    return dict(state=state, case=case, base=base)


def select(event_name, event, head, ref):
    inputs = event.get("inputs", {})
    if not isinstance(inputs, dict):
        raise ValueError("invalid support build inputs")
    profile = inputs.get("support_profile", "normal")
    expected = inputs.get("support_commit", "")
    conditions(inputs, head)
    if profile == "normal" and expected == "":
        return profile
    if (profile not in ("baseline", "opt0") or event_name != "workflow_dispatch"
            or event["repository"]["full_name"] != "MGYamada/Qleisli"
            or not EXPERIMENT_BRANCH.fullmatch(ref)
            or not re.fullmatch(r"[0-9a-f]{40}", head) or head != expected
            or any(inputs.get(key, "") != "" for key in ("pages_release", "completion_pr", "release_base"))):
        raise ValueError("support comparisons require a dedicated branch, exact commit and separate dispatch")
    return profile


def main(env):
    event = json.loads(Path(env["GITHUB_EVENT_PATH"]).read_bytes())
    head = subprocess.check_output(["git", "--no-replace-objects", "rev-parse", "HEAD"], text=True).strip()
    if head != env["GITHUB_SHA"] or event["repository"]["full_name"] != env["GITHUB_REPOSITORY"]:
        raise ValueError("support build checkout or repository mismatch")
    profile = select(env["GITHUB_EVENT_NAME"], event, head, env["GITHUB_REF"])
    if profile != "normal" and any(k.startswith("CARGO_PROFILE_RELEASE_")
                                   or k in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS") for k in env):
        raise ValueError("inherited support comparison compiler override")
    if profile != "normal":
        import ci_experiment_host
        ci_experiment_host.write(env, profile)
    with Path(env["GITHUB_OUTPUT"]).open("a", encoding="utf-8") as output:
        output.write(f"profile={profile}\n")
        selected = conditions(event.get("inputs", {}), head)
        if selected:
            output.write(f"registry={selected['state']}\n")
    print(f"Selected support profile {profile} for {head}")


if __name__ == "__main__":
    try:
        main(os.environ)
    except (ValueError, TypeError, KeyError, OSError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
