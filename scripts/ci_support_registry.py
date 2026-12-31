"""Isolate only the support audit's Cargo inputs in a hosted smoke comparison.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

import ci_experiment_host
import ci_support_profile
import check_maintained_support as support
from check_distribution import clean_candidate, extract_checked, require
from check_qleisli_sources import inventory
from shadow_maintained_support import digest

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = re.compile(r"registry/cache/index\.crates\.io-[0-9a-f]+/([^/]+\.crate)")
INDEX = re.compile(r"registry/index/index\.crates\.io-[0-9a-f]+/(?:config\.json|\.cache/[a-zA-Z0-9_./+-]+)")


def seed(root, head, home, scratch, *, peer=None):
    """Fetch locked crates into scratch. Copy no build, source, credential or user config."""
    files, source = support.support_files(root, head)
    version = source["product_version"]
    pin = support.selected_pin(root, version)
    if peer is None:
        peer = support.fetch_companion(scratch, pin["commit"])
    package = scratch / "package"
    companion = scratch / "peer"
    linked, locks = support.capture_companion(peer, pin["commit"], package, version, files["Cargo.lock"].data)
    support.verify_locks(locks, pin["locks"])
    extract_checked(files, package)
    extract_checked(linked, companion)
    expected = {}
    env = dict(os.environ, CARGO_HOME=str(scratch / "fetch"))
    projects = [package, *(companion / path for path in support.WORKSPACES)]
    for project in projects:
        for crate in tomllib.loads((project / "Cargo.lock").read_text())["package"]:
            if "source" in crate:
                name = f"{crate['name']}-{crate['version']}.crate"
                require(crate["source"] == "registry+https://github.com/rust-lang/crates.io-index"
                        and expected.setdefault(name, crate["checksum"]) == crate["checksum"],
                        "unreviewed or conflicting Cargo dependency")
        subprocess.run(["cargo", "fetch", "--locked"], cwd=project, env=env, check=True)
    for part in ("cache", "index"):
        shutil.copytree(scratch / "fetch/registry" / part, home / "registry" / part)
    actual = inventory(home)
    require(archives(actual) == expected and expected, "primed archives differ from the locked closure")
    return actual


def archives(files):
    result = {}
    for path, sha in files.items():
        require(re.fullmatch("[0-9a-f]{64}", sha) and ".." not in path.split("/"), "invalid dependency entry")
        match = ARCHIVE.fullmatch(path)
        if match:
            require(match[1] not in result, "duplicate Cargo archive")
            result[match[1]] = sha
        else:
            require(INDEX.fullmatch(path), "unexpected support registry file")
    return result


def describe(context, selection, files):
    crates = archives(files)
    require((selection["state"] == "cold" and not files)
            or (selection["state"] == "primed" and crates and len(files) > len(crates)),
            "registry does not match the requested condition")
    return dict(context=context, selection=selection, files=files, sha256=digest(files),
                archives_sha256=digest(crates), archive_count=len(crates))


def verify(record, run, validation):
    profile = validation["support_profile"]
    change = validation["support_change"]
    require(profile in ("baseline", "opt0") and change["head"] == run["head_sha"],
            "unexpected support experiment")
    inputs = dict(support_registry=validation["support_registry"], support_case=change["case"],
                  support_base=change["base"], support_profile=profile)
    selected = ci_support_profile.conditions(inputs, run["head_sha"])
    require(selected is not None and bool(change["paths"])
            and change["diff_profile"] == ("docs" if change["case"] == "descriptive" else "full"),
            "invalid change category for support experiment")
    context = ci_experiment_host.identity(profile, run["head_sha"], run["id"], run["run_attempt"])
    expected = describe(context, selected, record["files"])
    require(digest(record) == digest(expected), "support registry is not bound to this run and selection")
    return {**selected, "files": len(record["files"]),
            **{k: record[k] for k in ("sha256", "archives_sha256", "archive_count")}}


def main(env):
    event = json.loads(Path(env["GITHUB_EVENT_PATH"]).read_bytes())
    head = clean_candidate(ROOT)["commit"]
    profile = ci_support_profile.select(env["GITHUB_EVENT_NAME"], event, head, env["GITHUB_REF"])
    selected = ci_support_profile.conditions(event["inputs"], head)
    require(selected and head == env["GITHUB_SHA"] and env["GITHUB_JOB"] == "check-qleisli"
            and env["GITHUB_REPOSITORY"] == event["repository"]["full_name"], "wrong registry experiment")
    context = ci_experiment_host.identity(profile, head, env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"])
    tmp = Path(env["RUNNER_TEMP"])
    home = tmp / "support-cargo"
    home.mkdir()
    if selected["state"] == "primed":
        with tempfile.TemporaryDirectory(dir=tmp) as scratch:
            seed(ROOT, head, home, Path(scratch))
    record = describe(context, selected, inventory(home))
    with (tmp / "support-registry.json").open("x") as output:
        json.dump(record, output, sort_keys=True, indent=2)
        output.write("\n")
    print(selected["state"], record["archive_count"], "locked archives", record["sha256"])


if __name__ == "__main__":
    main(os.environ)
