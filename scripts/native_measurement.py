#!/usr/bin/env python3
"""Compare two fresh builds of the reviewed source companion on each native host.

The only accepted phase is measurement. There is no installer, signing,
activation or release path.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import re
import time

from check_distribution import clean_candidate
from check_qlirgo_support import support_pin, verify_locks
from check_qleisli_sources import PIN
from check_ratification_packet import exact_keys, json_object, read_file
from check_release_ready import COMMIT, SHA, digest, require
from macos_distribution import unsigned_inputs
import v034_inputs as hosted
from v034_native import platform_record
from native_companion import GNU, TARGETS, TOOLS, Pair, build, encode, native_host, pin

MODES = ("build-a", "build-b")
OBJECTS = ("controller", "base", "approval", "source", "tree", "companion", "companion_tree")
PLAN = {"format", "version", *OBJECTS, "challenge", "phase", "requirements_sha256", "support", "support_sha256",
        "environment_id", "branch_policy_id"}


def check_selection(plan, controller):
    require(type(plan["version"]) is int and plan["version"] == 1 and plan["controller"] == controller
            and all(type(plan[k]) is str and COMMIT.fullmatch(plan[k]) for k in OBJECTS)
            and re.fullmatch("[0-9a-f]{32}", plan["challenge"]) and SHA.fullmatch(plan["requirements_sha256"])
            and re.fullmatch("sha256:[0-9a-f]{64}", plan["support_sha256"]), "wrong measurement inputs")
    hosted.artifact(plan["support"])
    hosted.positive(plan["environment_id"])
    hosted.positive(plan["branch_policy_id"])


class Measurement:
    """The controller entry point selects the criteria module before reading the plan."""

    def __init__(self, criteria):
        require(criteria.PRODUCT_VERSION in ("0.3.5", "0.3.6"), "unsupported measurement version")
        self.criteria = criteria
        self.version = criteria.PRODUCT_VERSION
        self.label = "v" + self.version.replace(".", "")
        self.environment = f"qleisli-{self.label}-qualification"

    def dispatch(self, raw, expected, controller):
        require(len(raw) <= 4096 and digest(raw) == expected, "unexpected measurement plan")
        plan = json_object(raw, "native measurement plan")
        exact_keys(plan, PLAN, "measurement inputs")
        require(plan["format"] == f"qleisli.{self.label}-native-plan" and plan["phase"] == "measure",
                "wrong measurement inputs")
        check_selection(plan, controller)
        return plan

    def environment_identity(self, env):
        """Verify the owner and main-only policy and return their deployment identities."""
        route = "/environments/" + self.environment
        config = hosted.api(route)
        filters = hosted.api(route + "/deployment-branch-policies?per_page=100")
        reviewers = [rule for rule in config["protection_rules"] if rule["type"] == "required_reviewers"]
        require(config["name"] == self.environment
                and config["can_admins_bypass"] is False
                and config["deployment_branch_policy"]["protected_branches"] is False
                and config["deployment_branch_policy"]["custom_branch_policies"] is True
                and len(reviewers) == 1 and len(reviewers[0]["reviewers"]) == 1,
                "unreviewed qualification environment")
        reviewer = reviewers[0]["reviewers"][0]
        require(reviewer["type"] == "User" and reviewer["reviewer"]["login"] == env["GITHUB_ACTOR"]
                and str(hosted.positive(reviewer["reviewer"]["id"])) == env["GITHUB_ACTOR_ID"],
                "expected the repository owner as the only reviewer")
        require(hosted.positive(filters["total_count"]) == len(filters["branch_policies"]) == 1,
                "expected a single deployment branch")
        [policy] = filters["branch_policies"]
        require(policy["name"] == "main" and policy["type"] == "branch", "expected the reviewed main branch rule")
        return dict(environment_id=hosted.positive(config["id"]), branch_policy_id=hosted.positive(policy["id"]))

    def check_environment(self, plan, env):
        identity = self.environment_identity(env)
        require(all(identity[k] == plan[k] for k in identity), "unreviewed environment or deployment rule")

    def review(self, plan):
        self.check_environment(plan, os.environ)
        criteria = self.criteria
        scope = hosted.approved_scope(plan, criteria.check, criteria.APPROVAL, criteria.REQUIREMENTS, plan["companion"])
        targets = scope["distribution"]["required_targets"]
        require(len(targets) == len(TARGETS) and set(targets) == set(TARGETS), "incomplete approved host set")
        hosted.positive(scope["validation"]["push_run"])
        if self.version == "0.3.6":
            selected = scope["source_audit"]["support_input"]
            hosted.artifact(selected)
            require(encode(selected) == encode(plan["support"]), "different source audit artifact")
            require(scope["companion"]["tree"] == plan["companion_tree"]
                    and scope["companion"]["published"] is False, "expected the approved unpublished companion")
        path = f"release/v{self.version}-unsigned-macos.json"
        raw = hosted.git("show", plan["base"] + ":" + path)
        require(raw == read_file(hosted.CONTROLLER, path)
                and scope["macos_inputs"] == dict(path=path, sha256=digest(raw)), "different unsigned Mac inputs")
        for mac in unsigned_inputs(raw, self.version).values():
            require(mac["source_commit"] == plan["source"] and mac["source_tree"] == plan["tree"],
                    "Mac rehearsal differs from the approved candidate")
        return scope

    def compare(self, pair, platform, plan, target, locks):
        require(pair["source"] == plan["companion"] and pair["tree"] == plan["companion_tree"]
                and pair["upstream"] == plan["source"] and pair["target"] == target
                and pair["support_crate"]["sha256"] == plan["support_sha256"]
                and set(pair["executables"]) == set(TOOLS) and set(pair["graphs"]) == set(locks),
                "unbound companion build")
        verify_locks(pair["locks"], locks)
        command = ["cargo", "build", "--frozen", "--release"]
        require("release: 1.99.1" in pair["rustc"].splitlines() and f"host: {target}" in pair["rustc"].splitlines()
                and pair["cargo"].startswith("cargo 1.99.1 ") and pair["strip"] == "none"
                and pair["remap_root"] == f"/qleisli-{self.label}"
                and pair["commands"] == [[*command, "--bins"], [*command, "--example", "review_pair_trial"]],
                "unexpected native toolchain or build options")
        require(all(type(graph["packages"]) is int and graph["packages"] > 0
                    and re.fullmatch("sha256:[0-9a-f]{64}", graph["sha256"]) for graph in pair["graphs"].values()),
                "missing locked dependency graph")
        require(all(pair["locks"][name]["linked_lock_sha256"] == sha for name, sha in locks.items()),
                "linking changed a companion lock")
        images = [*pair["executables"].values(), pair["companion_asset"], pair["support_crate"], pair["reviewer"]]
        require(all(type(row["bytes"]) is int and row["bytes"] > 0 and re.fullmatch("sha256:[0-9a-f]{64}", row["sha256"])
                    for row in images) and len({row["sha256"] for row in images}) == len(images), "invalid build inventory")
        arch = "arm64" if target == "aarch64-apple-darwin" else "x86_64"
        require(platform["architecture"] == arch and platform["os"] and
                (platform["os"].startswith("Ubuntu 24.04") and platform["libc"] == "2.39"
                 and re.fullmatch("sha256:[0-9a-f]{64}", platform["baseline"]) and platform["libraries"] if target == GNU
                 else platform["os"].startswith("15.") and platform["build"] and platform["xcode"]),
                "unexpected host measurements")
        return dict(build_sha256=pin(encode(pair)), platform_sha256=pin(encode(platform)))

    def context(self, plan, run_id, target, mode):
        return dict(format=f"qleisli.{self.label}-native-measurement", version=1, release_authority=False,
                    target=target, mode=mode,
                    plan_sha256=os.environ["PLAN_SHA256"], run_id=run_id, attempt=1,
                    **{key: plan[key] for key in (*OBJECTS, "challenge", "requirements_sha256")})

    def compare_all(self, folder, plan, run_id):
        pin_record = support_pin(hosted.git("show", f"{plan['source']}:{PIN}"), self.version)
        require(pin_record["commit"] == plan["companion"], "unexpected companion commit")
        expected_dirs = {f"measurement-{self.label}-{target}-{mode}-{run_id}-1" for target in TARGETS for mode in MODES}
        require({p.name for p in folder.iterdir()} == expected_dirs,
                "require both measurements on all three hosts")
        results = {}
        for target in TARGETS:
            for mode in MODES:
                directory = folder / f"measurement-{self.label}-{target}-{mode}-{run_id}-1"
                require({p.name for p in directory.iterdir()} == {"observation.json"}, "unexpected measurement artifact")
                report = json_object(read_file(directory, "observation.json"), "measurement")
                start, end = report.pop("started"), report.pop("completed")
                pair, platform = report.pop("build"), report.pop("platform")
                require(encode(report) == encode(self.context(plan, run_id, target, mode)) and
                        type(start) is int and type(end) is int and 0 < start <= end, "unexpected measurement context")
                measured = self.compare(pair, platform, plan, target, pin_record["locks"])
                require(results.setdefault(target, measured) == measured, f"non-reproducible build or platform on {target}")
        return results

    def main(self, command):
        os.umask(0o077)
        env = os.environ
        plan = self.dispatch(*hosted.protected_dispatch())
        require(env["GITHUB_TRIGGERING_ACTOR"] == env["GITHUB_ACTOR"], "require the original operator")
        run_id = hosted.positive(int(env["GITHUB_RUN_ID"]))
        if command == "plan":
            self.review(plan)
            with open(env["GITHUB_OUTPUT"], "a") as output:
                for name in ("source", "companion"):
                    print(name + "=" + plan[name], file=output)
            return
        if command == "compare":
            results = self.compare_all(Path(env["RUNNER_TEMP"]) / "observations", plan, run_id)
            print(encode(dict(hosts=results, release_authority=False)).decode())
            return
        target, mode = env["TARGET"], env["MODE"]
        require(target in TARGETS and mode in MODES, "invalid host or measurement")
        native_host(target)
        work = Path(env["MEASURE"])
        pair = Pair(self.version, plan["companion"], plan["companion_tree"])
        if command == "fetch":
            self.review(plan)
            hosted.fetch_support(plan, work, pair.support)
            return
        require(command == "measure" and not any(env.get(key) for key in ("GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_KERNEL")),
                "expected an uncredentialed build without a checker override")
        require(work == work.resolve(strict=True) and work.stat().st_uid == os.getuid() != 0
                and work.stat().st_mode & 0o077 == 0 and {p.name for p in work.iterdir()} == {pair.support, "product"},
                "unexpected measurement directory")
        require(clean_candidate(work / "product") == dict(commit=plan["source"], tree=plan["tree"], clean=True),
                "unexpected platform probe source")
        report = self.context(plan, run_id, target, mode)
        report.update(started=int(time.time()), platform=platform_record(work, target))
        report["build"] = build(work, work / "product", hosted.CONTROLLER / "companion", Path(env["RUST_BIN"]),
                                dict(plan, target=target), pair)
        report["completed"] = int(time.time())
        require(report["completed"] >= report["started"], "clock moved backwards")
        with (work / "observation.json").open("xb") as output:
            output.write(encode(report))
