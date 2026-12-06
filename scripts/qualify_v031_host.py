"""Produce first-use evidence for a reviewed v0.3.1 host route.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

from check_distribution import clean_candidate
from check_qleisli_sources import qualification_inputs, qualified_tools, require_same_candidate
from check_ratification_packet import PacketError, json_object
from check_release_ready import SHA, Snapshot, digest, envelope, require, select_release_linux_checker, write_json
from check_v031_first_use import EXECUTION, PROJECT, SOURCE, check_first_use
from stable_readiness import approved_next_companion, approved_next_requirements, reviewed_next_scope

ROOT = Path(__file__).resolve().parents[1]
VERSION = "0.3.1"
JOB = "v031-companion-host"
ROUTES = {
    "linux-x86_64": dict(runner="ubuntu-24.04", os="Linux", machine="x86_64",
                         companion_target="x86_64-unknown-linux-musl", kernel="linux-gnu-archive"),
    "macos-arm64": dict(runner="macos-15", os="Darwin", machine="arm64",
                       companion_target="aarch64-apple-darwin", kernel="source"),
    "macos-x86_64": dict(runner="macos-15-intel", os="Darwin", machine="x86_64",
                        companion_target="x86_64-apple-darwin", kernel="source"),
}


def approved_routes(approved):
    routes = json_object(approved, "approved release requirements").get("host_routes")
    require(type(routes) is list and bool(routes)
            and all(type(route) is str and route in ROUTES for route in routes)
            and len(set(routes)) == len(routes), "missing, duplicate or unsupported approved v0.3.1 host routes")
    return {route: ROUTES[route] for route in routes}


def verify_host_receipts(directory, job, context, approved, stdlib, linux_checker, snapshot):
    require(job.get("result") == "success", "missing successful same-run v0.3.1 host qualification")
    routes = approved_routes(approved)
    suffix = f"-{context['commit']}-{context['attempt']}"
    names = {route: f"{JOB}-{route}{suffix}" for route in routes}
    require({path.name for path in directory.glob(f"{JOB}-*{suffix}")} == set(names.values()),
            "host receipts do not match the approved routes")
    candidate = dict(commit=context["commit"], tree=context["tree"], clean=True)
    hashes = {}
    expected_sources = {"Qlirgo.toml": digest(PROJECT.encode()), "src/main.qli": digest(SOURCE.encode())}
    for route, name in names.items():
        raw = snapshot.read(directory / name, "first-use.json")
        record = json_object(raw, f"{route} first use")
        envelope(record, "v031-host-first-use", {
            "product_version", "status", "context", "route", "gatekeeper", "pair", "first_use",
        })
        service = routes[route]
        assessment = "enabled" if service["os"] == "Darwin" else "not-applicable"
        require(record["status"] == "passed" and record["product_version"] == VERSION
                and record["context"] == context and record["route"] == route
                and record["gatekeeper"] == assessment, f"{route}: wrong qualification context or route")
        pair = record["pair"]
        require(pair["candidate"] == candidate, f"{route}: wrong candidate checkout")
        for key in ("crate_sha256", "companion_commit", "companion_lock_sha256", "linked_lock_sha256"):
            require(pair[key] == stdlib[key], f"{route}: wrong {key}")
        observed = record["first_use"]
        hashes_used = observed["executables_sha256"]
        require(hashes_used.keys() == {"qleisli", "qlirgo", "qleisli-kernel"}
                and all(type(value) is str and SHA.fullmatch(value) for value in hashes_used.values())
                and pair["tools"] == {"qlirgo": hashes_used["qlirgo"]}
                and pair["kernel_sha256"] == hashes_used["qleisli-kernel"],
                f"{route}: first-use executables differ from the qualified pair")
        if service["kernel"] == "linux-gnu-archive":
            require(hashes_used["qleisli-kernel"] == linux_checker, "Linux used a different distribution checker")
        require(observed["effective_std"] == stdlib["effective_std"]
                and observed["sources"] == expected_sources
                and type(observed["native_requests"]) is int and observed["native_requests"] > 0
                and observed["missing_checker"] == ["qleisli", "qlirgo"]
                and observed["execution"] == EXECUTION,
                f"{route}: incomplete first-use or bundled std evidence")
        hashes[route] = digest(raw)
    return hashes


def gatekeeper_status(route):
    require((platform.system(), platform.machine()) == (route["os"], route["machine"]),
            "qualification ran on a different OS or architecture")
    if route["os"] == "Linux":
        require(platform.libc_ver()[0] == "glibc", "the Linux GNU checker needs a glibc host")
        return "not-applicable"
    translated = subprocess.run(["/usr/sbin/sysctl", "-in", "sysctl.proc_translated"], capture_output=True, check=False)
    require(translated.stdout.strip() != b"1", "macOS route requires native execution")
    status = subprocess.run(["/usr/sbin/spctl", "--status"], capture_output=True, check=True)
    require((status.stdout + status.stderr).strip() == b"assessments enabled",
            "macOS source qualification requires Gatekeeper enabled")
    return "enabled"


def qualify(root, args, approved):
    require(args.route in approved_routes(approved), "host route is outside the approved v0.3.1 scope")
    candidate, context, crate = qualification_inputs(root, None, args.package_report)
    require(context is not None, "release host qualification requires hosted evidence context")
    pin = approved_next_companion(approved, dict(product_version=VERSION, commit=candidate["commit"],
                                                tree=candidate["tree"]))
    route = ROUTES[args.route]
    gatekeeper = gatekeeper_status(route)
    build_env = {key: value for key, value in os.environ.items() if key not in {"GH_TOKEN", "GITHUB_TOKEN"}}
    with tempfile.TemporaryDirectory(prefix="qleisli-v031-host-") as temporary:
        work = Path(temporary).resolve()
        if route["kernel"] == "source":
            require(args.native_evidence is None, "macOS qualification uses the source build")
            bundle = work / "native"
            subprocess.run([sys.executable, "scripts/package_lean_kernel.py", "--validation", "full",
                            "--output", str(bundle)], cwd=root, env=build_env, check=True)
            kernel = bundle / "bin" / "qleisli-kernel"
        else:
            require(args.native_evidence is not None, "Linux qualification needs the same-run GNU checker")
            kernel = work / "qleisli-kernel"
            select_release_linux_checker(root, args.native_evidence, kernel, os.environ)

        with qualified_tools(root, args.companion, kernel, crate, candidate, VERSION, pin, ("qlirgo",),
                             rust_target=route["companion_target"]) as (binaries, package, identity):
            if route["kernel"] == "source":
                target = work / "cli-target"
                subprocess.run(["cargo", "build", "--locked", "--bin", "qleisli", "--target-dir", str(target)],
                               cwd=root, env=build_env, check=True)
                cli = target / "debug" / "qleisli"
            else:
                prefix = work / "cli-prefix"
                subprocess.run(["cargo", "install", "--path", str(package), "--bin", "qleisli", "--locked",
                                "--root", str(prefix), "--target-dir", str(work / "cli-target")],
                               cwd=work, env=build_env, check=True)
                cli = prefix / "bin" / "qleisli"
            first_use = check_first_use(cli, binaries / "qlirgo", kernel, package / "stdlib")

    require(gatekeeper_status(route) == gatekeeper, "host assessment configuration changed")
    require_same_candidate(root, candidate, context)
    require(not args.output.resolve().is_relative_to(root), "write host evidence outside the candidate")
    write_json(args.output, dict(format="qleisli.v031-host-first-use", version=1, product_version=VERSION,
                                 status="passed", context=context, route=args.route, gatekeeper=gatekeeper,
                                 pair=identity, first_use=first_use))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--matrix", action="store_true")
    mode.add_argument("--route", choices=sorted(ROUTES))
    parser.add_argument("--companion", type=Path)
    parser.add_argument("--package-report", type=Path)
    parser.add_argument("--native-evidence", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        root = args.root.resolve()
        approved = approved_next_requirements(root, os.environ.get("RELEASE_TRUSTED_BASE"),
                                              os.environ.get("RELEASE_APPROVAL_COMMIT"))
        candidate = clean_candidate(root)
        reviewed_next_scope(root, candidate["commit"], approved, Snapshot())
        approved_next_companion(approved, dict(product_version=VERSION, commit=candidate["commit"],
                                               tree=candidate["tree"]))
        if args.matrix:
            print(json.dumps({"include": [dict(route=key, **route) for key, route in approved_routes(approved).items()]}))
        else:
            require(args.companion and args.package_report and args.output, "host qualification requires all candidate inputs")
            qualify(root, args, approved)
        return 0
    except (PacketError, OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        print(f"v0.3.1 host qualification: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
