#!/usr/bin/env python3
"""Build the pinned qlirgo workspaces offline against the candidate support crate.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

from check_distribution import (DistributionError, File, digest, extract_checked, git, preview_log,
                                require, tracked_files, verify_extracted_source)
from check_qleisli_sources import PIN
from check_release_ready import COMMIT, SHA
from stage_qlirgo_support import (LOCAL_PAIR, LOCAL_SUPPORT, NAME, PAIRED_VERSIONS, REGISTRY, ROOT,
                                  SUPPORT_VERSIONS, support_files,
                                  verify_package, verify_v033_unix_pins)

WORKSPACES = ("rust/qlilint", "rust/qlifmt", "rust/qlidoc", ".")
TOOLS = ("qlirgo", "qlilint", "qlifmt", "qlidoc")


def support_pin(raw, version, *, local=False):
    config = tomllib.loads(raw.decode("utf-8"))
    pairs = config.get("support-pair")
    pin = pairs.get(version) if type(pairs) is dict else None
    require(version in (LOCAL_SUPPORT if local else SUPPORT_VERSIONS)
            and type(config.get("format")) is int and config["format"] == 1
            and type(pin) is dict and set(pin) == {"version", "commit", "linter", "locks"}
            and pin["version"] == version and pin["linter"] == "qlilint"
            and type(pin["commit"]) is str and COMMIT.fullmatch(pin["commit"]),
            "no exact support-linked companion pin")
    locks = pin["locks"]
    require(type(locks) is dict and set(locks) == set(WORKSPACES)
            and all(type(value) is str and SHA.fullmatch(value) for value in locks.values()),
            "the support pairing must pin all four original companion locks")
    return pin


def verify_locks(workspaces, expected):
    actual = {workspace: info["original_lock_sha256"] for workspace, info in workspaces.items()}
    require(actual == expected, "original companion workspace locks differ from the pairing pin")


def linked_manifest(text, workspace, version, package):
    section = "workspace.dependencies" if workspace == "." else "dependencies"
    expected = tomllib.loads(text)
    require("patch" not in expected and "replace" not in expected, f"{workspace}: unreviewed Cargo override")
    require(expected["package"]["version"] == version, f"{workspace}: companion and support versions differ")
    if version in LOCAL_PAIR:
        name = "qlirgo" if workspace == "." else Path(workspace).name + "-engine"
        require(expected["package"].get("name") == name and expected["package"].get("publish") is False,
                f"{workspace}: expected the unpublished {name} candidate")
    deps = expected["workspace"]["dependencies"] if workspace == "." else expected["dependencies"]
    pin = deps["qleisli"]
    old_package = "qleisli" if version == "0.3.1" else NAME
    approved_pin = f"={version}" if old_package == "qleisli" else dict(package=NAME, version=f"={version}")
    require(pin == approved_pin, f"{workspace}: companion dependency is not the exact reviewed package pin")
    deps["qleisli"] = dict(package=NAME, version=f"={version}", path=str(package))
    header = f"[{section}]\n"
    before, match, rest = text.partition(header)
    require(bool(match), f"{workspace}: missing {header.strip()} section")
    lines, sep, tail = rest.partition("\n[")
    replacement = f'qleisli = {{ package = "{NAME}", version = "={version}", path = {json.dumps(str(package))} }}'
    lines, changed = re.subn(r"^qleisli[ \t]*=.*$", lambda _: replacement, lines, flags=re.M)
    linked = before + match + lines + sep + tail
    require(changed == 1 and tomllib.loads(linked) == expected, f"{workspace}: linked manifest changed other inputs")
    return linked.encode(), old_package


def linked_lock(raw, old_package, version, support_lock):
    text = raw.decode()
    parsed = tomllib.loads(text)
    selected = [row for row in parsed["package"] if row["name"] == old_package]
    require(len(selected) == 1 and selected[0]["version"] == version, "missing the exact locked companion dependency")
    old = selected[0]
    if old_package == "qleisli" or "source" in old:
        require(old.get("source") == REGISTRY and re.fullmatch(r"[0-9a-f]{64}", old.get("checksum", "")),
                "missing the locked registry source and checksum")
    else:
        require("checksum" not in old, "local support lock contains a registry checksum")
    support_text = support_lock.decode()
    pinned = [row for row in tomllib.loads(support_text)["package"] if row["name"] == NAME]
    require(len(pinned) == 1 and pinned[0]["version"] == version and "source" not in pinned[0]
            and "checksum" not in pinned[0], "missing the captured local support package lock entry")
    support_block, = [block for block in support_text.split("[[package]]\n")[1:]
                      if block.startswith(f'name = "{NAME}"\n')]
    blocks = text.split("[[package]]\n")
    for index, block in enumerate(blocks[1:], 1):
        if block.startswith(f'name = "{old_package}"\n'):
            block = support_block.rstrip() + ("\n\n" if index < len(blocks) - 1 else "\n")
        blocks[index] = block.replace(f'\n "{old_package}",', f'\n "{NAME}",')
    linked = "[[package]]\n".join(blocks)
    old.clear()
    old.update(pinned[0])
    for row in parsed["package"]:
        if "dependencies" in row:
            row["dependencies"] = [NAME if dependency == old_package else dependency
                                   for dependency in row["dependencies"]]
    require(tomllib.loads(linked) == parsed, "linking changed an unrelated companion lock entry")
    return linked.encode()


def verify_resolution(metadata, package, version):
    require(not any(row["name"] == "qleisli" for row in metadata["packages"]),
            "Cargo resolved a Qleisli CLI crate")
    matches = [row for row in metadata["packages"] if row["name"] == NAME]
    require(len(matches) == 1, "Cargo did not resolve a unique support package")
    selected = matches[0]
    require(selected["version"] == version and selected["source"] is None
            and Path(selected["manifest_path"]).resolve() == package / "Cargo.toml"
            and [target["kind"] for target in selected["targets"]] == [["lib"]],
            "Cargo resolved different support package bytes or build targets")
    require(len(metadata["workspace_members"]) == 1, "expected an independent companion workspace")
    member = metadata["workspace_members"][0]
    nodes = [node for node in metadata["resolve"]["nodes"] if node["id"] == member]
    require(len(nodes) == 1 and any(dep["name"] == "qleisli" and dep["pkg"] == selected["id"]
                                    for dep in nodes[0]["deps"]),
            "companion did not link the verified package under its Qleisli alias")


def capture_companion(root, commit, package, version, support_lock):
    require(version in LOCAL_SUPPORT, "unsupported companion version")
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "supply an exact qlirgo commit SHA")
    resolved = git(root, "--no-replace-objects", "rev-parse", "--verify", f"{commit}^{{commit}}")
    require(resolved.strip().decode() == commit, "qlirgo selector must name a commit")
    files = tracked_files(root, commit)
    identities = {}
    for workspace in WORKSPACES:
        manifest = (Path(workspace) / "Cargo.toml").as_posix()
        lockfile = (Path(workspace) / "Cargo.lock").as_posix()
        original = files[lockfile].data
        if version in PAIRED_VERSIONS or version in LOCAL_PAIR:
            verify_v033_unix_pins(tomllib.loads(files[manifest].data.decode()), original, companion=workspace)
        edited, old_package = linked_manifest(files[manifest].data.decode(), workspace, version, package)
        lock = linked_lock(original, old_package, version, support_lock)
        if version in LOCAL_PAIR:
            require(lock == original, f"{workspace}: local linkage changed the candidate lock")
        identities[workspace] = dict(original_manifest_sha256=digest(files[manifest].data),
                                     linked_manifest_sha256=digest(edited), original_lock_sha256=digest(original),
                                     linked_lock_sha256=digest(lock))
        files[manifest] = File(edited, files[manifest].mode)
        files[lockfile] = File(lock, files[lockfile].mode)
    return files, identities


def test_workspace(companion, workspace, package, version, env, host, log):
    cwd = companion / workspace
    metadata = subprocess.check_output(
        ["cargo", "metadata", "--frozen", "--format-version=1", "--filter-platform", host], cwd=cwd, env=env,
    )
    verify_resolution(json.loads(metadata), package, version)
    print(f"Testing {workspace} with verified {NAME} {version}", flush=True)
    with log.open("xb") as output:
        result = subprocess.run(["cargo", "test", "--frozen"], cwd=cwd, env=env,
                                stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        preview_log(log, "companion test log")
    require(result.returncode == 0, f"{workspace}: companion tests failed")


def check(root, commit, companion_root, companion_commit, crate, kernel, work):
    files, source = support_files(root, commit)
    version = source["product_version"]
    if version in LOCAL_PAIR:
        reviewed = support_pin(git(root, "--no-replace-objects", "show", f"{commit}:{PIN}"), version, local=True)
        require(companion_commit == reviewed["commit"], "companion commit differs from the candidate pin")
    package_bytes = crate.read_bytes()
    packaged = verify_package(package_bytes, files, version)
    package, companion = work / "support", work / "companion"
    sources, workspaces = capture_companion(companion_root, companion_commit, package, version,
                                           packaged["Cargo.lock"].data)
    if version in LOCAL_PAIR:
        verify_locks(workspaces, reviewed["locks"])
    require(kernel.is_file(), "a compatible native Lean checker is required")
    kernel_sha = digest(kernel.read_bytes())
    work.mkdir()
    extract_checked(packaged, package)
    extract_checked(sources, companion)
    target = work / "target"
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), QLEISLI_KERNEL=str(kernel))
    rustc = subprocess.check_output(["rustc", "-vV"], env=env, text=True).strip()
    host = next(line.removeprefix("host: ") for line in rustc.splitlines() if line.startswith("host: "))
    for workspace in WORKSPACES:
        log = work / f"{Path(workspace).name or 'qlirgo'}.log"
        test_workspace(companion, workspace, package, version, env, host, log)
        workspaces[workspace]["test_log_sha256"] = digest(log.read_bytes())
        names = TOOLS if workspace == "." else (Path(workspace).name,)
        workspaces[workspace]["tools"] = {name: digest((target / "debug" / name).read_bytes()) for name in names}
    verify_extracted_source(packaged, package)
    verify_extracted_source(sources, companion)
    require(digest(kernel.read_bytes()) == kernel_sha, "native checker changed during companion testing")
    return dict(format="qleisli.qlirgo-support-local-check", version=1, product_version=version,
                source_commit=commit, source_tree=source["source_tree"], companion_commit=companion_commit,
                support_package_sha256=digest(package_bytes), kernel_sha256=kernel_sha, rustc=rustc,
                stdlib={name: digest(item.data) for name, item in sorted(packaged.items())
                        if name.startswith("stdlib/")}, workspaces=workspaces)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--companion-root", type=Path, required=True)
    parser.add_argument("--companion-commit", required=True)
    parser.add_argument("--crate", type=Path, required=True)
    parser.add_argument("--kernel", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True, help="new directory for build inputs, logs and receipt")
    args = parser.parse_args()
    try:
        work = args.work.resolve()
        result = check(args.root.resolve(), args.commit, args.companion_root.resolve(), args.companion_commit,
                       args.crate, args.kernel.resolve(), work)
        receipt = work / "receipt.json"
        receipt.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    except (DistributionError, OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"local qlirgo support check failed: {error}\n")
    print(receipt)


if __name__ == "__main__":
    main()
