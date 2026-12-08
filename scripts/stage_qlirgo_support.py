#!/usr/bin/env python3
"""Stage and verify the standalone qlirgo support crate from an exact Git commit.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import io
import json
from pathlib import Path
import re
import tomllib

from check_distribution import (DistributionError, File, compare_files, digest,
                                extract_checked, git, read_archive, require, tracked_files)

ROOT = Path(__file__).resolve().parents[1]
NAME = "qleisli-tooling"
RECIPE = f"packaging/{NAME}"
RECORD = "qleisli-tooling-source.json"
SHARED = (
    "src/contract", "src/edition.rs", "src/exact_scalar.rs", "src/frontend", "src/interchange",
    "src/interop", "src/ir", "src/ir.rs", "src/sim", "src/sim.rs", "src/bin/qleisli/digest.rs",
    "stdlib/Qlirgo.toml", "stdlib/src", "LICENSE", "NOTICE",
)
PATHS = ("Cargo.toml", "Cargo.lock", f"{RECIPE}/lib.rs", f"{RECIPE}/README.md", *SHARED)


def dependency_lines(name, dependencies, expected):
    require(dependencies.keys() == expected, f"review the support crate's dependency boundary: {name}")
    lines = []
    for package, spec in sorted(dependencies.items()):
        spec = {"version": spec} if type(spec) is str else spec
        require(type(spec) is dict and spec.keys() <= {"version", "features", "default-features"}
                and type(spec.get("version")) is str and spec["version"].startswith("="),
                f"support dependency must be an exact registry version: {package}")
        values = ", ".join(f"{key} = {json.dumps(value)}" for key, value in sorted(spec.items()))
        lines.append(f"{package} = {{ {values} }}")
    return lines


def support_manifest(source, version, *, declares_wide_cfg=False):
    require(source["target"].keys() == {"cfg(unix)"}, "review support crate target dependencies")
    dependencies = dependency_lines("dependencies", source["dependencies"], {"toml", "toml_edit"})
    unix = dependency_lines("cfg(unix)", source["target"]["cfg(unix)"]["dependencies"], {"rustix"})
    package = source["package"]
    cfgs = ["cfg(qleisli_native_tests)"]
    if declares_wide_cfg:
        cfgs.append("cfg(qleisli_wide_rinf_gmp)")
    lines = [
        "[package]", f'name = "{NAME}"', f'version = "{version}"',
        f'edition = {json.dumps(package["edition"])}', f'rust-version = {json.dumps(package["rust-version"])}',
        'license = "Apache-2.0"', 'repository = "https://github.com/MGYamada/Qleisli"',
        'description = "Shared Qleisli frontend and native checker client for qlirgo"',
        'readme = "README.md"',
        f'include = ["/src/**", "/stdlib/**", "/LICENSE", "/NOTICE", "/README.md", "/{RECORD}"]',
        "autobins = false", "autoexamples = false", "autotests = false", "autobenches = false",
        "autolib = false", "build = false", "", "[lib]", 'name = "qleisli_tooling"',
        'path = "src/lib.rs"', "test = false", "doctest = false", "", "[dependencies]", *dependencies,
        "", "[target.'cfg(unix)'.dependencies]", *unix, "", "[lints.rust]", 'unsafe_code = "forbid"',
        f'unexpected_cfgs = {{ level = "warn", priority = 0, check-cfg = {json.dumps(cfgs)} }}', "",
    ]
    return "\n".join(lines).encode()


def support_lock(lock, version):
    text = lock.decode()
    tables = tomllib.loads(text)["package"]
    local = [entry for entry in tables if "source" not in entry]
    require(len(local) == 1 and local[0].get("name") == "qleisli" and local[0].get("version") == version
            and "checksum" not in local[0], "expected exactly the pinned local Qleisli lock entry")
    require(not any(entry["name"] == NAME for entry in tables), "support crate already present in compiler lock")
    needle = '\nname = "qleisli"\n'
    require(text.count(needle) == 1, "Qleisli lock entry is not the Cargo-generated form")
    return text.replace(needle, f'\nname = "{NAME}"\n').encode()


def support_files(root, commit):
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "supply an exact Qleisli commit SHA")
    resolved = git(root, "--no-replace-objects", "rev-parse", "--verify", f"{commit}^{{commit}}")
    require(resolved.strip().decode() == commit, "support source selector must name a commit")
    captured = tracked_files(root, commit, paths=PATHS)
    for path in PATHS:
        require(path in captured or any(name.startswith(path + "/") for name in captured),
                f"missing support crate input: {path}")
    manifest = tomllib.loads(captured["Cargo.toml"].data.decode())
    version = manifest["package"]["version"]
    require(manifest["package"]["name"] == "qleisli" and re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version),
            "expected a Qleisli product version")
    std = tomllib.loads(captured["stdlib/Qlirgo.toml"].data.decode())
    require(std["qrate"]["version"] == version, "bundled std and support crate versions differ")
    tree = git(root, "--no-replace-objects", "rev-parse", "--verify", f"{commit}^{{tree}}").strip().decode()
    receipt = dict(format="qleisli.qlirgo-support-source", version=1, product_version=version,
                   package=NAME, source_commit=commit, source_tree=tree,
                   inputs={name: dict(sha256=digest(item.data), mode=item.mode)
                           for name, item in sorted(captured.items())})
    files = {name: item for name, item in captured.items() if not name.startswith(f"{RECIPE}/")}
    execution = captured.get("src/interchange/hierarchical/execution.rs")
    declares_wide_cfg = execution is not None and b"#[cfg(qleisli_wide_rinf_gmp)]" in execution.data
    files.update({"Cargo.toml": File(support_manifest(
                      manifest, version, declares_wide_cfg=declares_wide_cfg)),
                  "Cargo.lock": File(support_lock(captured["Cargo.lock"].data, version)),
                  "src/lib.rs": captured[f"{RECIPE}/lib.rs"], "README.md": captured[f"{RECIPE}/README.md"],
                  RECORD: File((json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode())})
    return files, receipt


def verify_package(crate_bytes, files, version):
    received = read_archive(io.BytesIO(crate_bytes), prefix=f"{NAME}-{version}")
    normalized = tomllib.loads(received["Cargo.toml"].data.decode())
    expected = dict(files)
    original = expected.pop("Cargo.toml")
    expected["Cargo.toml.orig"] = original
    compare_files({name: item for name, item in received.items() if name != "Cargo.toml"}, expected)
    require(normalized == tomllib.loads(original.data.decode()), "Cargo changed the support package interface")
    return received


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("stage", "verify"))
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--commit", required=True)
    parser.add_argument("path", type=Path, help="new staging directory or Cargo package to verify")
    args = parser.parse_args()
    try:
        files, receipt = support_files(args.root.resolve(), args.commit)
        if args.operation == "stage":
            extract_checked(files, args.path)
        else:
            crate_bytes = args.path.read_bytes()
            verify_package(crate_bytes, files, receipt["product_version"])
            receipt["package_sha256"] = digest(crate_bytes)
    except (DistributionError, OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"qlirgo support crate {args.operation} failed: {error}\n")
    print(json.dumps({key: value for key, value in receipt.items() if key != "inputs"}, sort_keys=True))


if __name__ == "__main__":
    main()
