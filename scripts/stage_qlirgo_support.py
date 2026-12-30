#!/usr/bin/env python3
"""Stage and verify the standalone qlirgo support crate from an exact Git commit.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import copy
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
GRAPH_PATHS = ("src/qrate_graph.rs", "src/qrate_graph")
PATHS = ("Cargo.toml", "Cargo.lock", f"{RECIPE}/lib.rs", f"{RECIPE}/README.md", *SHARED)
# The support crate never builds or locks the compiler's GMP dependency.
PACKAGED_FEATURES = {"packaged-kernel": []}
LEGACY_WIDE_FEATURE = "wide-rinf-gmp"
WIDE_CRATE = "qleisli-rinf-gmp"
GMP_CRATE = "qleisli-gmp"
WIDE_DEPENDENCY = {"path": "rinf-gmp/arithmetic"}
LEGACY_WIDE_FEATURES = PACKAGED_FEATURES | {
    LEGACY_WIDE_FEATURE: ["packaged-kernel", f"dep:{WIDE_CRATE}"],
}
WIDE_CFG = b"qleisli_wide_rinf_gmp"
GMP_MARKERS = (WIDE_CRATE, GMP_CRATE, 'links = "gmp"', "rinf-gmp/")
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
# An unreviewed version must not inherit the latest packaging or lock policy.
GRAPH_VERSIONS = ("0.3.4", "0.3.5")
PAIRED_VERSIONS = ("0.3.3", *GRAPH_VERSIONS)
SUPPORT_VERSIONS = ("0.3.1", "0.3.2", *PAIRED_VERSIONS)
# Allow local pre-publication packaging only. Host and release selectors
# keep their historical allowlists until separate qualification.
LOCAL_PAIR = ("0.3.5", "0.3.6")
LOCAL_GRAPH = (*GRAPH_VERSIONS, "0.3.6")
LOCAL_SUPPORT = (*SUPPORT_VERSIONS, "0.3.6")


def rehearsal_version(root=ROOT):
    """Select the package rehearsal from this checkout's compiler manifest."""
    package = tomllib.loads((root / "Cargo.toml").read_text(encoding="utf-8"))["package"]
    require(package["name"] == "qleisli" and package.get("publish") is False
            and package["version"] in PAIRED_VERSIONS, "unsupported compiler for the paired rehearsal")
    return package["version"]


def verify_v033_unix_pins(manifest, lock, *, companion=None):
    """Review the original lock before any local support-library substitution."""
    unix = manifest.get("target", {}).get("cfg(unix)", {}).get("dependencies", {})
    rustix = unix.get("rustix")
    require(isinstance(rustix, dict) and rustix.get("version") == "=1.1.6"
            and not {"path", "git", "registry", "workspace"} & rustix.keys(),
            "support pair needs the exact registry pin rustix =1.1.6")
    packages = tomllib.loads(lock.decode())["package"]

    def locked(name):
        rows = [row for row in packages if row["name"] == name]
        require(len(rows) == 1 and rows[0].get("source") == REGISTRY
                and re.fullmatch(r"[0-9a-f]{64}", rows[0].get("checksum", "")),
                f"expected one checksummed registry lock for {name}")
        return rows[0]["version"]

    require(locked("rustix") == "1.1.6", "support pair lock must resolve rustix 1.1.6")
    libc = locked("libc")
    require(re.fullmatch(r"(?:0|[1-9][0-9]*)(?:\.(?:0|[1-9][0-9]*)){2}", libc)
            and tuple(map(int, libc.split("."))) >= (0, 2, 182),
            "support pair requires libc 0.2.182 or later")
    version = manifest.get("package", {}).get("version")
    if version in LOCAL_PAIR:
        require(libc == "0.2.191", f"the v{version} support pair must lock libc 0.2.191")
    if companion is not None:
        declared = unix.get("libc")
        if companion == ".":
            require(declared == {"workspace": True}, "expected the inherited libc pin")
            declared = manifest["workspace"]["dependencies"].get("libc")
        require(declared == "=" + libc, f"{companion}: expected the exact locked libc pin")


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


def paired_feature(source):
    """Select the reviewed packaging feature of a current or retained compiler."""
    features = source.get("features", {})
    dependency = source.get("dependencies", {}).get(WIDE_CRATE)
    if features == PACKAGED_FEATURES and dependency == WIDE_DEPENDENCY:
        return "packaged-kernel"
    if features == LEGACY_WIDE_FEATURES and dependency == (WIDE_DEPENDENCY | {"optional": True}):
        return LEGACY_WIDE_FEATURE
    return None


def without_wide_build(source):
    """Drop the compiler's GMP dependency and packaging features."""
    features = source.get("features", {})
    require(paired_feature(source) is not None or
            (WIDE_CRATE not in source["dependencies"] and features in ({}, PACKAGED_FEATURES)),
            "review the compiler's features and wide dependency before staging the support crate")
    source = copy.deepcopy(source)
    source.pop("features", None)
    source["dependencies"].pop(WIDE_CRATE, None)
    return source


def support_manifest(source, version, *, declares_wide_cfg=False):
    source = without_wide_build(source)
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


def without_wide_lock(text, version):
    """Remove the two local GMP lock blocks and the compiler's dependency on them."""
    tables = tomllib.loads(text)["package"]
    if not any(entry["name"] in {WIDE_CRATE, GMP_CRATE} for entry in tables):
        return text
    local = [entry for entry in tables if "source" not in entry]
    require(local == [dict(name="qleisli", version=version, dependencies=[WIDE_CRATE, "rustix", "toml", "toml_edit"]),
                      dict(name=GMP_CRATE, version=version),
                      dict(name=WIDE_CRATE, version=version, dependencies=[GMP_CRATE])],
            "review the compiler's local lock graph before staging the support crate")
    header, *blocks = text.split("[[package]]\n")
    kept = [block for block in blocks
            if not block.startswith((f'name = "{GMP_CRATE}"\n', f'name = "{WIDE_CRATE}"\n'))]
    require(len(kept) == len(blocks) - 2 and kept[-1] == blocks[-1], "expected Cargo-generated GMP lock blocks")
    text = header + "".join("[[package]]\n" + block for block in kept)
    dependency = f'\n "{WIDE_CRATE}",'
    require(text.count(dependency) == 1, "expected one compiler dependency on the wide crate")
    text = text.replace(dependency, "")
    expected = [dict(entry) for entry in tables if entry["name"] not in {WIDE_CRATE, GMP_CRATE}]
    for entry in expected:
        if entry["name"] == "qleisli" and "source" not in entry:
            entry["dependencies"] = [name for name in entry["dependencies"] if name != WIDE_CRATE]
    require(tomllib.loads(text)["package"] == expected, "removing the GMP lock entries changed another entry")
    return text


def support_lock(lock, version):
    text = without_wide_lock(lock.decode(), version)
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
    manifest = tomllib.loads(captured["Cargo.toml"].data.decode())
    version = manifest["package"]["version"]
    require(manifest["package"]["name"] == "qleisli" and version in LOCAL_SUPPORT,
            "unsupported Qleisli product for the tooling crate")
    if version in PAIRED_VERSIONS or version in LOCAL_PAIR:
        require(manifest["package"].get("publish") is False, "expected an unpublished Qleisli CLI")
    paths = PATHS
    if version in LOCAL_GRAPH:
        captured.update(tracked_files(root, commit, paths=GRAPH_PATHS))
        paths += GRAPH_PATHS
    for path in paths:
        require(path in captured or any(name.startswith(path + "/") for name in captured),
                f"missing support crate input: {path}")
    std = tomllib.loads(captured["stdlib/Qlirgo.toml"].data.decode())
    require(std["qrate"]["version"] == version, "bundled std and support crate versions differ")
    tree = git(root, "--no-replace-objects", "rev-parse", "--verify", f"{commit}^{{tree}}").strip().decode()
    receipt = dict(format="qleisli.qlirgo-support-source", version=1, product_version=version,
                   package=NAME, source_commit=commit, source_tree=tree,
                   inputs={name: dict(sha256=digest(item.data), mode=item.mode)
                           for name, item in sorted(captured.items())})
    files = {name: item for name, item in captured.items() if not name.startswith(f"{RECIPE}/")}
    # src/lib.rs is not shared: the recipe's lib.rs replaces it and must not select the wide build.
    require(WIDE_CFG not in captured[f"{RECIPE}/lib.rs"].data, "the support crate root names the wide build")
    declares_wide_cfg = any(WIDE_CFG in item.data for name, item in files.items()
                            if name.endswith(".rs") and name != "src/lib.rs")
    files.update({"Cargo.toml": File(support_manifest(
                      manifest, version, declares_wide_cfg=declares_wide_cfg)),
                  "Cargo.lock": File(support_lock(captured["Cargo.lock"].data, version)),
                  "src/lib.rs": captured[f"{RECIPE}/lib.rs"], "README.md": captured[f"{RECIPE}/README.md"],
                  RECORD: File((json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode())})
    for name in ("Cargo.toml", "Cargo.lock"):
        text = files[name].data.decode()
        require(not any(marker in text for marker in GMP_MARKERS), f"the support crate's {name} names GMP")
    if version in PAIRED_VERSIONS or version in LOCAL_PAIR:
        verify_v033_unix_pins(manifest, captured["Cargo.lock"].data)
        verify_v033_unix_pins(tomllib.loads(files["Cargo.toml"].data.decode()), files["Cargo.lock"].data)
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
