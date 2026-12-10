#!/usr/bin/env python3
"""Stage the private GMP-enabled compiler from an exact Git commit.

The default stages only the compiler's build inputs. `--full-tree` stages every
tracked file, so the wide build's tests can read their fixtures.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
import json
from pathlib import Path
import re
import tomllib

from check_distribution import File, digest, extract_checked, git, require, tracked_files

ROOT = Path(__file__).resolve().parents[1]
ARITHMETIC = "rinf-gmp/arithmetic"
BACKEND = "rinf-gmp/backend"
ARITHMETIC_NAME = "qleisli-rinf-gmp"
BACKEND_NAME = "qleisli-gmp"
PATHS = ("Cargo.toml", "Cargo.lock", "build.rs", "README.crates.md", "LICENSE", "NOTICE",
         "src", "stdlib", "qcp/src/logical.rs", "qlt/src/permutation.rs", ARITHMETIC, BACKEND)


def compiler_manifest(original):
    text = original.decode()
    cargo = tomllib.loads(text)
    require(cargo["package"]["name"] == "qleisli" and cargo["package"]["publish"] is False,
            "expected the private compiler manifest")
    require(cargo["features"] == {"packaged-kernel": []}
            and cargo["dependencies"].keys() == {"toml", "toml_edit"}
            and cargo["lints"]["rust"]["unsafe_code"] == "forbid",
            "review the compiler manifest before injecting the private build feature")
    feature = 'packaged-kernel = []\n'
    dependency = '[dependencies]\n'
    require(text.count(feature) == text.count(dependency) == 1, "expected canonical Cargo sections")
    text = text.replace(feature, feature + f'wide-rinf-gmp = ["packaged-kernel", "dep:{ARITHMETIC_NAME}"]\n')
    text = text.replace(dependency, dependency +
                        f'{ARITHMETIC_NAME} = {{ path = "{ARITHMETIC}", optional = true }}\n')
    cargo["features"]["wide-rinf-gmp"] = ["packaged-kernel", f"dep:{ARITHMETIC_NAME}"]
    cargo["dependencies"][ARITHMETIC_NAME] = {"path": ARITHMETIC, "optional": True}
    require(tomllib.loads(text) == cargo, "compiler manifest projection changed another Cargo setting")
    return text.encode(), cargo["package"]["version"]


def compiler_lock(original, version):
    text = original.decode()
    cargo = tomllib.loads(text)
    packages = cargo["package"]
    local = [index for index, package in enumerate(packages) if "source" not in package]
    require(len(local) == 1, "expected only the compiler in the original local dependency graph")
    index = local[0]
    word_dependencies = ["rustix", "toml", "toml_edit"]
    require(packages[index] == dict(name="qleisli", version=version, dependencies=word_dependencies),
            "review the original compiler lock graph")
    require(not any(package["name"] in {ARITHMETIC_NAME, BACKEND_NAME} for package in packages),
            "the original lock already contains a compiler GMP package")
    header, *blocks = text.split("[[package]]")
    require(len(blocks) == len(packages) and blocks[index].count("dependencies = [\n") == 1,
            "expected canonical Cargo lock package blocks")
    blocks[index] = blocks[index].replace("dependencies = [\n",
                                          f'dependencies = [\n "{ARITHMETIC_NAME}",\n')
    blocks[index + 1:index + 1] = [
        f'\nname = "{BACKEND_NAME}"\nversion = "{version}"\n\n',
        f'\nname = "{ARITHMETIC_NAME}"\nversion = "{version}"\ndependencies = [\n "{BACKEND_NAME}",\n]\n\n',
    ]
    packages[index]["dependencies"] = [ARITHMETIC_NAME, *word_dependencies]
    packages[index + 1:index + 1] = [dict(name=BACKEND_NAME, version=version),
                                    dict(name=ARITHMETIC_NAME, version=version, dependencies=[BACKEND_NAME])]
    result = header + "".join("[[package]]" + block for block in blocks)
    require(tomllib.loads(result) == cargo, "compiler lock projection changed a registry dependency")
    return result.encode()


def stage(root, commit, destination, *, full_tree=False):
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "supply an exact Qleisli commit SHA")
    resolved = git(root, "--no-replace-objects", "rev-parse", "--verify", f"{commit}^{{commit}}")
    require(resolved.strip().decode() == commit, "compiler source selector must name a commit")
    files = tracked_files(root, commit, paths=() if full_tree else PATHS)
    for path in PATHS:
        require(path in files or any(name.startswith(path + "/") for name in files),
                f"missing compiler input: {path}")
    manifest, version = compiler_manifest(files["Cargo.toml"].data)
    lock = compiler_lock(files["Cargo.lock"].data, version)
    for directory, name, dependencies in ((ARITHMETIC, ARITHMETIC_NAME, {BACKEND_NAME: {"path": "../backend"}}),
                                           (BACKEND, BACKEND_NAME, {})):
        child = tomllib.loads(files[f"{directory}/Cargo.toml"].data.decode())
        require(child["package"]["name"] == name and child["package"]["version"] == version
                and child["package"]["publish"] is False and child.get("dependencies", {}) == dependencies
                and "default" not in child.get("features", {}), "review the private GMP Cargo dependencies")
    tree = git(root, "--no-replace-objects", "rev-parse", "--verify", f"{commit}^{{tree}}").strip().decode()
    files["Cargo.toml"] = File(manifest)
    files["Cargo.lock"] = File(lock)
    extract_checked(files, destination)
    return dict(format="qleisli.wide-cli-source", version=1, product_version=version,
                source_commit=commit, source_tree=tree, manifest_sha256=digest(manifest), lock_sha256=digest(lock),
                full_tree=full_tree)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--full-tree", action="store_true", help="stage every tracked file, for tests")
    parser.add_argument("path", type=Path, help="new compiler build directory")
    args = parser.parse_args()
    try:
        result = stage(args.root.resolve(), args.commit, args.path, full_tree=args.full_tree)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"wide CLI staging failed: {error}\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
