#!/usr/bin/env python3
"""Check the ordinary compiler and standalone qlirgo support dependency graphs (#823).

Both resolve the same registry dependencies. The compiler additionally
resolves qleisli-rinf-gmp and qleisli-gmp from its source tree.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
from pathlib import Path

ROOT = "qleisli"
SUPPORT = "qleisli-tooling"
WIDE = "qleisli-rinf-gmp"
BACKEND = "qleisli-gmp"


def resolved(metadata):
    """Map each resolved package to its source and the names of its resolved dependencies."""
    packages = {package["id"]: package for package in metadata["packages"]}
    graph = {}
    for node in metadata["resolve"]["nodes"]:
        package = packages[node["id"]]
        key = package["name"], package["version"]
        if key in graph:
            raise ValueError(f"duplicate resolved package {key}")
        graph[key] = dict(source=package["source"], features=sorted(node["features"]),
                          deps=sorted(packages[dependency["pkg"]]["name"] for dependency in node["deps"]))
    return graph


def problems(compiler, support):
    compiler, support = resolved(compiler), resolved(support)
    found = []
    if any(name in {WIDE, BACKEND} for name, _ in support):
        found.append("the support crate resolves a GMP crate")
    local = {name: (version, row) for (name, version), row in compiler.items() if row["source"] is None}
    if set(local) != {ROOT, WIDE, BACKEND}:
        return found + [f"the compiler's local crates are {sorted(local)}"]
    version = local[ROOT][0]
    base = {key: row for key, row in support.items() if row["source"] is not None}
    rest = {key: row for key, row in compiler.items() if row["source"] is not None}
    if rest != base:
        found.append("the compiler and support registry dependency graphs differ")
    support_root = support.get((SUPPORT, version))
    if (support_root is None or support_root["features"]
            or {key for key, row in support.items() if row["source"] is None} != {(SUPPORT, version)}):
        found.append("expected the same-version support root without features or local dependencies")
    elif local[ROOT][1]["deps"] != sorted(support_root["deps"] + [WIDE]):
        found.append("the compiler must add exactly qleisli-rinf-gmp to the support dependencies")
    if local[ROOT][1]["features"]:
        found.append("the ordinary compiler must resolve with no Cargo features")
    if local[WIDE] != (version, dict(source=None, features=[], deps=[BACKEND])):
        found.append("qleisli-rinf-gmp must depend only on qleisli-gmp, at the product version with no features")
    if local[BACKEND] != (version, dict(source=None, features=[], deps=[])):
        found.append("qleisli-gmp must have no Rust dependencies, at the product version with no features")
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True, help="`cargo metadata` of the ordinary compiler")
    parser.add_argument("--support", type=Path, required=True, help="`cargo metadata` of the staged support crate")
    args = parser.parse_args()
    try:
        found = problems(*(json.loads(path.read_text()) for path in (args.compiler, args.support)))
    except (OSError, ValueError, KeyError, TypeError, StopIteration) as error:
        parser.exit(1, f"wide dependency check failed: {error}\n")
    if found:
        parser.exit(1, "".join(f"wide dependency check failed: {problem}\n" for problem in found))
    print("The compiler resolves qleisli-rinf-gmp -> qleisli-gmp; the support crate has the same registry graph.")


if __name__ == "__main__":
    main()
