#!/usr/bin/env python3
"""Check the compiler's resolved dependencies with and without the private wide build (#823).

The default build resolves no GMP crate. With wide-rinf-gmp the only additions are the two
local crates, qleisli -> qleisli-rinf-gmp -> qleisli-gmp, which have no dependencies of
their own, so the registry graph is the default build's.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
from pathlib import Path

ROOT = "qleisli"
WIDE = "qleisli-rinf-gmp"
BACKEND = "qleisli-gmp"
FEATURES = ["packaged-kernel", "wide-rinf-gmp"]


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


def problems(default, wide):
    default, wide = resolved(default), resolved(wide)
    found = []
    if any(name in {WIDE, BACKEND} for name, _ in default):
        found.append("the default build resolves a GMP crate")
    local = {name: (version, row) for (name, version), row in wide.items() if row["source"] is None}
    if set(local) != {ROOT, WIDE, BACKEND}:
        return found + [f"the wide build's local crates are {sorted(local)}"]
    version = local[ROOT][0]
    base = {key: row for key, row in default.items() if key[0] != ROOT}
    rest = {key: row for key, row in wide.items() if key[0] not in {ROOT, WIDE, BACKEND}}
    if rest != base:
        found.append("the wide build changes the registry dependency graph")
    plain = next((row for (name, _), row in default.items() if name == ROOT), None)
    if plain is None or plain["features"]:
        found.append("the default build must resolve the compiler without features")
    elif local[ROOT][1]["deps"] != sorted(plain["deps"] + [WIDE]):
        found.append("the wide feature must add exactly qleisli-rinf-gmp to the compiler")
    if local[ROOT][1]["features"] != FEATURES:
        found.append("the wide build must select exactly packaged-kernel and wide-rinf-gmp")
    if local[WIDE] != (version, dict(source=None, features=[], deps=[BACKEND])):
        found.append("qleisli-rinf-gmp must depend only on qleisli-gmp, at the product version")
    if local[BACKEND] != (version, dict(source=None, features=[], deps=[])):
        found.append("qleisli-gmp must have no Rust dependencies, at the product version")
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--default", type=Path, required=True, help="`cargo metadata` of the default build")
    parser.add_argument("--wide", type=Path, required=True, help="`cargo metadata --features wide-rinf-gmp`")
    args = parser.parse_args()
    try:
        found = problems(*(json.loads(path.read_text()) for path in (args.default, args.wide)))
    except (OSError, ValueError, KeyError, TypeError, StopIteration) as error:
        parser.exit(1, f"wide dependency check failed: {error}\n")
    if found:
        parser.exit(1, "".join(f"wide dependency check failed: {problem}\n" for problem in found))
    print("wide dependencies: default resolves no GMP crate; "
          "wide-rinf-gmp adds only qleisli-rinf-gmp -> qleisli-gmp")


if __name__ == "__main__":
    main()
