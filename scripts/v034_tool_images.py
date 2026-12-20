"""Check the four qlirgo executables against the selected host and layout.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from pathlib import Path

import audit_linux_native as elf
import audit_macos_native as macho
from check_release_ready import require
from v034_companion import GNU, TOOLS, identity, pin
from v034_transfer import digest, read


def linux_image(path, policy, *, static=False):
    image = elf.parse_elf(elf.run("readelf", "--wide", "--file-header", "--program-headers", "--dynamic",
                                  path, cwd=path.parent))
    if static:
        require(image["kind"] in {"DYN", "EXEC"} and not any(image[k] for k in (
            "interpreter", "soname", "runpath", "needed")), "unexpected dynamic dependency in static bundle")
        return dict(declared=image, startup={})
    require(image["kind"] in {"DYN", "EXEC"} and image["interpreter"] == [policy["interpreter"]]
            and not image["soname"] and not image["runpath"] and image["needed"]
            and set(image["needed"]) <= set(policy["os_libraries"]), "unexpected qlirgo ELF dependency")
    loader = Path(policy["interpreter"])
    elf.bound_os_file(elf.LOADER_NAME, loader, policy["os_libraries"])
    startup = elf.parse_startup(elf.run(loader, "--list", path, cwd=path.parent, trace_loader=True))
    require({elf.LOADER_NAME, *image["needed"]} <= startup.keys(), "incomplete qlirgo startup dependencies")
    resolved = {k: elf.bound_os_file(k, v, policy["os_libraries"]) for k, v in startup.items()}
    return dict(declared=image, startup=resolved)


def mac_image(path, target, closure):
    from v034_macos import DIRECT
    policy = dict(os_libraries=DIRECT, minimum_macos="15.0", gmp=None)
    image = macho.inspect(path, target, "EXECUTE")
    edges = macho.resolved_edges(path.name, image, policy)
    require({macho.DYLD, "/usr/lib/libSystem.B.dylib"} <= {e["resolved"] for e in edges},
            "missing native dyld or libSystem")
    for edge in edges:
        edge["uuid"] = closure[edge["resolved"]]["uuid"]
    return dict(declared=image, os_dependencies=edges)


def audit(work, report, tests, *, tools):
    target = report["target"]
    expected = report["build"]["executables"]
    require(set(expected) == set(TOOLS) == {f.name for f in tools.iterdir()}, "wrong tools")
    if target == GNU:
        raw = read(work / "baseline.json")
        require(pin(raw) == report["platform"]["baseline"], "changed platform policy")
        policy = elf.read_policy(raw, digest(raw))
        require(policy["gmp"] is None and policy["os_libraries"] == report["platform"]["libraries"],
                "unexpected platform libraries")
    records = {}
    for name in sorted(TOOLS):
        path = tools / name
        require(identity(read(path)) == expected[name], "changed companion executable")
        static = report["acquisition"]["route"] == "prebuilt"
        records[name] = (linux_image(path, policy, static=static) if target == GNU
                         else mac_image(path, target, tests["os_libraries"]))
        require(identity(read(path)) == expected[name], "image changed during inspection")
    return records
