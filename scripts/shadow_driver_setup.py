"""Overlap fresh compilation in a paired driver experiment only.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import time
import tomllib

from ci_runtime import run_task
from native_driver_bundle import require

SETUP = "qleisli_oracle_setup"
PACKAGES = {
    "lean-exact": "qleisli_exact_test", "lean-finite": "qleisli_finite_test",
    "lean-observation": "qleisli_observation_test", "lean-raw": "qleisli_raw_test",
    "lean-raw-completion": "raw_completion_test", "lean-branch-function": "branch_function_test",
}


def inputs(root):
    manifest = ('[package]\nname="' + SETUP + '"\nversion="0.0.0"\nedition="2024"\n'
                '[dependencies]\nqleisli={path=' + json.dumps(str(root)) + '}\n[lib]\npath="lib.rs"\n')
    return {"Cargo.toml": manifest.encode(), "lib.rs": b""}


def graph(root, directory, name, binary=None):
    """Remove exactly the standalone caller, retaining all transitive entries."""
    manifest = tomllib.loads((directory / "Cargo.toml").read_text())
    expected = dict(package=dict(name=name, version="0.0.0", edition="2024"),
                    dependencies={"qleisli": {"path": str(root)}})
    if binary is None:
        expected["lib"] = {"path": "lib.rs"}
    else:
        expected["bin"] = [dict(name=binary, path="main.rs")]
    require(manifest == expected, "different oracle manifest: " + name)
    lock = tomllib.loads((directory / "Cargo.lock").read_text())
    require(set(lock) == {"package", "version"} and lock["version"] == 4, "unknown oracle lock format")
    packages = lock["package"]
    clients = [p for p in packages if p["name"] == name]
    require(clients == [dict(name=name, version="0.0.0", dependencies=["qleisli"])],
            "unexpected oracle root: " + name)
    [library] = [p for p in packages if p["name"] == "qleisli"]
    source = tomllib.loads((root / "Cargo.toml").read_text())["package"]
    require(library["version"] == source["version"] and not {"source", "checksum"}.intersection(library),
            "the oracle must use this checkout")
    packages.remove(clients[0])
    return hashlib.sha256(json.dumps(lock, sort_keys=True).encode()).hexdigest()


def receipt(root, project):
    for name, data in inputs(root).items():
        require((project / name).read_bytes() == data, "changed setup input: " + name)
    return dict(graph_sha256=graph(root, project, SETUP),
                sha256={name: hashlib.sha256((project / name).read_bytes()).hexdigest()
                        for name in ("Cargo.toml", "Cargo.lock", "lib.rs")})


def verify(root, directory, clients, observed):
    """Every client still runs independently with its own archived inputs."""
    require(set(clients) == set(PACKAGES), "different Rust client inventory")
    require(receipt(root, directory / "dependency") == observed, "changed preparation inputs")
    for selector, name in PACKAGES.items():
        actual = graph(root, directory / selector / "trace", name, clients[selector])
        require(actual == observed["graph_sha256"], "different oracle dependencies: " + selector)


def overlap(root, directory, target, workers, environment, arm, build_drivers):
    """The timer and private target cover both compilations, including failures."""
    require(workers in (2, 4) and not any(target.iterdir()), "expected a fresh parallel build")
    started = time.monotonic()
    project = directory / "dependency"
    project.mkdir()
    for name, data in inputs(root).items():
        (project / name).write_bytes(data)
    # Build as a path dependency just as the six clients will. No test code,
    # oracle binary, selected result or external target is taken from setup.
    command = ["cargo", "build", "--offline", "--lib", "--jobs", str(workers - 1)]
    task = dict(id="oracle-dependencies", commands=[command])
    try:
        with ThreadPoolExecutor(max_workers=1) as pool:
            cargo = pool.submit(run_task, task, project, directory / task["id"], 900,
                                environment | {"CARGO_TARGET_DIR": str(target)})
            try:
                drivers = build_drivers()
            finally:
                arm["dependency_build"] = cargo.result()
        result = arm["dependency_build"]
        require(result["status"] == "passed" and len(result["commands"]) == 1,
                "Rust dependency build failed")
        execution = result["commands"][0]
        require(execution["status"] == "passed" and execution["executed_command"] == command
                and execution["exit_code"] == 0, "incomplete Rust dependency command")
        [library] = list((target / "debug/deps").glob("libqleisli-*.rlib"))
        require(library.is_file() and library.stat().st_size > 0, "missing compiled Qleisli library")
        arm["dependency_inputs"] = receipt(root, project)
        return drivers
    finally:
        arm["preparation_seconds"] = time.monotonic() - started
