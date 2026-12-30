#!/usr/bin/env python3
"""Validate the frozen three-source intake and finite QLI translation semantics.

No upstream frameworks are imported or executed. Reference states are computed
from mathematical contracts, independently of QLI lowering, IR and simulation.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import cmath
import datetime
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tomllib
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "corpus"
APPROVED = {
    "quantum_katas": ("microsoft/QuantumKatas", "MIT"),
    "qualtran": ("quantumlib/Qualtran", "Apache-2.0"),
    "pennylane_demos": ("PennyLaneAI/demos", "Apache-2.0"),
}
TOLERANCE = 1e-11
IMPORTS = """use std::state::init0;

use std::gate::x;
use std::gate::t;
use std::gate::cnot;



"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def local(base, relative):
    path = (base / relative).resolve()
    require(path.is_relative_to(base.resolve()), f"path escapes intake: {relative}")
    return path


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_attribution(source, text):
    if source == "quantum_katas":
        require("Copyright (c) Microsoft Corporation" in text, "lost Microsoft attribution")
    elif source == "qualtran":
        require("Google LLC" in text, "lost Google attribution")
    elif source == "pennylane_demos":
        require(re.search(r"(?m)^// Upstream authors? \(repository usernames?\): \S", text),
                "lost PennyLane attribution")
    else:
        raise ValueError("unapproved attribution source")


def migration_json(path):
    def unique_fields(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "duplicate migration JSON field: " + key)
            result[key] = value
        return result
    return json.loads(path.read_text(), object_pairs_hook=unique_fields)


def unique_strings(value):
    return (isinstance(value, list) and all(isinstance(v, str) and v for v in value)
            and len(set(value)) == len(value))


def migrated_sources(corpus, paths, expected, *, source_paths=None):
    """Advance current identities without rewriting historical authoring records."""
    require(unique_strings(paths), "invalid/duplicate source migration")
    resolved = {local(corpus, p) for p in paths}
    require(len(resolved) == len(paths), "duplicate source migration path")
    require(resolved ==
            {p.resolve() for p in (corpus / "migrations").rglob("migration.json")},
            "unrecorded source migration")
    current = dict(expected)
    locations = {source: local(corpus, source) for source in expected}
    for name in paths:
        path = local(corpus, name)
        require(path.is_relative_to((corpus / "migrations").resolve()), "wrong migration directory")
        data = migration_json(path)
        fields = {"format", "kind", "issue", "project_version", "created_utc",
                  "context", "projects", "files", "observations"}
        require(isinstance(data, dict) and set(data) in (fields, fields | {"source_selection"}),
                "unknown migration fields")
        snapshot = "source_selection" in data
        require(not snapshot or data["source_selection"] == "snapshot",
                "unknown migration source selection")
        require(type(data["format"]) is int and data["format"] == 1 and
                data["kind"] == "explicit-source-migration", "unknown source migration format")
        require(type(data["issue"]) is int and data["issue"] > 0 and
                all(isinstance(data[k], str) and data[k].strip()
                    for k in ("project_version", "created_utc", "context")), "missing migration context")
        projects = data["projects"]
        require(unique_strings(projects) and projects
                and set(projects) <= {str(Path(p).parent) for p in current}, "unknown/duplicate migrated project")
        files = data["files"]
        required = {p for p in current if str(Path(p).parent) in projects}
        require(isinstance(files, dict) and set(files) == required, "incomplete migration project snapshots")
        base = path.parent / "sources"
        require(base.resolve().is_relative_to(corpus.resolve()),
                "migration snapshot root escapes intake")
        require({str(p.relative_to(base)) for p in base.rglob("*.qli")} == required,
                "migration snapshot inventory changed")
        for source, record in files.items():
            require(isinstance(record, dict) and set(record) == {"before", "after"}, "unknown migration source fields")
            require(all(isinstance(record[k], str) and re.fullmatch(r"[0-9a-f]{64}", record[k])
                        for k in ("before", "after")), "invalid migration source hash")
            require(record["before"] == current[source], "stale migration predecessor: " + source)
            require(sha256(local(base, source)) == record["after"], "migration snapshot changed: " + source)
            if snapshot:
                require(sha256(locations[source]) == record["before"],
                        "selected migration predecessor changed: " + source)
                locations[source] = local(base, source)
            else:
                locations[source] = local(corpus, source)
            current[source] = record["after"]
        observations = data["observations"]
        require(unique_strings(observations) and observations,
                "missing/duplicate migration observations")
        require(len({local(path.parent, name) for name in observations}) == len(observations),
                "duplicate migration observation path")
        for name in observations:
            observation = migration_json(local(path.parent, name))
            require(isinstance(observation, dict) and observation.get("sources") ==
                    {source: record["after"] for source, record in files.items()},
                    "migration observation source identity mismatch")
            results = observation.get("results")
            require(isinstance(results, list) and len(results) == len(projects) and
                    all(isinstance(r, dict) and isinstance(r.get("project"), str) for r in results) and
                    {r.get("project") for r in results} == set(projects), "incomplete migration observations")
            for result in results:
                require(isinstance(result.get("argv"), list) and result["argv"] and
                        all(isinstance(a, str) for a in result["argv"]) and
                        isinstance(result.get("cwd"), str) and result["cwd"] and
                        isinstance(result.get("stdout"), str) and isinstance(result.get("stderr"), str) and
                        type(result.get("exit_code")) is int, "missing migration command observation")
                output = json.loads(result["stdout"])
                require(isinstance(output, dict) and output.get("outcome") in ("ok", "error") and
                        (result["exit_code"] == 0) == (output["outcome"] == "ok"), "contradictory migration observation")
    if source_paths is not None:
        source_paths.update(locations)
    return current


def semantic_fault_cases(corpus=CORPUS):
    """Append new cases without rewriting manifests bound by past migrations."""
    baseline = migration_json(corpus / "semantic_faults/manifest.json")
    require(baseline["format"] == 1, "unsupported semantic fault format")
    manifest = migration_json(corpus / "manifest.json")
    cases = baseline["cases"] + manifest.get("additional_semantic_faults", [])
    require(len({case["id"] for case in cases}) == len(cases), "duplicate semantic fault ID")
    return cases


def check_manifest(corpus=CORPUS):
    manifest = json.loads((corpus / "manifest.json").read_text())
    require(manifest["format"] == 1, "unsupported corpus format")
    require({s["id"] for s in manifest["sources"]} == set(APPROVED), "closed source set changed")
    require(len(manifest["sources"]) == 3, "duplicate source")
    require((corpus / manifest["policy"]).is_file(), "missing adopted policy")
    inventoried = set()
    by_source = {}
    for source in manifest["sources"]:
        key = source["id"]
        require((source["repository"], source["license"]) == APPROVED[key], f"unapproved source/license: {key}")
        require(len(source["commit"]) == 40 and all(c in "0123456789abcdef" for c in source["commit"]), "unpinned source")
        paths = set()
        for entry in source["files"]:
            path = local(corpus, entry["local"])
            require(path.is_relative_to(corpus.resolve() / "upstream" / key), "wrong source directory")
            require(entry["path"] not in paths and path not in inventoried, "duplicate upstream file")
            paths.add(entry["path"])
            inventoried.add(path)
            require(sha256(path) == entry["sha256"], f"upstream hash mismatch: {entry['local']}")
        require("LICENSE" in paths and "README.md" in paths, f"missing license/permission record: {key}")
        by_source[key] = source
    actual = {p.resolve() for p in (corpus / "upstream").rglob("*") if p.is_file() and p.name != ".DS_Store"}
    require(actual == inventoried, "unrecorded or missing upstream file")
    ids = set()
    for case in manifest["cases"]:
        require(case["id"] not in ids, "duplicate case")
        ids.add(case["id"])
        source = by_source[case["source"]]
        require(case["license"] == source["license"], "translation license mismatch")
        require(case["upstream_path"] in {f["path"] for f in source["files"]}, "missing original source")
        require(bool(case["contract"]) and bool(case["limitations"]) and bool(case["symbol"]), "missing translation contract")
        project = local(corpus, case["project"])
        require(project.is_relative_to(corpus.resolve() / case["source"]), "wrong translation directory")
        for name in ["main.qli", "kernel.qli"]:
            text = (project / name).read_text()
            require(f"SPDX-License-Identifier: {case['license']}" in text, f"missing license: {case['id']}/{name}")
            require(f"/{source['commit']}/{case['upstream_path']}" in text, "missing pinned source attribution")
            require("translation/modifications" in text, "missing modification notice")
            check_attribution(case["source"], text)
        require((project / "README.md").is_file(), "missing case explanation")
    # Coverage follows the reviewed manifest, not a duplicated release total.
    require({c["source"] for c in manifest["cases"]} == set(APPROVED), "approved source coverage changed")
    projects = {str(p.parent.relative_to(corpus)) for key in APPROVED for p in (corpus / key).rglob("main.qli")}
    require(projects == {c["project"] for c in manifest["cases"]}, "unrecorded project")
    # Sized authoring experiments reuse the same frozen inputs, with a distinct
    # execution path; they do not silently increase the finite production cases.
    sized = manifest.get("sized_experiments", [])
    sized_sources = set()
    for case in sized:
        require(case["id"] not in ids, "duplicate sized case")
        ids.add(case["id"])
        require(case["source"] in by_source, "unapproved sized source")
        source = by_source[case["source"]]
        require(case["license"] == source["license"], "sized translation license mismatch")
        require(case["upstream_path"] in {f["path"] for f in source["files"]}, "missing sized original")
        require(case["status"] == "experimental-source-path" and bool(case["contract"]) and
                bool(case["limitations"]), "missing sized scope")
        path = local(corpus, case["file"])
        require(path.is_relative_to((corpus / "sized").resolve()) and path not in sized_sources,
                "duplicate or misplaced sized source")
        sized_sources.add(path)
        require(sha256(path) == case["sha256"], "sized source hash mismatch")
        content = path.read_text()
        require(f"SPDX-License-Identifier: {case['license']}" in content and
                "translation/modifications" in content, "missing sized license/modification notice")
        check_attribution(case["source"], content)
    # Original Qleisli wrappers compose the pinned algorithms; they are not a
    # fourth upstream source or a translation attributed to a different author.
    compositions = manifest.get("sized_local_compositions", [])
    local_sources = set()
    for case in compositions:
        require(set(case) == {"id", "origin", "file", "license", "sha256",
                              "dependencies", "contract", "limitations"},
                "unknown local composition fields")
        require(case["id"] not in ids, "duplicate local composition")
        ids.add(case["id"])
        require(case["origin"] == "qleisli-authored-local-composition" and
                case["license"] == "Apache-2.0", "invalid local composition origin/license")
        require(bool(case["contract"]) and bool(case["limitations"]), "missing local composition scope")
        path = local(corpus, case["file"])
        require(path.is_relative_to((corpus / "sized").resolve()) and
                path not in sized_sources | local_sources, "duplicate or misplaced local composition")
        local_sources.add(path)
        require(sha256(path) == case["sha256"], "local composition hash mismatch")
        text = path.read_text()
        # Frozen compositions retain their original personal attribution and
        # recorded bytes; current project attribution is in corpus/NOTICE.
        require("SPDX-License-Identifier: Apache-2.0" in text and
                "Copyright 2026 Masahiko G. Yamada" in text, "missing local composition attribution")
    for case in compositions:
        require(isinstance(case["dependencies"], list) and
                len(set(case["dependencies"])) == len(case["dependencies"]) and
                all(local(corpus, dep) in sized_sources | local_sources for dep in case["dependencies"]),
                "unregistered local composition dependency")
    require(sized_sources | local_sources == {p.resolve() for p in (corpus / "sized").rglob("*.qli")},
            "unrecorded sized source")
    session_paths = manifest["authoring_sessions"]
    require(len(set(session_paths)) == len(session_paths), "duplicate authoring session")
    require({local(corpus, p) for p in session_paths} ==
            {p.resolve() for p in (corpus / "authoring").rglob("session.json")},
            "unrecorded authoring session")
    recorded_sources = {}
    for session_path in session_paths:
        session_file = local(corpus, session_path)
        session = json.loads(session_file.read_text())
        require(session["kind"] == "informed_first_attempt" and bool(session["context"]), "missing authoring context")
        require(bool(session["attempts"]), "missing authoring attempt")
        for attempt in session["attempts"]:
            base = local(session_file.parent, attempt["id"])
            require({str(p.relative_to(base)) for p in base.rglob("*.qli")} == set(attempt["sha256"]), "snapshot inventory changed")
            for rel, digest in attempt["sha256"].items():
                require(sha256(local(base, rel)) == digest, f"authoring snapshot changed: {attempt['id']}/{rel}")
            # Historical observations cover their own frozen projects, not later additions.
            attempted = {str(Path(p).parent) for p in attempt["sha256"]}
            require(bool(attempted) and attempted <= projects, "unregistered authoring project")
            require(bool(attempt["observations"]), "unobserved authoring attempt")
            for record in attempt["observations"]:
                observation = json.loads(local(session_file.parent, record).read_text())
                if "results" in observation:
                    results = observation["results"]
                    require(len(results) == len(attempted) and
                            {r.get("project", r.get("case")) for r in results} == attempted,
                            "incomplete authoring check")
                    for result in results:
                        output = json.loads(result["stdout"])
                        require((result["exit_code"] == 0) == (output["outcome"] == "ok"), "contradictory observation")
        latest = session["attempts"][-1]
        for rel, digest in latest["sha256"].items():
            require(rel not in recorded_sources, "duplicate current authoring source")
            recorded_sources[rel] = digest
    require(set(recorded_sources) == {str(p.relative_to(corpus)) for project in projects
                                for p in (corpus / project).glob("*.qli")},
            "current sources missing authoring snapshots")
    source_paths = {}
    current_sources = migrated_sources(corpus, manifest.get("source_migrations", []),
                                       recorded_sources, source_paths=source_paths)
    for rel, digest in current_sources.items():
        require(sha256(source_paths[rel]) == digest,
                f"current source differs from latest attempt/migration: {rel}")
    fault_projects = set()
    for fault in semantic_fault_cases(corpus):
        require(fault["reference"] in ids and bool(fault["reason"]), "unregistered semantic fault reference")
        project = local(corpus, fault["project"])
        require(project.is_relative_to((corpus / "semantic_faults").resolve()) and
                project not in fault_projects, "duplicate or misplaced semantic fault")
        fault_projects.add(project)
        case = next(c for c in manifest["cases"] if c["id"] == fault["reference"])
        for name in ["kernel.qli", "main.qli"]:
            text = (project / name).read_text()
            require(f"SPDX-License-Identifier: {case['license']}" in text,
                    "semantic fault lost original license")
    require(fault_projects == {p.parent.resolve() for p in (corpus / "semantic_faults").rglob("main.qli")},
            "unrecorded semantic fault project")
    current_negatives(corpus)
    current_counterexample_sources(corpus)
    return manifest


def tuple_of(items, join=False):
    items = list(items)
    value = items[0]
    for item in items[1:]:
        value = f"join({value}, {item})" if join else f"({value}, {item})"
    return value


def split_register(n, register="q"):
    if n == 1:
        return f"let w0 = {register};\n"
    result = ""
    for i in reversed(range(1, n)):
        rest = "w0" if i == 1 else f"part{i}"
        result += f"let ({rest}, w{i}) = split({register});\n"
        register = rest
    return result


def measure(wire, basis):
    if basis == "x":
        wire = f"h({wire})"
    elif basis == "y":
        wire = f"h(t(t(t(t(t(t({wire})))))))"
    return f"measure_z({wire})"


def driver(n, column, row=None, axis="x"):
    """Probe an entry U[row,column] by interfering it with |row>.

    Branch 0 applies an independently written XOR to |column>; branch 1
    applies the corpus kernel. X and Y on the control reveal real and imaginary
    entries, including absolute phase. Data are measured in Z.
    """
    typ = tuple_of(["Bit"] * n)
    source = IMPORTS + "use kernel::kernel;\n"
    if row is not None:
        source += f"unitary fn reference(q: Q<{typ}>) -> Q<{typ}> {{\n" + split_register(n)
        source += tuple_of([f"x(w{i})" if ((column ^ row) >> i) & 1 else f"w{i}" for i in range(n)], join=True) + "\n}\n"
    outputs = n + (row is not None)
    source += f"observe fn main() -> {tuple_of(['Bit'] * outputs)} {{\n"
    source += "let q = " + tuple_of(["x(init0())" if column >> i & 1 else "init0()" for i in range(n)], join=True) + ";\n"
    if row is None:
        source += "let q = kernel(q);\n"
    else:
        source += "let (meter, q) = qif(h(init0()), q) { 0 => reference, 1 => kernel };\n"
    source += split_register(n)
    leaves = ([measure("meter", axis)] if row is not None else []) + [measure(f"w{i}", "z") for i in range(n)]
    return source + tuple_of(leaves) + "\n}\n"


def single(state, axis, matrix):
    result = state.copy()
    for i in range(len(state)):
        if i & (1 << axis):
            continue
        j = i | (1 << axis)
        result[i] = matrix[0][0] * state[i] + matrix[0][1] * state[j]
        result[j] = matrix[1][0] * state[i] + matrix[1][1] * state[j]
    return result


H = [[1 / math.sqrt(2), 1 / math.sqrt(2)], [1 / math.sqrt(2), -1 / math.sqrt(2)]]
RX = [[1 / math.sqrt(2), -1j / math.sqrt(2)], [-1j / math.sqrt(2), 1 / math.sqrt(2)]]
RY = [[1 / math.sqrt(2), -1 / math.sqrt(2)], [1 / math.sqrt(2), 1 / math.sqrt(2)]]


def permute(state, function):
    result = [0j] * len(state)
    for i, amplitude in enumerate(state):
        result[function(i)] += amplitude
    return result


def reference_column(case, column):
    """Mathematical column; does not inspect corpus code or compiled IR."""
    key, name = case["id"].split("/")
    n = case["qubits"]
    dim = 1 << n
    state = [complex(i == column) for i in range(dim)]
    if name == "kickback_workspace3":
        # The clean workspace selects the negative X eigenstate.
        return [-a if column == 1 else a for a in state]
    if name == "alternate_decoder2":
        swapped = (column % 2) * 2 + column // 2
        return [(-1) ** ((swapped & y).bit_count() + (column == 0) + (y == 0)) / 2
                for y in range(dim)]
    if name == "four_labels4":
        table = [1, 3, 0, 2]
        selector, data = column % 4, column // 4
        result = [0j] * dim
        for address, label in enumerate(table):
            word = data ^ label
            remaining = address ^ table.index(word)
            result[4 * word + remaining] = (-1) ** ((selector & address).bit_count()) / 2
        return result
    if name == "three_party_correction4":
        flip = ((column >> 1) ^ (column >> 2)) & 1
        row = column ^ (flip << 3)
        sign = -1 if (column & 0b1001) == 0b1001 else 1
        return [sign * (i == row) for i in range(dim)]
    if name == "multiand_quarter3":
        return [a * (1j if column == 5 else 1) for a in state]
    if name == "controlled_qrom4":
        offset = [0, 4, 0, 8][column & 3]
        return [complex(y == (column ^ offset)) for y in range(dim)]
    if name == "bell_phase_control3":
        if column & 1:
            return state
        # Subtract twice the projection onto the Bell vector, then multiply by i.
        bell = [1 if i in (0, 6) else 0 for i in range(dim)]
        return [1j * (state[y] - bell[y] * bell[column]) for y in range(dim)]
    if name == "controlled_inverse_qft3":
        if (column & 1) == 0:
            return state
        return [(-1j) ** ((column // 2) * (y // 2)) / 2 if y & 1 else 0j for y in range(dim)]
    if name == "weighted_lcu4":
        # Sum the three equal SELECT terms analytically by Walsh orthogonality.
        selector, data = column % 4, column // 4
        sign = -1 if data >= 2 else 1
        result = [0j] * dim
        for address in range(4):
            result[4 * data + address] = sign / 4
            result[4 * (3 - data) + address] = 0.75 if address == selector else -0.25
        return result
    if name == "off_grid_qpe3":
        estimate, target = column % 4, column // 4
        result = [0j] * dim
        for outcome in range(4):
            delta = 3 * target / 8 - outcome / 4
            result[4 * target + outcome] = sum(
                (-1) ** (estimate & k).bit_count() * cmath.exp(2j * math.pi * k * delta)
                for k in range(4)) / 4
        return result
    if name == "classifier_pipeline2":
        feature, data = column % 2, column // 2
        result = []
        for y in range(dim):
            branch = y & 1
            loaded = (y >> 1) ^ branch
            angle = math.pi / 4 if branch else math.pi / 2
            amplitude = (math.cos(angle) if loaded == data else (-1) ** data * math.sin(angle))
            phase = cmath.exp(1j * (2 * branch - 1) * math.pi / 4)
            result.append(RY[branch][feature] * phase * amplitude)
        return result
    if name == "maxcut_cycle_cost4":
        # Each differing edge contributes -1 to the Ising sum, each equal edge +1.
        rotated = (column >> 1) | ((column & 1) << 3)
        cuts = (column ^ rotated).bit_count()
        return [a * cmath.exp(-1j * math.pi * (4 - 2 * cuts) / 8) for a in state]
    if name == "dj_preparation3":
        # Walsh column after complementing the answer coordinate.
        return [(-1) ** ((column ^ 4) & row).bit_count() / math.sqrt(8) for row in range(8)]
    if name == "grover_iteration2":
        sign = -1 if column == 1 else 1
        return [sign * (0.5 - (row == column)) for row in range(4)]
    if name == "comparison_flags4":
        a, b = column & 1, (column >> 1) & 1
        flags = (a == b) << 1 | (a < b) << 2 | (a > b) << 3
        row = (column & 0b1101) ^ flags
        return [complex(i == row) for i in range(16)]
    if name == "signed_control4":
        control = column & 1
        a, b = -((column >> 1) & 1), -((column >> 2) & 1)
        row = column ^ (8 if control == 0 and a > b else 0)
        return [complex(i == row) for i in range(16)]
    if name == "lcu_y_projector2":
        # Blocks (I ± Y)/2, with the selector in the least significant bit.
        selector, data = column & 1, column >> 1
        y = -1j if data else 1j
        return [0.5 if row >> 1 == data else y * (-1) ** ((row & 1) ^ selector) / 2
                for row in range(4)]
    if name == "vqe_half_excitation4":
        # The first wire has weight one, so |1100> and |0011> index 3 and 12.
        if column in (3, 12):
            state[3] = 1 / math.sqrt(2)
            state[12] = (-1 if column == 3 else 1) / math.sqrt(2)
        return state
    if name == "majority4":
        return permute(state, lambda i: i ^ (int((i & 7).bit_count() >= 2) << 3))
    if name == "prefix_parity3":
        # Prefix (0, 1) cancels parity at index 2, leaving only index 1.
        return permute(state, lambda i: i ^ (int((i & 3) == 1) << 2))
    if name == "signed_decoder2":
        # The source writes the high bit first. In our column order the
        # exceptional positive entries of S0..S3 sit at 0, 2, 1, 3.
        return [sign * (int(column == positive) - 0.5)
                for positive, sign in ((0, 1), (2, -1), (1, -1), (3, -1))]
    if name == "half_adder4":
        return permute(state, lambda i: i ^ (((i & 1) + ((i >> 1) & 1)) << 2))
    if name == "controlled_y_reflection2":
        # The active block 2|+i><+i| - I has off-diagonal entries -i, i.
        if column & 1:
            state[column] = 0j
            state[column ^ 2] = -1j if column & 2 else 1j
        return state
    if name == "qrom_word3":
        return permute(state, lambda i: i ^ ((1 + (i & 1)) << 1))
    if name == "classifier_rot2":
        a, b = column & 1, column >> 1
        phase = cmath.exp(1j * math.pi * (1 - 2 * b) / 4)
        return [phase * RY[u][a] if v == b ^ u else 0j
                for v in range(2) for u in range(2)]
    if name == "lcu_pauli_pair3":
        # Selector blocks (IZ ± XX)/2, with Z on the last logical wire.
        selector, data = column & 1, column >> 1
        diagonal = (-1) ** (data >> 1)
        return [(diagonal * int(row >> 1 == data)
                 + (-1) ** ((row & 1) ^ selector) * int(row >> 1 == data ^ 3)) / 2
                for row in range(8)]
    if name == "maxcut_two_rounds2":
        # After H tensor H, the XX eigenvalue is the input parity sign.
        # On the positive sector the mixer is -i X0 and reverses the
        # cost sign each time. On the negative sector it is the identity.
        # Thus two rounds act as -I or -i ZZ on the respective sectors.
        even = column in (0, 3)
        return [(-1) ** ((row & column).bit_count()) / 2
                * (-1 if even else -1j * (-1) ** row.bit_count()) for row in range(4)]
    if name == "coherent_teleport3":
        message, alice, bob = column & 1, (column >> 1) & 1, column >> 2
        # For output controls (p, q), the intermediate pair bit was q XOR message.
        # Bob's output is independent of both controls, but their signs are not.
        output = [0j] * 8
        for p in range(2):
            for q in range(2):
                pair = q ^ message
                sign = alice * pair + message * p + p * (bob ^ pair)
                row = p | (q << 1) | ((bob ^ message) << 2)
                output[row] = (-1) ** sign / 2
        return output
    if name in {"alternating_oracle3", "negated_product3", "qrom_nonzero3"}:
        # Independent truth tables indexed by the two low bits.
        table = {"alternating_oracle3": (0, 1, 0, 0),
                 "negated_product3": (1, 0, 0, 1),
                 "qrom_nonzero3": (0, 1, 1, 1)}[name]
        return permute(state, lambda i: i ^ (table[i & 3] << 2))
    if name == "eigenvalue_bit2":
        label = column >> 1
        control = (column & 1) ^ label
        return [H[row >> 1][label] if row & 1 == control else 0j for row in range(4)]
    if name == "qft_no_reverse3":
        return [cmath.exp(2j * math.pi * column * int(f"{row:03b}"[::-1], 2) / 8)
                / math.sqrt(8) for row in range(8)]
    if name == "reflection_bell2":
        # Twice the Bell projector has ones in all four corners.
        return [amplitude - int(row in (0, 3) and column in (0, 3))
                for row, amplitude in enumerate(state)]
    if name == "classifier_loader2":
        a, b = column & 1, column >> 1
        # The branch rotations reduce to I and RY(pi).
        return [RY[u][a] * (-1) ** (u * b) if v == b ^ u else 0j
                for v in range(2) for u in range(2)]
    if name == "kernel_crossed2":
        return [RX[row & 1][column & 1] * RX[row >> 1][column >> 1].conjugate()
                for row in range(4)]
    if name == "vertex_triangle3":
        # k selected vertices leave choose(3-k, 2) uncovered edges.
        k = column.bit_count()
        cost = 12 * math.comb(3 - k, 2) + 2 * k - 12
        state[column] = cmath.exp(-1j * math.pi * cost / 4)
        return state
    if name == "minus_state1":
        return [(-1) ** (row * (column ^ 1)) / math.sqrt(2) for row in range(2)]
    if name == "phase_negative_eighth1":
        return [cmath.exp(-1j * math.pi * column / 4) * int(row == column)
                for row in range(2)]
    if name == "uniform3":
        return [(-1) ** ((row & column).bit_count()) / math.sqrt(8) for row in range(8)]
    if name == "add_minus_one3":
        return [complex(row == (column - 1) % 8) for row in range(8)]
    if name == "less_than_one2":
        expected = column ^ (4 if (column & 3) < 1 else 0)
        return [complex(row == expected) for row in range(8)]
    if name == "reflection_basis_one2":
        return [(-1 if column == 1 else 1) * int(row == column) for row in range(4)]
    if name == "rotation_both_negative":
        matrix = [[1+1j, 1+1j], [-1+1j, 1-1j]]
        return [matrix[row][column] / 2 for row in range(2)]
    if name == "qaoa_path_cost3":
        z = [1 - 2 * ((column >> j) & 1) for j in range(3)]
        phase = cmath.exp(-1j * math.pi * (z[0] * z[1] + z[1] * z[2]) / 4)
        return [phase * int(row == column) for row in range(8)]
    if name == "qaoa_negative_edge_layer2":
        phase = cmath.exp(1j * math.pi * (-1) ** column.bit_count() / 4)
        return [phase * (-1j) ** ((row ^ column).bit_count()) / 2 for row in range(4)]
    if name == "two_bitstrings3":
        return [(-1) ** ((column & 1) * (row & 1)) / math.sqrt(2)
                if ((row >> 1) & 1) == (((column >> 1) & 1) ^ (row & 1) ^ 1)
                and (row >> 2) == ((column >> 2) ^ 1) else 0
                for row in range(8)]
    if name == "w2_retained3":
        # Closed coefficients of the retained-ancilla extension. On the
        # promised zero input, the ancilla factors as |0>; arbitrary inputs
        # are still compared and never assumed to permit pure release.
        a, b, anc = (column & 1) ^ 1, (column >> 1) & 1, column >> 2
        return [sum((-1) ** (anc * control) / math.sqrt(2)
                    for control in (0, 1)
                    if row == ((b if control else a)
                               | ((a if control else b) << 1)
                               | ((control ^ (a if control else b)) << 2)))
                for row in range(8)]
    if name == "even_parity3":
        return [(-1) ** ((column & row & 3).bit_count()) / 2
                if (row >> 2) == ((column >> 2) ^ ((row & 3).bit_count() % 2))
                else 0 for row in range(8)]
    if name == "controlled_increment2":
        expected = (column & 1) | ((((column >> 1) + (column & 1)) % 4) << 1)
        return [complex(row == expected) for row in range(8)]
    if name == "equals1":
        expected = column ^ (4 if (column & 1) == ((column >> 1) & 1) else 0)
        return [complex(row == expected) for row in range(8)]
    if name == "reflection_zero2":
        return [(-1 if column == 0 else 1) * int(row == column) for row in range(4)]
    if name == "rotation_negative_x_positive_y":
        matrix = [[1-1j, -1+1j], [1+1j, 1+1j]]
        return [matrix[row][column] / 2 for row in range(2)]
    if name == "qaoa_negative_mixer2":
        return [1j ** ((row ^ column).bit_count()) / 2 for row in range(4)]
    if name == "qaoa_path_layer3":
        z = [1 - 2 * ((column >> j) & 1) for j in range(3)]
        phase = cmath.exp(-1j * math.pi * (z[0] * z[1] + z[1] * z[2]) / 4)
        return [phase * (-1j) ** ((row ^ column).bit_count()) / math.sqrt(8)
                for row in range(8)]
    if name == "controlled_h2":
        return [H[row & 1][column & 1] *
                (H[row >> 1][column >> 1] if row & 1 else int(row >> 1 == column >> 1))
                for row in range(4)]
    if name == "zero_bitstring3":
        return [(-1) ** ((column & 1) * (row & 1)) / math.sqrt(2)
                if (row & 2) == (column & 2) and
                (row >> 2) == ((column >> 2) ^ (row & 1)) else 0
                for row in range(8)]
    if name == "even_numbers3":
        return [(-1) ** (((column >> 1) & (row >> 1)).bit_count()) / 2
                if (row & 1) == (column & 1) else 0 for row in range(8)]
    if name == "add_one3":
        return [complex(row == (column + 1) % 8) for row in range(8)]
    if name == "greater_constant2":
        return [complex(row == column ^ (4 if (column & 3) > 1 else 0))
                for row in range(8)]
    if name == "xor_constant3":
        return [complex(row == column ^ 5) for row in range(8)]
    if name == "rotation_half_x":
        return [-1j if row == column ^ 1 else 0 for row in range(2)]
    if name == "ising_zz_half2":
        return [-1j * (-1) ** column.bit_count() if row == column else 0
                for row in range(4)]
    if name == "qaoa_edge_layer2":
        rx = [[1, -1j], [-1j, 1]]
        phase = cmath.exp(-1j * math.pi / 4 * (-1) ** column.bit_count())
        return [phase * rx[row & 1][column & 1] * rx[row >> 1][column >> 1] / 2
                for row in range(4)]
    if name == "global_phase":
        return [-a for a in state]
    if name == "phased_uniform2":
        return [(-1) ** ((column & row).bit_count() + (row & 1))
                * 1j ** (row >> 1) / 2 for row in range(4)]
    if name == "graph_state2":
        return [(-1) ** ((column & row).bit_count() + (row & 1) * (row >> 1))
                / 2 for row in range(4)]
    if name == "reflection_minus1":
        return [complex(row == column ^ 1) for row in range(2)]
    if name == "control_zero_reflection2":
        return permute(state, lambda i: i ^ (2 if not i & 1 else 0))
    if name == "rotation_half_y":
        matrix = [[1j, -1], [1, -1j]]
        return [matrix[row][column] / math.sqrt(2) for row in range(2)]
    if name == "ising_zz_negative2":
        return [a * cmath.exp(1j * math.pi / 4 * (-1) ** i.bit_count())
                for i, a in enumerate(state)]
    if name == "controlled_z2":
        return [a * (-1 if i == 3 else 1) for i, a in enumerate(state)]
    if name == "toffoli3":
        return permute(state, lambda i: i ^ (4 if i & 3 == 3 else 0))
    if name in {"less_equal1", "greater_than1"}:
        a, b = column & 1, (column >> 1) & 1
        predicate = a <= b if name == "less_equal1" else a > b
        return permute(state, lambda i: i ^ (4 if predicate else 0))
    if name == "zero_control_x2":
        return permute(state, lambda i: i ^ (2 if not i & 1 else 0))
    if name == "bell_change_zx2":
        return [((-1) ** (row & 1) if row == column ^ 1 else 0)
                for row in range(4)]
    if name == "swap2":
        return permute(state, lambda i: (i >> 1) | ((i & 1) << 1))
    if name == "fredkin3":
        return permute(state, lambda i: ((i & 1) | ((i & 2) << 1) | ((i & 4) >> 1))
                       if i & 1 else i)
    if name == "ghz3":
        return permute(single(state, 0, H), lambda i: i ^ (6 if i & 1 else 0))
    if name == "odd_parity3":
        # Closed signed coefficients of the recursive parity preparation.
        return [((-1) ** (((column & 3) & (row & 3)).bit_count()) / 2
                 if (row >> 2) == ((column >> 2) ^ (row & 3).bit_count() % 2 ^ 1)
                 else 0) for row in range(8)]
    if name == "bell_singlet2":
        return [((-1) ** ((column & 1) * (row & 1) + ((row >> 1) ^ 1)) / math.sqrt(2)
                 if ((row >> 1) ^ 1) == ((column >> 1) ^ (row & 1)) else 0)
                for row in range(4)]
    if name == "bernstein_vazirani":
        return permute(state, lambda i: i ^ 3)
    if name == "deutsch_jozsa3":
        return [sum((-1) ** (((column ^ row) & x).bit_count() + (x.bit_count() >= 2))
                    for x in range(8)) / 8 for row in range(8)]
    if name == "grover2":
        phased = [((-1) ** ((column & i).bit_count() + (i == 3))) / 2 for i in range(4)]
        return [sum(phased) / 2 - a for a in phased]
    if name.startswith("qpe"):
        precision = n - 1
        size = 1 << precision
        phase_power = 2 if n == 3 else (3 if key == "pennylane_demos" else 1)
        target, incoming = column // size, column % size
        for y in range(size):
            state[y + target * size] = sum((-1) ** ((incoming & r).bit_count()) * cmath.exp(2j * math.pi * r * (phase_power * target / 8 - y / size)) for r in range(size)) / size
        return state
    if name == "add2":
        return permute(state, lambda i: (i & 3) + (((i & 3) + (i >> 2)) % 4) * 4)
    if name == "add_constant3":
        return permute(state, lambda i: (i + 3) % 8)
    if name == "add_minus_one2":
        return permute(state, lambda i: (i - 1) % 4)
    if name == "equals2":
        return permute(state, lambda i: i ^ (16 if (i & 3) == ((i >> 2) & 3) else 0))
    if name == "less_than_constant2":
        return permute(state, lambda i: i ^ (4 if (i & 3) < 3 else 0))
    if name == "equals_constant2":
        return permute(state, lambda i: i ^ (4 if (i & 3) == 1 else 0))
    if name == "xor2":
        return permute(state, lambda i: (i & 3) + (((i >> 2) ^ (i & 3)) << 2))
    if name == "xor_constant2":
        return permute(state, lambda i: i ^ 1)
    if name == "bitwise_not2":
        return permute(state, lambda i: 3 - i)
    if name == "less_than2":
        return permute(state, lambda i: i ^ (16 if (i & 3) < ((i >> 2) & 3) else 0))
    if name in ("qrom2", "qrom2_qmatch"):
        return permute(state, lambda i: i ^ ([1, 2, 3, 0][i & 3] << 2))
    if name == "qrom1":
        return permute(state, lambda i: i ^ ([2, 1][i & 1] << 1))
    if name == "and_phase":
        return [a * (-1 if i == 3 else 1) for i, a in enumerate(state)]
    if name == "qft2":
        return [cmath.exp(2j * math.pi * column * y / 4) / 2 for y in range(4)]
    if name == "reflection2":
        return [a - sum(state) / 2 for a in state]
    if name == "qubit_rotation":
        return single(single(state, 0, RX), 0, RY)
    if name == "rotation_mixed_sign":
        # Direct product RY(-pi/2) RX(pi/2); independent closed coefficients.
        matrix = [[(1-1j)/2, (1-1j)/2], [(-1-1j)/2, (1+1j)/2]]
        return [matrix[row][column] for row in range(2)]
    if name == "qaoa_mixer2":
        return [(-1j) ** ((row ^ column).bit_count()) / 2 for row in range(4)]
    if name == "rx_quarter":
        return single(state, 0, RX)
    if name == "ry_quarter":
        return single(state, 0, RY)
    if name == "rx_negative_quarter":
        return [(1 if row == column else 1j) / math.sqrt(2) for row in range(2)]
    if name == "ry_negative_quarter":
        return [(-1 if row == 1 and column == 0 else 1) / math.sqrt(2)
                for row in range(2)]
    if name == "ising_zz_quarter2":
        return [a * cmath.exp(-1j * math.pi / 4 * (-1) ** i.bit_count())
                for i, a in enumerate(state)]
    if name == "phase_kickback1":
        return permute(state, lambda i: i ^ ((i >> 1) & 1))
    if name == "kernel_overlap2":
        # Analytic RX(x1-x2) tensor RX(x1-x2), not the QLI gate decomposition.
        return [(-1j) ** ((row ^ column).bit_count()) / 2 for row in range(4)]
    if name == "lcu_projector":
        # The selected H completion has blocks P0, P1; data selects selector XOR.
        return permute(state, lambda i: i ^ ((i >> 1) & 1))
    if name.startswith("qaoa"):
        for axis in range(n):
            state = single(state, axis, H)
        for i in range(dim):
            signs = [1 - 2 * ((i >> j) & 1) for j in range(4)]
            if name == "qaoa_vertex_cover":
                cost = 3 * sum(signs[a] * signs[b] + signs[a] + signs[b] for a, b in [(0, 1), (1, 2), (2, 0), (2, 3)]) - sum(signs)
            else:
                cost = sum(signs[a] * signs[b] for a, b in [(0, 1), (0, 3), (1, 2), (2, 3)])
            state[i] *= cmath.exp(-1j * math.pi * cost / 4)
        for axis in range(n):
            state = single(state, axis, RX)
        return state
    if name == "vqe_excitation":
        state[3], state[12] = state[12], -state[3]
        return state
    if name == "classifier_layer":
        for axis in range(4):
            state = single(state, axis, RY)
        # Closed Boolean output equations for the ring, independent of gate expansion.
        def ring(i):
            a, b, c, d = [(i >> j) & 1 for j in range(4)]
            return (b ^ c ^ d) | ((a ^ b) << 1) | ((a ^ b ^ c) << 2) | ((a ^ b ^ c ^ d) << 3)
        return permute(state, ring)
    if name == "phase_lock":
        return permute(state, lambda i: i ^ (1 if i >> 1 == 14 else 0))
    raise ValueError(f"no mathematical oracle: {case['id']}")


def probabilities(state):
    return {tuple(bool(i >> j & 1) for j in range((len(state) - 1).bit_length())): abs(a) ** 2 for i, a in enumerate(state)}


def interference(column, row, axis):
    # First output/control wire is axis 0; data start at axis 1.
    state = [0j] * (2 * len(column))
    state[2 * row] = 1 / math.sqrt(2)
    for i, amplitude in enumerate(column):
        state[2 * i + 1] = amplitude / math.sqrt(2)
    if axis == "y":
        state = single(state, 0, [[1, 0], [0, -1j]])
    return probabilities(single(state, 0, H))


def run(binary, project):
    process = subprocess.run([str(binary), "run", str(project), "--format=json"], capture_output=True, text=True, timeout=30)
    require(process.returncode == 0 and not process.stderr, f"run failed ({project}): {process.stdout} {process.stderr}")
    result = json.loads(process.stdout)
    require(result["outcome"] == "ok" and not result["diagnostics"], "unexpected result envelope")
    rows = result["result"]["distribution"]
    require(all(isinstance(r["bits"], list) and all(type(b) is bool for b in r["bits"]) and isinstance(r["probability"], (int, float)) and math.isfinite(r["probability"]) and r["probability"] >= 0 for r in rows), "invalid numeric distribution")
    values = {tuple(r["bits"]): r["probability"] for r in rows}
    require(len(values) == len(rows), "duplicate distribution outcome")
    return values


class SemanticMismatch(ValueError):
    """A well-formed numerical result differs from the independent contract."""


def compare(actual, expected, label):
    require(abs(sum(actual.values()) - 1) < TOLERANCE, f"unnormalized output: {label}")
    require(abs(sum(expected.values()) - 1) < TOLERANCE, f"unnormalized oracle: {label}")
    for bits in actual.keys() | expected.keys():
        if not abs(actual.get(bits, 0) - expected.get(bits, 0)) < TOLERANCE:
            raise SemanticMismatch(f"{label}: {bits}: {actual.get(bits, 0)} != {expected.get(bits, 0)}")


def measurement_probabilities(kind, x, z):
    """Born probabilities from the input Pauli expectations."""
    if kind == "rotated_measure":
        p_a = (1 + (x + z) / math.sqrt(2)) / 2
        return {(True,): p_a, (False,): 1 - p_a}
    require(kind == "unambiguous_measure", f"unknown measurement oracle: {kind}")
    # Each basis is chosen with weight 1/2, and only its minus outcome is conclusive.
    p_zero = (1 - x) / 4
    p_plus = (1 - z) / 4
    return {(True, False): p_zero, (True, True): p_plus, (False, False): 1 - p_zero - p_plus}


def protocol_probes(case):
    if case["kind"] in {"rotated_measure", "unambiguous_measure"}:
        function, result_type = ("is_rotated_a", "Bit") if case["kind"] == "rotated_measure" else ("identify", "(Bit, Bit)")
        states = [
            ("zero", "init0()", 0, 1), ("one", "x(init0())", 0, -1),
            ("plus", "h(init0())", 1, 0), ("minus", "h(x(init0()))", -1, 0),
            ("plus-i", "s(h(init0()))", 0, 0), ("minus-i", "s(h(x(init0())))", 0, 0),
        ]
        if case["kind"] == "rotated_measure":
            axis = 1 / math.sqrt(2)
            states += [
                ("rotated-a", "s(h(t(h(sdg(init0())))))", axis, axis),
                ("rotated-b", "s(h(t(h(sdg(x(init0()))))))", -axis, -axis),
            ]
        for label, preparation, x, z in states:
            source = IMPORTS + f"use std::gate::{{s, sdg}};\nuse kernel::{function};\n"
            source += f"observe fn main() -> {result_type} {{ {function}({preparation}) }}\n"
            yield source, measurement_probabilities(case["kind"], x, z), label
        return
    if case["kind"] == "bell_measure":
        for phase in [False, True]:
            for parity in [False, True]:
                a = "x(init0())" if phase else "init0()"
                b = "x(init0())" if parity else "init0()"
                source = IMPORTS + "use kernel::bell_measure;\nobserve fn main() -> (Bit,Bit) {\n"
                source += f"let (a,b) = cnot(h({a}), {b});\nbell_measure(join(a,b))\n}}\n"
                yield source, {(phase, parity): 1.0}, f"Bell-label-{phase}-{parity}"
        # Choi probe: measure the two inputs of two Bell pairs, retaining both
        # reference wires. Nine Pauli pairs determine every conditional matrix.
        for left in "xyz":
            for right in "xyz":
                source = IMPORTS + "use kernel::bell_measure;\nobserve fn main() -> ((Bit,Bit),(Bit,Bit)) {\n"
                source += "let (r0,a) = cnot(h(init0()),init0());\nlet (r1,b) = cnot(h(init0()),init0());\nlet outcome = bell_measure(join(a,b));\n"
                source += f"(outcome, ({measure('r0', left)}, {measure('r1', right)}))\n}}\n"
                expected = {}
                for s in [False, True]:
                    for t in [False, True]:
                        correlation = {"x": (-1) ** s, "y": -(-1) ** (s + t), "z": (-1) ** t}[left] if left == right else 0
                        for a in [False, True]:
                            for b in [False, True]:
                                expected[(s, t, a, b)] = (1 + (-1) ** (a + b) * correlation) / 16
                yield source, expected, f"Bell-measure-Choi-{left}{right}"
        return
    if case["kind"] == "dense":
        for a in [False, True]:
            for b in [False, True]:
                yield IMPORTS + f"use kernel::send;\nobserve fn main() -> (Bit,Bit) {{ send({int(a)}, {int(b)}) }}\n", {(a, b): 1.0}, "classical-message"
        return
    if case["kind"] == "measure":
        for prep, expected in [("init0()", .5), ("x(init0())", .5), ("h(init0())", 1), ("h(x(init0()))", 0), ("t(t(h(init0())))", .5), ("t(h(init0()))", (2 + math.sqrt(2)) / 4)]:
            yield IMPORTS + f"use kernel::is_plus;\nobserve fn main() -> Bit {{ is_plus({prep}) }}\n", {(True,): expected, (False,): 1 - expected}, "plus-polarity"
        return
    require(case["kind"] == "teleport", f"unknown protocol oracle: {case['kind']}")
    # Tomography of the teleported half of a Bell pair, with both message bits.
    # Nine Pauli products determine the two-qubit output density matrix; test
    # every classical branch separately rather than marginalizing the message.
    for ref in "xyz":
        for target in "xyz":
            source = IMPORTS + "use kernel::teleport;\nobserve fn main() -> ((Bit,Bit),(Bit,Bit)) {\nlet (r,q) = cnot(h(init0()), init0());\nlet (message,bob) = teleport(q);\n" + f"(message, ({measure('r', ref)}, {measure('bob', target)}))\n}}\n"
            expected = {}
            for a in [False, True]:
                for b in [False, True]:
                    for r in [False, True]:
                        for q in [False, True]:
                            # Bell Phi+: XX=ZZ=+1, YY=-1, cross products=0.
                            p = (0.5 if (r != q) == (ref == 'y') else 0) if ref == target else .25
                            expected[(a, b, r, q)] = p / 4
            yield source, expected, f"branch-Bell-{ref}{target}"


def host_observables(case, values):
    """Classical aggregation boundary; no optimizer or molecular energy claim."""
    name = case["id"].split("/")[1]
    if case["source"] != "pennylane_demos" or case["kind"] != "unitary":
        return {}
    z0 = sum((1 - 2 * b[0]) * p for b, p in values.items())
    results = {"Z0": z0}
    if name in {"kernel_overlap2", "kernel_crossed2"}:
        results["kernel_overlap"] = values.get((False, False), 0)
    if name in {"lcu_projector", "lcu_pauli_pair3", "lcu_y_projector2"}:
        results["zero_selector_probability"] = sum(p for b, p in values.items() if not b[0])
    if name == "weighted_lcu4":
        results["zero_selector_probability"] = sum(p for b, p in values.items() if not any(b[:2]))
    if name == "off_grid_qpe3":
        results["nearest_bins_probability"] = sum(p for b, p in values.items() if b[0] != b[1])
    if name == "maxcut_two_rounds2":
        results["expected_cut_edges"] = sum(p for b, p in values.items() if b[0] != b[1])
    if name == "qaoa_maxcut":
        results["expected_cut_edges"] = sum(sum(b[a] != b[c] for a, c in [(0, 1), (0, 3), (1, 2), (2, 3)]) * p for b, p in values.items())
    if name == "qaoa_vertex_cover":
        def cost(bits):
            z = [1 - 2 * b for b in bits]
            return 3 * sum(z[a] * z[b] + z[a] + z[b] for a, b in [(0, 1), (1, 2), (2, 0), (2, 3)]) - sum(z)
        results["cost_expectation"] = sum(cost(b) * p for b, p in values.items())
    return results


def current_project(case, corpus=None):
    """Select a recorded snapshot explicitly; historical case directories stay frozen."""
    corpus = CORPUS if corpus is None else corpus
    project = local(corpus, case["project"])
    manifest = migration_json(corpus / "manifest.json")
    counterexamples = current_counterexample_sources(corpus)
    if case["project"] in counterexamples:
        return counterexamples[case["project"]]
    for name in manifest.get("source_migrations", []):
        path = local(corpus, name)
        data = migration_json(path)
        if "source_selection" not in data:
            continue
        require(data["source_selection"] == "snapshot", "unknown migration source selection")
        if case["project"] not in data["projects"]:
            continue
        base = path.parent / "sources"
        require(base.resolve().is_relative_to(corpus.resolve()),
                "migration snapshot root escapes intake")
        project = local(base, case["project"])
        expected = {str(Path(source).relative_to(case["project"])): record["after"]
                    for source, record in data["files"].items()
                    if str(Path(source).parent) == case["project"]}
        actual = {p.relative_to(project).as_posix(): sha256(p)
                  for p in project.rglob("*")
                  if p.is_file() and (p.suffix == ".qli" or p.name == "Qargo.toml")}
        require(expected and actual == expected, "selected migration snapshot changed: " + case["project"])
    return project


def sampled_rows(column, x):
    """Keep the boundary and diagonal probes, plus every one- or two-level image."""
    rows = {0, x, len(column) - 1}
    support = [i for i, amplitude in enumerate(column) if abs(amplitude) > TOLERANCE]
    if len(support) <= 2:
        rows.update(support)
    return sorted(rows)


def check_case(case, binary, exhaustive, project=None, quick_probe=None):
    started = time.monotonic()
    print(f"[corpus] start {case['id']}", file=sys.stderr, flush=True)
    project = current_project(case) if project is None else project
    shipped = run(binary, project)
    probes = 0
    with tempfile.TemporaryDirectory(prefix="qleisli-corpus-") as temp:
        temp = Path(temp)
        shutil.copyfile(CORPUS / "Qargo.toml", temp / "Qargo.toml")
        shutil.copyfile(project / "kernel.qli", temp / "kernel.qli")
        def execute(source, expected, label):
            nonlocal probes
            (temp / "main.qli").write_text(source)
            compare(run(binary, temp), expected, f"{case['id']} {label}")
            probes += 1
            if probes % 64 == 0:
                print(f"[corpus] {case['id']}: {probes} probes checked, "
                      f"{time.monotonic() - started:.1f}s elapsed", file=sys.stderr, flush=True)
        if case["kind"] == "unitary":
            n = case["qubits"]
            dim = 1 << n
            for x in ([] if quick_probe is not None else range(dim)):
                column = reference_column(case, x)
                execute(driver(n, x), probabilities(column), f"column {x}")
                rows = range(dim) if exhaustive else sampled_rows(column, x)
                for y in rows:
                    for axis in "xy":
                        execute(driver(n, x, y, axis), interference(column, y, axis), f"entry {y},{x} {axis}")
            if quick_probe:
                x, y = quick_probe
                column = reference_column(case, x)
                for axis in "xy":
                    execute(driver(n, x, y, axis), interference(column, y, axis), f"representative entry {y},{x} {axis}")
            default = sum(b << j for j, b in enumerate(case["default_input"]))
            expected = probabilities(reference_column(case, default))
            compare(shipped, expected, f"{case['id']} shipped main")
            observed, wanted = host_observables(case, shipped), host_observables(case, expected)
            require(all(abs(v - wanted[k]) < TOLERANCE for k, v in observed.items()), "host expectation mismatch")
        else:
            for source, expected, label in ([] if quick_probe is not None else protocol_probes(case)):
                execute(source, expected, label)
            if case["kind"] == "dense":
                expected = {(True, False): 1.0}
            elif case["kind"] == "measure":
                expected = {(True,): 1.0}
            elif case["kind"] == "bell_measure":
                expected = {(False, False): 1.0}
            elif case["kind"] in {"rotated_measure", "unambiguous_measure"}:
                expected = measurement_probabilities(case["kind"], 1, 0)
            else:
                p = (2 + math.sqrt(2)) / 4
                expected = {(a, b, c): (p if not c else 1 - p) / 4 for a in [False, True] for b in [False, True] for c in [False, True]}
            compare(shipped, expected, f"{case['id']} shipped main")
            observed = {}
    print(f"[corpus] passed {case['id']}: {probes} probes, "
          f"{time.monotonic() - started:.1f}s elapsed", file=sys.stderr, flush=True)
    return {"id": case["id"], "semantic_probes": probes, "shipped_main": "passed", "host_observables": observed}


def check_semantic_fault(fault, case, binary):
    project = current_project(fault)
    process = subprocess.run([str(binary), "check", str(project), "--format=json"],
                             capture_output=True, text=True, timeout=30)
    require(process.returncode == 0 and not process.stderr,
            f"semantic fault must typecheck: {fault['id']}: {process.stdout} {process.stderr}")
    require(json.loads(process.stdout)["outcome"] == "ok", "semantic fault check envelope")
    try:
        check_case(case, binary, False, project=project)
    except SemanticMismatch as error:
        return {"id": fault["id"], "reference": case["id"], "typecheck": "passed",
                "semantic_mismatch": str(error)}
    raise ValueError(f"semantic fault escaped the oracle: {fault['id']}")


def save_report(path, report):
    """Atomically preserve failed and incomplete runs as well as successful ones."""
    if path is None:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            json.dump(report, stream, indent=2)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            temporary.unlink()
            raise
    try:
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def record_failure(report, stage, identifier, error):
    failure = dict(stage=stage, id=identifier, type=type(error).__name__, message=str(error))
    for name in ("stdout", "stderr"):
        value = getattr(error, name, None)
        if value is not None:
            failure[name] = value.decode(errors="replace") if isinstance(value, bytes) else value
    report["failures"].append(failure)


def check_negative(case, binary):
    process = subprocess.run([str(binary), "check", str(current_project(case)), "--format=json"], capture_output=True, text=True, timeout=30)
    require(process.returncode == 1 and not process.stderr, f"negative case accepted: {case['id']}: {process.stdout} {process.stderr}")
    output = json.loads(process.stdout)
    require(output["outcome"] == "error" and output["result"] is None, "negative JSON result")
    require(output["diagnostics"][0]["code"] == case["expected_code"], f"wrong negative diagnostic: {case['id']}")
    return {"id": case["id"], "code": case["expected_code"], "exit_code": process.returncode}


def run_checks(cases, faults, negatives, binary, exhaustive, report, path, quick_probes=None):
    """Retain completed cases even when a peer fails, times out or crashes."""
    def completed(stage, identifier, action):
        status = "passed"
        try:
            report[stage].append(action())
        except Exception as error:
            status = "failed"
            record_failure(report, stage, identifier, error)
        report[stage].sort(key=lambda row: row["id"])
        save_report(path, report)
        print(f"[corpus] completed {stage}/{identifier}: {status}", file=sys.stderr, flush=True)

    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = {pool.submit(check_case, case, binary, exhaustive, **(
            {"quick_probe": quick_probes.get(case["id"], ())} if quick_probes is not None else {})):
            case["id"] for case in cases}
        for future in as_completed(futures):
            completed("cases", futures[future], future.result)
    by_id = {case["id"]: case for case in cases}
    for fault in faults:
        completed("semantic_faults", fault["id"], lambda: check_semantic_fault(fault, by_id[fault["reference"]], binary))
    for case in negatives:
        completed("negative_cases", case["id"], lambda: check_negative(case, binary))


def current_negatives(corpus=None):
    """Select current diagnostics without rewriting the frozen negative baseline."""
    corpus = CORPUS if corpus is None else corpus
    manifest = migration_json(corpus / "manifest.json")
    selection = manifest.get("negative_expectations")
    require(isinstance(selection, dict) and set(selection) == {"path", "sha256"},
            "missing or invalid current negative expectations")
    path = local(corpus, selection["path"])
    require(path.is_relative_to((corpus / "negative").resolve()) and
            path != local(corpus, "negative/manifest.json"),
            "current negative expectations must be a separate local derivative")
    require(sha256(path) == selection["sha256"], "current negative expectation identity changed")
    original_path = local(corpus, "negative/manifest.json")
    original = migration_json(original_path)
    current = migration_json(path)
    require(isinstance(current, dict) and set(current) ==
            {"format", "kind", "baseline_sha256", "cases"} and
            current["baseline_sha256"] == sha256(original_path),
            "current negative expectation baseline changed")
    require(current["format"] == original["format"] == 1 and
            current["kind"] == original["kind"] == "curated_local_counterexamples",
            "unknown negative expectation format")
    require(isinstance(current["cases"], list) and
            len(current["cases"]) == len(original["cases"]),
            "current negative coverage changed")
    for before, after in zip(original["cases"], current["cases"]):
        require(isinstance(after, dict) and set(after) == set(before) ==
                {"id", "project", "expected_code", "expected_message"} and
                after["id"] == before["id"] and after["project"] == before["project"] and
                all(isinstance(after[k], str) and after[k] for k in after),
                "current negative identity or contract changed")
    return current["cases"]


def canonical_counterexample_application(source):
    """Fixed textual migration for the retained named-operation clients only.

    This is provenance checking, not a parser, semantic oracle or acceptance
    rule. Unmatched forms remain byte-identical; arbitrary edits cannot be
    legalized by changing their recorded hashes.
    """
    source = re.sub(rb"\badjoint\(([A-Za-z_][A-Za-z_0-9]*),\s*",
                    rb"inverse(\1)(", source)
    needs_t_wrapper = bool(re.search(rb"\brepeat_static\([0-9]+, t, ", source))
    source = re.sub(rb"\brepeat_static\(([0-9]+), ([A-Za-z_][A-Za-z_0-9]*), ",
                    lambda match: b"power(" + (b"migration_t" if match[2] == b"t" else match[2])
                    + b", " + match[1] + b")(", source)
    if needs_t_wrapper:
        source += b"\nunitary fn migration_t(q: Q<Bit>) -> Q<Bit> { t(q) }\n"
    return source


def current_counterexample_sources(corpus=None):
    """Validate explicit source snapshots while retaining logical fault identities."""
    corpus = CORPUS if corpus is None else corpus
    manifest = migration_json(corpus / "manifest.json")
    paths = manifest.get("counterexample_source_migrations", [])
    require(unique_strings(paths), "invalid/duplicate counterexample source migration")
    resolved = {local(corpus, name) for name in paths}
    require(len(resolved) == len(paths), "duplicate counterexample source migration path")
    require(resolved == {p.resolve() for p in (corpus / "migrations").rglob("counterexamples.json")},
            "unrecorded counterexample source migration")
    selected = {}
    if not paths:
        return selected
    baseline_names = {"semantic_faults/manifest.json", "negative/manifest.json",
                      "negative/current-manifest.json"}
    baseline_cases = [case for name in ("semantic_faults/manifest.json", "negative/manifest.json")
                      for case in migration_json(local(corpus, name))["cases"]]
    known_projects = {case["project"] for case in baseline_cases}
    negatives = {case["project"]: case for case in current_negatives(corpus)}
    for name in paths:
        relative = PurePosixPath(name)
        require(not relative.is_absolute() and relative.as_posix() == name and
                not any(part in (".", "..") for part in relative.parts),
                "noncanonical counterexample source migration path")
        path = local(corpus, name)
        require(path.is_relative_to((corpus / "migrations").resolve()) and
                path.name == "counterexamples.json", "wrong counterexample migration directory")
        data = migration_json(path)
        fields = {"format", "kind", "issue", "project_version", "created_utc", "context",
                  "projects", "files", "observations", "source_selection", "baselines", "transformation"}
        require(isinstance(data, dict) and set(data) == fields,
                "unknown counterexample migration fields")
        require(type(data["format"]) is int and data["format"] == 1 and
                data["kind"] == "explicit-counterexample-source-migration" and
                data["source_selection"] == "snapshot" and
                data["transformation"] in ("basis-to-classical-function", "canonical-operation-application", "capability-operation-naming", "language-owned-primitives"),
                "unknown counterexample migration format")
        require(type(data["issue"]) is int and data["issue"] > 0 and
                all(isinstance(data[key], str) and data[key].strip()
                    for key in ("project_version", "created_utc", "context")),
                "missing counterexample migration context")
        baselines = data["baselines"]
        require(isinstance(baselines, dict) and set(baselines) == baseline_names and
                all(baselines[name] == sha256(local(corpus, name)) for name in baseline_names),
                "counterexample migration baseline changed")
        projects = data["projects"]
        require(unique_strings(projects) and projects and set(projects) <= known_projects,
                "unknown/duplicate counterexample migration project")
        files = data["files"]
        require(isinstance(files, dict) and files, "missing counterexample migration sources")
        base = path.parent / "counterexample-sources"
        require(base.resolve().is_relative_to(corpus.resolve()),
                "counterexample snapshot root escapes intake")
        actual = {p.relative_to(base).as_posix(): sha256(p) for p in base.rglob("*")
                  if p.is_file() and (p.suffix == ".qli" or p.name == "Qargo.toml")}
        require(set(actual) == set(files), "counterexample snapshot inventory changed")
        required = set()
        for project in projects:
            predecessor = selected.get(project, local(corpus, project))
            inventory = {project + "/" + p.relative_to(predecessor).as_posix(): sha256(p)
                         for p in predecessor.rglob("*")
                         if p.is_file() and (p.suffix == ".qli" or p.name == "Qargo.toml")}
            require(inventory, "missing counterexample predecessor source")
            required.update(inventory)
            for source, digest in inventory.items():
                record = files.get(source)
                require(isinstance(record, dict) and set(record) == {"before", "after"} and
                        all(isinstance(record[key], str) and
                            re.fullmatch(r"[0-9a-f]{64}", record[key]) for key in record),
                        "invalid counterexample migration source identity")
                require(record["before"] == digest,
                        "stale counterexample migration predecessor: " + source)
                require(actual[source] == record["after"],
                        "counterexample snapshot changed: " + source)
                before = local(predecessor, str(PurePosixPath(source).relative_to(project)))
                after = local(base, source)
                if data["transformation"] == "language-owned-primitives":
                    from corpus_primitive_migration import canonical_counterexample_primitives
                    translated = (canonical_counterexample_primitives(before.read_bytes(), project)
                                  if before.suffix == ".qli" else before.read_bytes())
                    failure = "counterexample migration changed more than the primitive source translation"
                elif data["transformation"] == "basis-to-classical-function":
                    translated = re.sub(rb"(?m)^(pub )?basis fn\b",
                                        lambda match: (match.group(1) or b"") + b"classical fn",
                                        before.read_bytes())
                    failure = "counterexample migration changed more than the declaration keyword"
                elif data["transformation"] == "capability-operation-naming":
                    from operation_naming import canonical_operation_names
                    translated = canonical_operation_names(before.read_bytes())
                    failure = "counterexample migration changed more than the operation names"
                else:
                    translated = canonical_counterexample_application(before.read_bytes())
                    failure = "counterexample migration changed more than the canonical application"
                require(after.read_bytes() == translated,
                        failure)
            selected[project] = local(base, project)
        require(set(files) == required, "incomplete counterexample migration projects")
        observations = data["observations"]
        require(unique_strings(observations) and observations and
                len({local(path.parent, name) for name in observations}) == len(observations),
                "missing/duplicate counterexample observations")
        for observation_name in observations:
            observation = migration_json(local(path.parent, observation_name))
            require(isinstance(observation, dict) and observation.get("sources") ==
                    {source: record["after"] for source, record in files.items()},
                    "counterexample observation source identity mismatch")
            results = observation.get("results")
            require(isinstance(results, list) and len(results) == len(projects) and
                    all(isinstance(result, dict) for result in results) and
                    {result.get("project") for result in results} == set(projects),
                    "incomplete counterexample observations")
            for result in results:
                require(isinstance(result.get("argv"), list) and result["argv"] and
                        all(isinstance(arg, str) for arg in result["argv"]) and
                        isinstance(result.get("cwd"), str) and result["cwd"] and
                        isinstance(result.get("stdout"), str) and isinstance(result.get("stderr"), str) and
                        type(result.get("exit_code")) is int,
                        "missing counterexample command observation")
                output = json.loads(result["stdout"])
                require(isinstance(output, dict) and output.get("outcome") in ("ok", "error") and
                        (result["exit_code"] == 0) == (output["outcome"] == "ok"),
                        "contradictory counterexample observation")
                negative = negatives.get(result["project"])
                if negative is None:
                    require(result["exit_code"] == 0,
                            "semantic fault migration must remain type-correct")
                else:
                    diagnostics = output.get("diagnostics")
                    require(result["exit_code"] == 1 and isinstance(diagnostics, list) and diagnostics and
                            isinstance(diagnostics[0], dict) and
                            diagnostics[0].get("code") == negative["expected_code"],
                            "negative source migration diagnostic changed")
    return selected


def source_binding(cases, faults, negatives):
    sources = {str(p.resolve().relative_to(CORPUS.resolve())): sha256(p)
               for case in cases + faults + negatives
               for p in sorted(current_project(case).glob("*.qli"))}
    manifest = migration_json(CORPUS / "manifest.json")
    migrations = {name: sha256(local(CORPUS, name))
                  for name in manifest.get("source_migrations", [])}
    counterexample_migrations = {name: sha256(local(CORPUS, name))
                                for name in manifest.get("counterexample_source_migrations", [])}
    current_negatives()
    return dict(oracle_script_sha256=sha256(Path(__file__)),
                manifest_sha256=sha256(CORPUS / "manifest.json"), source_sha256=sources,
                source_migration_sha256=migrations,
                counterexample_source_migration_sha256=counterexample_migrations,
                semantic_fault_manifest_sha256=sha256(CORPUS / "semantic_faults/manifest.json"),
                negative_manifest_sha256=sha256(CORPUS / "negative/manifest.json"),
                current_negative_manifest_sha256=sha256(local(CORPUS, manifest["negative_expectations"]["path"])),
                semantic_fault_source_sha256={str(p.resolve().relative_to(CORPUS.resolve())): sha256(p)
                    for fault in faults for p in sorted(current_project(fault).glob("*.qli"))})


def input_binding(cases, faults, negatives, binary):
    return dict(compiler_sha256=sha256(binary), **source_binding(cases, faults, negatives))


def semantic_probe_count(case, exhaustive):
    if case["kind"] != "unitary":
        return sum(1 for _ in protocol_probes(case))
    dim = 1 << case["qubits"]
    if exhaustive:
        return dim + 2 * dim * dim
    return sum(1 + 2 * len(sampled_rows(reference_column(case, x), x)) for x in range(dim))


QUICK_FAULT_IDS = {"rx_missing_scalar", "swapped_bell_labels", "missing_add_two", "incomplete_swap",
                   "qrom2_qmatch_wrong_arm", "qrom2_qmatch_arm_phase",
                   "teleport_reversed_corrections", "qft_reversed_readout", "overlap_missing_adjoint",
                   "labels_incomplete_erase", "bell_control_missing_scalar", "lcu_shifted_address"}


def representative_entries(cases):
    """Twenty fixed entries, stratified by approved source and existing width."""
    unitary = [case for case in cases if case["kind"] == "unitary"]
    ordered = sorted(unitary, key=lambda case: hashlib.sha256(case["id"].encode()).hexdigest())
    selected, groups = [], set()
    for case in ordered:
        group = (case["id"].split("/")[0], case["qubits"])
        if group not in groups:
            selected.append(case)
            groups.add(group)
    for case in ordered:
        if len(selected) >= 20:
            break
        if case not in selected:
            selected.append(case)
    return {case["id"]: (int.from_bytes(hashlib.sha256(case["id"].encode()).digest()[:8], "big") % (1 << case["qubits"]),
                         int.from_bytes(hashlib.sha256(case["id"].encode()).digest()[8:16], "big") % (1 << case["qubits"]))
            for case in selected}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", nargs="?", type=Path)
    parser.add_argument("--case", action="append", help="restrict execution to a source/case ID; repeat for a batch")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--exhaustive", action="store_true", help="check every complex matrix entry via X/Y interference")
    modes.add_argument("--quick", action="store_true", help="all shipped entries, 20 representative X/Y entry pairs and selected semantic faults")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args(argv)
    if args.quick and not args.binary:
        parser.error("--quick requires an executable; provenance-only validation is a separate mode")
    report = dict(format=1, status="incomplete", failures=[], cases=[], semantic_faults=[], negative_cases=[],
                  created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  exhaustive_unitary_entries=args.exhaustive, upstream_frameworks_executed=False, tolerance=TOLERANCE)
    save_report(args.report, report)
    try:
        report["manifest_sha256"] = sha256(CORPUS / "manifest.json")
        manifest = check_manifest()
        requested = set(args.case or [])
        cases = [c for c in manifest["cases"] if not requested or c["id"] in requested]
        ids = {case["id"] for case in cases}
        unknown = requested - ids
        require(not unknown, "unknown corpus case: " + ", ".join(sorted(unknown)))
        if not args.binary:
            report.update(status="passed", scope="provenance only", case_count=len(manifest["cases"]))
            print(f"Corpus policy, provenance, notices and authoring snapshots: passed ({len(manifest['cases'])} cases / 3 sources)")
            return 0
        binary = args.binary.resolve()
        faults = [f for f in semantic_fault_cases() if f["reference"] in ids]
        negatives = current_negatives()
        quick_probes = None
        if args.quick:
            all_faults = semantic_fault_cases()
            require(QUICK_FAULT_IDS <= {fault["id"] for fault in all_faults}, "quick semantic fault inventory changed")
            faults = [fault for fault in faults if fault["id"] in QUICK_FAULT_IDS]
            quick_probes = {identifier: entry for identifier, entry in representative_entries(manifest["cases"]).items()
                            if identifier in ids}
            report.update(validation_mode="quick-representative-v1", representative_entries=quick_probes,
                          omitted_semantic_fault_ids=sorted(fault["id"] for fault in all_faults
                              if fault["reference"] in ids and fault["id"] not in QUICK_FAULT_IDS))
        binding = input_binding(cases, faults, negatives, binary)
        report.update(binding, expected_ids={name: [case["id"] for case in items] for name, items in
                      [("cases", cases), ("semantic_faults", faults), ("negative_cases", negatives)]})
        report["project_version"] = tomllib.loads((ROOT / "Cargo.toml").read_text())["package"]["version"]
        save_report(args.report, report)
        run_checks(cases, faults, negatives, binary, args.exhaustive, report, args.report, quick_probes)
        require(binding == input_binding(cases, faults, negatives, binary), "validation inputs changed during the run")
        report["status"] = "failed" if report["failures"] else "passed"
    except (Exception, KeyboardInterrupt) as error:
        record_failure(report, "run", ", ".join(args.case) if args.case else None, error)
        report["status"] = "failed"
    finally:
        save_report(args.report, report)
    if report["status"] != "passed":
        print(json.dumps(report["failures"], indent=2), file=sys.stderr)
        return 1
    print(f"Passed {len(report['cases'])} cases, {sum(r['semantic_probes'] for r in report['cases'])} semantic probes and {len(report['negative_cases'])} rejection cases; detected {len(report['semantic_faults'])} type-correct semantic faults; upstream frameworks not executed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
