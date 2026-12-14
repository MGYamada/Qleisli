"""Select explicitly migrated source fixtures without rewriting historical inputs.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat

ROOT = Path(__file__).resolve().parents[1]
MANIFEST_NAMES = ("Qlirgo.toml", "Qargo.toml")
MAP = ROOT / "tests/fixtures/frontend_v030/ordinary-type-client-integration/source-map.json"
# Relative to ROOT at selection time, including isolated unit-test roots.
NAMESPACE_MAP = "tests/fixtures/frontend_v030/stdlib-semantic-namespaces/namespace-source-map.json"
COHERENT_MAP = "tests/fixtures/frontend_v030/coherent-basis/source-map.json"
CHECKED_MAP = "tests/fixtures/frontend_v030/checked-operation/source-map.json"
CLASSICAL_MAP = "tests/fixtures/frontend_v030/classical-functions/source-map.json"
CLIENT_CONST_MAP = "tests/fixtures/frontend_v030/const-client-headers/source-map.json"
RETIRED_OPERATION_MAP = "tests/fixtures/frontend_v030/retired-operation-spellings/source-map.json"
CAPABILITY_NAMING_MAP = "tests/fixtures/frontend_v030/capability-naming/source-map.json"
ISOMETRY_MAP = "tests/fixtures/frontend_v030/isometry-vocabulary/source-map.json"
PUBLIC_EFFECTS_MAP = "tests/fixtures/frontend_v030/public-effects/source-map.json"
APPLICATION_MAP = "tests/fixtures/frontend_v030/operation-application/source-map.json"
CONST_MAP = "tests/fixtures/frontend_v030/const-parameters/source-map.json"
PRIMITIVE_MAP = "tests/fixtures/frontend_v030/language-primitives/source-map.json"
QFOR_MAP = "tests/fixtures/frontend_v030/qfor/source-map.json"


def _read_map(path):
    def unique_fields(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate source migration JSON field: {key}")
            result[key] = value
        return result
    data = json.loads(path.read_text(), object_pairs_hook=unique_fields)
    if not isinstance(data, dict) or not isinstance(data.get("projects"), list):
        raise ValueError("invalid source migration projects")
    return data


def _local(base, relative):
    if not isinstance(relative, str) or not relative:
        raise ValueError("invalid source migration path")
    path = PurePosixPath(relative)
    if (path.is_absolute() or path.as_posix() != relative or
            any(part in (".", "..") for part in path.parts) or relative == "."):
        raise ValueError(f"escaping or noncanonical source migration path: {relative}")
    result = base / relative
    if not result.resolve().is_relative_to(base.resolve()):
        raise ValueError(f"escaping source migration path: {relative}")
    return result


def _projects(data, before_field, label):
    projects = {}
    destinations = set()
    for entry in data["projects"]:
        if not isinstance(entry, dict) or set(entry) != {before_field, "current_path", "files"}:
            raise ValueError(f"invalid {label} source migration")
        before = entry[before_field]
        current = entry["current_path"]
        before_directory = _local(ROOT, before)
        current_directory = _local(ROOT, current)
        if before in projects or current in destinations:
            raise ValueError(f"missing or duplicate {label} source migration: {before}")
        projects[before] = entry
        destinations.add(current)
        hash_field = "historical_sha256" if before_field == "historical_path" else "before_sha256"
        before_files, _ = _recorded_files(entry, hash_field)
        for directory in (before_directory, current_directory):
            for relative in before_files:
                _local(directory, relative)
    return projects


def _project_input(path):
    return path.suffix == ".qli" or path.name in MANIFEST_NAMES


def _recorded_files(entry, before_field):
    files = entry["files"]
    if not isinstance(files, list) or not files:
        raise ValueError("missing source fixture inventory")
    before, current = {}, {}
    for file in files:
        if not isinstance(file, dict) or set(file) != {"path", before_field, "current_sha256"}:
            raise ValueError("invalid source fixture inventory")
        path = file["path"]
        _local(ROOT, path)
        if path in before:
            raise ValueError(f"duplicate source fixture file: {path}")
        if not _project_input(PurePosixPath(path)):
            raise ValueError(f"non-source fixture file: {path}")
        for field in (before_field, "current_sha256"):
            if not isinstance(file[field], str) or not re.fullmatch(r"[0-9a-f]{64}", file[field]):
                raise ValueError(f"invalid source fixture hash: {path}")
        before[path] = file[before_field]
        current[path] = file["current_sha256"]
    return before, current


def _inventory(directory):
    result = {}
    for path in sorted(directory.rglob("*")):
        if _project_input(path) and path.is_file():
            relative = path.relative_to(directory).as_posix()
            _local(directory, relative)
            result[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
    return result


def _verify_pair(before, current, entry, before_field):
    before_files, current_files = _recorded_files(entry, before_field)
    for directory, expected in ((before, before_files), (current, current_files)):
        for relative in expected:
            _local(directory, relative)
        if _inventory(directory) != expected:
            raise ValueError(f"source fixture identity changed: {directory}")


def _file_entries(data, label):
    if not isinstance(data.get("files"), list):
        raise ValueError(f"invalid {label} source file migrations")
    entries, destinations = {}, set()
    for entry in data["files"]:
        if not isinstance(entry, dict) or set(entry) != {
                "before_path", "current_path", "before_sha256", "current_sha256"}:
            raise ValueError(f"invalid {label} source file migration")
        for field in ("before_path", "current_path"):
            relative = entry[field]
            _local(ROOT, relative)
            if PurePosixPath(relative).suffix != ".qli":
                raise ValueError(f"non-source fixture file: {relative}")
        before, current = entry["before_path"], entry["current_path"]
        if before in entries or current in destinations:
            raise ValueError(f"duplicate {label} source file migration: {before}")
        for field in ("before_sha256", "current_sha256"):
            if not isinstance(entry[field], str) or not re.fullmatch(r"[0-9a-f]{64}", entry[field]):
                raise ValueError(f"invalid source fixture hash: {before}")
        entries[before] = entry
        destinations.add(current)
    return entries


def _migration_maps(stop_before=None):
    maps = []
    for relative, format_name, label in (
            (NAMESPACE_MAP, "qleisli.semantic-namespace-source-map", "semantic namespace"),
            (COHERENT_MAP, "qleisli.coherent-basis-source-map", "coherent basis"),
            (CHECKED_MAP, "qleisli.checked-operation-source-map", "checked operation"),
            (CLASSICAL_MAP, "qleisli.classical-function-source-map", "classical function"),
            (QFOR_MAP, "qleisli.qfor-source-map", "quantum fold"),
            (CONST_MAP, "qleisli.const-parameter-source-map", "const parameter"),
            (APPLICATION_MAP, "qleisli.operation-application-source-map", "operation application"),
            (CLIENT_CONST_MAP, "qleisli.const-client-source-map", "const client"),
            (RETIRED_OPERATION_MAP, "qleisli.retired-operation-source-map", "retired operation"),
            (CAPABILITY_NAMING_MAP, "qleisli.capability-naming-source-map", "capability naming"),
            (ISOMETRY_MAP, "qleisli.isometry-vocabulary-source-map", "isometry vocabulary"),
            (PUBLIC_EFFECTS_MAP, "qleisli.public-effect-source-map", "public effect"),
            (PRIMITIVE_MAP, "qleisli.language-primitive-source-map", "language primitive")):
        if relative == stop_before:
            break
        path = _local(ROOT, relative)
        if not path.is_file():
            raise ValueError(f"missing {label} source map: {path}")
        data = _read_map(path)
        if (data.get("format") != format_name or
                type(data.get("version")) is not int or data["version"] != 1):
            raise ValueError(f"invalid {label} source map")
        files = _file_entries(data, label)
        # Validate even unselected project metadata; a file selector cannot
        # turn a malformed or escaping recorded project into a fallback.
        projects = _projects(data, "before_path", "namespace" if label == "semantic namespace"
                             else label)
        maps.append((files, projects))
    return maps


def current_source_file(historical):
    """Check each explicit file migration and return its final .qli path."""
    historical = Path(historical)
    if not historical.is_absolute():
        historical = ROOT / historical
    key = historical.relative_to(ROOT).as_posix()
    current = _local(ROOT, key)
    if PurePosixPath(key).suffix != ".qli":
        raise ValueError(f"non-source fixture file: {key}")
    for files, _ in _migration_maps():
        entry = files.get(current.relative_to(ROOT).as_posix())
        if entry is None:
            continue
        selected = _local(ROOT, entry["current_path"])
        for path, field in ((current, "before_sha256"), (selected, "current_sha256")):
            if (not path.is_file() or
                    hashlib.sha256(path.read_bytes()).hexdigest() != entry[field]):
                raise ValueError(f"source fixture identity changed: {path}")
        current = selected
    return current


def current_source_fixture(historical):
    """Check each explicit migration link and return its final project path."""
    historical = Path(historical)
    key = historical.relative_to(ROOT).as_posix()
    _local(ROOT, key)
    entry = _projects(_read_map(MAP), "historical_path", "explicit").get(key)
    if entry is None:
        raise ValueError(f"missing or duplicate explicit source migration: {key}")
    current = _local(ROOT, entry["current_path"])
    _verify_pair(historical, current, entry, "historical_sha256")
    for _, projects in _migration_maps():
        next_entry = projects.get(current.relative_to(ROOT).as_posix())
        if next_entry is not None:
            selected = _local(ROOT, next_entry["current_path"])
            _verify_pair(current, selected, next_entry, "before_sha256")
            current = selected
    return current


def source_hashes(project):
    """Hash .qli, Qlirgo.toml and Qargo.toml files by project-relative path.

    --check reports inherited manifests separately in ancestor_manifest_sha256.
    """
    return _inventory(project)


def _ancestor_manifest_hashes(project, sources):
    """Record the nearest inherited manifests without extending the pinned tree."""
    if any(name in sources for name in MANIFEST_NAMES):
        return {}
    for directory in project.parents:
        if not directory.is_relative_to(ROOT):
            break
        hashes = {}
        for name in MANIFEST_NAMES:
            path = directory / name
            try:
                mode = path.lstat().st_mode
            except FileNotFoundError:
                continue
            if not stat.S_ISREG(mode):
                raise ValueError(f"invalid inherited fixture manifest: {path}")
            relative = path.relative_to(ROOT).as_posix()
            _local(ROOT, relative)
            hashes[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
        if hashes:
            return hashes
    raise ValueError(f"no fixture manifest in repository for {project}")


def current_source_project(path):
    """Select only registered project roots, checking their complete link chain.

    Accept a historical, intermediate or final registered project path. Starting
    from a later snapshot still checks every recorded predecessor. No commands,
    observers or diagnostic records are read or executed by this selector.
    """
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    key = path.relative_to(ROOT).as_posix()
    _local(ROOT, key)
    initial = _projects(_read_map(MAP), "historical_path", "explicit")
    stages = [(initial, "historical_path", "historical_sha256")]
    stages.extend((projects, "before_path", "before_sha256")
                  for _, projects in _migration_maps())
    forward, backward = {}, {}
    for stage, (projects, before_field, hash_field) in enumerate(stages):
        for entry in projects.values():
            before, current = entry[before_field], entry["current_path"]
            if before in forward or current in backward:
                raise ValueError("ambiguous source project migration chain")
            edge = (stage, before, current, entry, hash_field)
            forward[before] = edge
            backward[current] = edge
    # Every link must follow the declared migration order, even if unselected.
    for before, edge in forward.items():
        predecessor = backward.get(before)
        if predecessor is not None and predecessor[0] >= edge[0]:
            raise ValueError("unordered or cyclic source project migration chain")
    if key not in forward and key not in backward:
        raise ValueError(f"unregistered source project: {key}")
    first = key
    while first in backward:
        first = backward[first][1]
    current = first
    while current in forward:
        _, before, selected, entry, hash_field = forward[current]
        _verify_pair(_local(ROOT, before), _local(ROOT, selected), entry, hash_field)
        current = selected
    return _local(ROOT, current)


def main(argv=None):
    """Check one explicitly migrated project with the selected compiler."""
    import argparse
    import subprocess

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", required=True, type=Path, metavar="COMPILER")
    parser.add_argument("project", type=Path)
    args = parser.parse_args(argv)
    try:
        project = current_source_project(args.project)
        command = [str(args.check.resolve()), "check", str(project)]
        sources = source_hashes(project)
        print(json.dumps(dict(historical_project=str(args.project),
                              executed_project=str(project),
                              source_sha256=sources,
                              ancestor_manifest_sha256=_ancestor_manifest_hashes(project, sources),
                              command=command)), flush=True)
        return subprocess.run(command, check=False).returncode
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    raise SystemExit(main())
