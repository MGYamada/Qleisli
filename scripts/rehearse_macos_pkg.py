"""Build and exercise an unsigned macOS component package from a local paired build.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import math
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import tempfile
import tomllib
from xml.etree import ElementTree

import rust_notices
from audit_macos_native import inspect as inspect_macho, version_number
from check_qleisli_sources import file_digest
from check_ratification_packet import PacketError, json_object
from check_release_ready import require
from check_v031_first_use import PROJECT, SOURCE
from check_v032_wide_package import WIDE_VERSIONS, check as check_wide_phase

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {"aarch64-apple-darwin": "arm64", "x86_64-apple-darwin": "x86_64"}
REHEARSAL_ROOT = Path("/Library/Qleisli-Rehearsal")
CLI = "bin/qleisli"
CHECKER = "bin/qleisli-kernel"
GMP = "lib/libgmp.10.dylib"
GMP_LICENSES = ("COPYINGv2", "COPYINGv3", "COPYING.LESSERv3")
INSTALLER_ENV = dict(LC_ALL="C", PATH="/usr/bin:/bin:/usr/sbin:/sbin")


def rehearsal_component(target, version):
    architecture = TARGETS[target].replace("_", "-")
    return f"io.github.mgyamada.qleisli.rehearsal.{architecture}", str(REHEARSAL_ROOT / version)


def run(*command, cwd=None, env=INSTALLER_ENV, timeout=120, runner=subprocess.run):
    process = runner(command, cwd=cwd, env=env, capture_output=True, timeout=timeout)
    require(process.returncode == 0,
            f"{command[0]} exited with status {process.returncode}: "
            f"{(process.stderr or process.stdout).decode(errors='replace').strip()}")
    return process.stdout


def inventory(root):
    entries = {}
    for path in (root, *sorted(root.rglob("*"))):
        relative = path.relative_to(root).as_posix()
        metadata = path.lstat()
        mode = metadata.st_mode
        if stat.S_ISDIR(mode):
            entries[relative] = dict(mode=f"{mode:o}")
        else:
            require(stat.S_ISREG(mode), f"unexpected payload file type: {relative}")
            entries[relative] = dict(mode=f"{mode:o}", size=metadata.st_size, sha256=file_digest(path))
    return entries


def readback(expanded, expected, identifier, version, install_location):
    require({entry.name for entry in expanded.iterdir()} == {"Bom", "PackageInfo", "Payload"},
            "expected one flat component with a payload and no installer scripts")
    metadata = ElementTree.parse(expanded / "PackageInfo").getroot()
    require(metadata.tag == "pkg-info" and metadata.get("identifier") == identifier
            and metadata.get("version") == version and metadata.get("install-location") == install_location
            and metadata.get("relocatable") == "false" and metadata.get("auth") == "root",
            "package metadata differs from the requested component")
    payload = expanded / "Payload"
    actual = inventory(payload)
    require(actual == expected, "expanded payload paths, modes or bytes differ from the staged inventory")
    require(rust_notices.PAYLOAD in actual
            and actual[rust_notices.PAYLOAD].get("mode") == "100644"
            and rust_notices.matches(ROOT, (payload / rust_notices.PAYLOAD).read_bytes()),
            "missing or changed Rust dependency notices")
    bom = run("/usr/bin/lsbom", "-pfmug", expanded / "Bom").decode().splitlines()
    expected_bom = [f"{'.' if path == '.' else './' + path}\t{entry['mode']}\t0\t0"
                    for path, entry in expected.items()]
    require(sorted(bom) == sorted(expected_bom), "package BOM differs from the root:wheel staged inventory")
    return payload


def stage(payload, files, target, host_macos, minimum_macos=None):
    host_version = version_number(host_macos)
    minimum_versions = {}
    payload.mkdir(mode=0o755)
    for name, source in files.items():
        require(stat.S_ISREG(source.lstat().st_mode), f"expected a regular input file: {source}")
        path = payload / name
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, path)
        path.chmod(0o755 if name in {CLI, CHECKER} else 0o644)
        if name in {CLI, CHECKER, GMP}:
            kind = "DYLIB" if name == GMP else "EXECUTE"
            minimum = inspect_macho(path, target, kind)["deployment"]["minimum"]
            require(version_number(minimum) <= host_version,
                    f"{name} declares minimum macOS {minimum}, newer than the rehearsal host {host_macos}")
            require(minimum_macos is None or name == GMP or version_number(minimum) == version_number(minimum_macos),
                    f"{name} declares minimum macOS {minimum}, not the reviewed floor {minimum_macos}")
            minimum_versions[name] = minimum
    for directory in (payload, *payload.rglob("*")):
        if directory.is_dir():
            directory.chmod(0o755)
    return minimum_versions


def first_use(payload, *, runner=subprocess.run):
    with tempfile.TemporaryDirectory(prefix="qleisli-pkg-first-use-") as temporary:
        root = Path(temporary).resolve()
        first_qubit = root / "first-qubit"
        bell = root / "bell"
        for directory in (root / "home", root / "tmp", first_qubit / "src"):
            directory.mkdir(parents=True)
        (first_qubit / "Qlirgo.toml").write_text(PROJECT, encoding="utf-8")
        (first_qubit / "src" / "main.qli").write_text(SOURCE, encoding="utf-8")
        shutil.copytree(ROOT / "examples" / "bell", bell)
        env = dict(HOME=str(root / "home"), PATH=str(payload / "bin"),
                   TMPDIR=str(root / "tmp"), LC_ALL="C")
        results = {}
        projects = {"first-qubit": (first_qubit / "src", {(True,): 1.0}),
                    "bell": (bell, {(False, False): 0.5, (True, True): 0.5})}
        for name, (project, probabilities) in projects.items():
            observations = {}
            for operation, options in (("check", ()), ("run", ()),
                                       ("sample", ("--shots=4", "--seed=7"))):
                raw = run(payload / CLI, operation, project, "--format=json", *options,
                          cwd=root, env=env, runner=runner)
                report = json_object(raw, f"{name} {operation}")
                require(report.get("format") == "qleisli.result" and report.get("version") == 1
                        and report.get("command") == operation and report.get("outcome") == "ok",
                        f"unexpected {operation} result: {report}")
                observations[operation] = report["result"]
            checked = observations["check"]
            native = checked["native_decisions"]
            require(checked["checker_paths"] == [str(payload / CHECKER)]
                    and native["complete"] is True and native["requests_checked"] > 0,
                    "first use did not complete native requests through the expanded checker")
            rows = observations["run"]["distribution"]
            actual = {tuple(row["bits"]): row["probability"] for row in rows}
            require(len(rows) == len(probabilities) and actual.keys() == probabilities.keys()
                    and all(math.isclose(actual[bits], value, abs_tol=1e-12, rel_tol=0)
                            for bits, value in probabilities.items()), "unexpected first-use distribution")
            samples = [row["bits"] for row in observations["sample"]["shots"]]
            require(len(samples) == 4 and all(tuple(bits) in probabilities for bits in samples),
                    "unexpected first-use samples")
            results[name] = dict(
                native_requests=native["requests_checked"], distribution=rows, samples=samples)
        return results


def rehearse(args):
    architecture = TARGETS[args.target]
    require(platform.system() == "Darwin" and platform.machine() == architecture,
            f"run the rehearsal in a {architecture} macOS environment")
    host_macos = run("/usr/bin/sw_vers", "-productVersion").decode().strip()
    version = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))["package"]["version"]
    require(re.fullmatch(r"[0-9]+(?:\.[0-9]+){2}", version), "expected a numeric checkout version")
    identifier, install_location = rehearsal_component(args.target, version)
    output = args.output_directory.resolve(strict=True) / f"qleisli-{version}-{args.target}-rehearsal.pkg"
    require(not os.path.lexists(output), f"output already exists: {output}")

    require(rust_notices.matches(ROOT, rust_notices.render(ROOT)),
            "regenerate Rust dependency notices from the locked archives before packaging")
    files = {CLI: args.cli, CHECKER: args.checker, rust_notices.PAYLOAD: ROOT / rust_notices.SOURCE,
             "share/licenses/Qleisli/LICENSE": ROOT / "LICENSE", "share/licenses/Qleisli/NOTICE": ROOT / "NOTICE"}
    if args.gmp:
        require(args.gmp_source, "supply the GMP source directory containing its license texts")
        files[GMP] = args.gmp
    if args.gmp_source:
        files.update({f"share/licenses/GMP/{name}": args.gmp_source / name for name in GMP_LICENSES})
    for notice in args.notice:
        require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", notice.name), f"invalid notice name: {notice.name}")
        name = f"share/licenses/third-party/{notice.name}"
        require(name.casefold() not in {existing.casefold() for existing in files},
                f"duplicate notice filename: {notice.name}")
        files[name] = notice

    with tempfile.TemporaryDirectory(prefix=".qleisli-pkg-", dir=output.parent) as temporary:
        root = Path(temporary).resolve()
        payload = root / "stage"
        package = root / output.name
        expanded = root / "expanded"
        minimum_versions = stage(payload, files, args.target, host_macos, args.minimum_macos)
        expected = inventory(payload)
        run("/usr/bin/pkgbuild", "--root", payload, "--identifier", identifier, "--version", version,
            "--install-location", install_location, "--ownership", "recommended", package)
        archive = dict(sha256=file_digest(package), size=package.stat().st_size)
        run("/usr/sbin/pkgutil", "--expand-full", package, expanded)
        installed = readback(expanded, expected, identifier, version, install_location)
        observations = first_use(installed)
        wide_result = {}
        if version in WIDE_VERSIONS or args.wide_phase:
            wide_result["wide_phase"] = check_wide_phase(installed, expected[CLI]["sha256"],
                                                       expected[CHECKER]["sha256"], version=version)
        require(inventory(installed) == expected, "first use changed the extracted payload")
        require(file_digest(package) == archive["sha256"], "rehearsal changed the package bytes")
        os.link(package, output)
    return dict(format="qleisli.macos-pkg-rehearsal", version=1, target=args.target, checkout_version=version,
                archive=dict(filename=output.name, **archive), identifier=identifier,
                install_location=install_location, payload=expected, first_use=observations,
                deployment=dict(host_macos=host_macos, image_minimum_macos=minimum_versions,
                                **({"minimum_macos": args.minimum_macos} if args.minimum_macos else {})),
                **wide_result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", required=True, choices=TARGETS)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--output-directory", type=Path, required=True)
    parser.add_argument("--gmp", type=Path, help="optional bundled libgmp.10.dylib")
    parser.add_argument("--gmp-source", type=Path, help="GMP source directory with upstream license texts")
    parser.add_argument("--notice", type=Path, action="append", default=[], help="additional third-party notice")
    parser.add_argument("--wide-phase", action="store_true", help="require wide-phase probes (automatic for supported wide-phase versions)")
    parser.add_argument("--minimum-macos", help="reviewed deployment floor that both executables must declare")
    args = parser.parse_args()
    try:
        print(json.dumps(rehearse(args), indent=2, sort_keys=True))
    except (OSError, PacketError, ValueError, ElementTree.ParseError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"macOS package rehearsal failed: {error}\n")


if __name__ == "__main__":
    main()
