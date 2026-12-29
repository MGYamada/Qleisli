#!/usr/bin/env python3
"""Build and test the pinned static GMP archive for one paired native target.

packaging/baselines.toml fixes the source digest, the configure triple, the
expected generic mpn path and the deployment floor. The receipt records what
configure selected, so a reviewer can check that the archive holds generic code
that runs on every host of the target, and binds the installed header and archive
by digest.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import signal
import subprocess
import sys
import tarfile
import tempfile

if sys.version_info < (3, 11):
    sys.exit("build_pinned_gmp.py requires Python 3.11 or later. Check python3 --version.")

import tomllib

ROOT = Path(__file__).resolve().parents[1]
BASELINES = ROOT / "packaging/baselines.toml"
RECEIPT = "qleisli.gmp-build"
SHA = re.compile(r"[0-9a-f]{64}")
DARWIN_TARGETS = {"arm64": "aarch64-apple-darwin", "x86_64": "x86_64-apple-darwin"}
LINUX_TARGET = "x86_64-unknown-linux-gnu"
# Pass only the host search and working paths. Diagnose common configure,
# make and tool overrides explicitly, and drop all other unlisted variables.
HOST_PATHS = ("PATH", "HOME", "TMPDIR")
AMBIENT = ("CC", "CFLAGS", "CPPFLAGS", "LDFLAGS", "LIBS", "ABI", "MPN_PATH", "CC_FOR_BUILD", "CONFIG_SITE",
           "MAKE", "MAKEFLAGS", "GNUMAKEFLAGS", "MFLAGS", "MAKEFILES", "AR", "ARFLAGS", "RANLIB", "NM", "M4",
           "CPP", "AS", "LD")
FAILED_TESTS = ("FAIL", "XPASS", "ERROR")


class BuildError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise BuildError(message)


def file_digest(path):
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def output(command, **options):
    return subprocess.run(command, check=True, capture_output=True, text=True, timeout=120, **options).stdout


def load_baselines(path=BASELINES):
    data = tomllib.loads(Path(path).read_text(encoding="utf-8"))
    require(data.get("format") == "qleisli.native-baselines" and data.get("version") == 1,
            "unexpected native baseline format")
    gmp = data["gmp"]
    require(re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", gmp["version"]) and SHA.fullmatch(gmp["sha256"])
            and type(gmp["size"]) is int and gmp["size"] > 0 and gmp["tarball"] == f"gmp-{gmp['version']}.tar.xz"
            and gmp["urls"] and all(url.startswith("https://") and url.endswith("/" + gmp["tarball"])
                                    for url in gmp["urls"]),
            "invalid pinned GMP source entry")
    for target, entry in data["targets"].items():
        path = entry["gmp_path"]
        require(isinstance(entry["gmp_triple"], str) and isinstance(path, list) and path
                and all(isinstance(item, str) for item in path) and path[-1] == "generic",
                f"invalid GMP configuration for {target}")
        if target.endswith("-apple-darwin"):
            require(re.fullmatch(r"[0-9]+\.[0-9]+", entry["minimum_macos"]), f"invalid macOS floor for {target}")
        else:
            require(re.fullmatch(r"[0-9]+\.[0-9]+", entry["glibc"]) and ":" in entry["os_release"],
                    f"invalid Linux baseline for {target}")
    return data


def target_entry(baselines, target):
    require(target in baselines["targets"], f"no reviewed baseline for {target}")
    return baselines["targets"][target]


def host_target():
    system, machine = platform.system(), platform.machine()
    if system == "Darwin" and machine in DARWIN_TARGETS:
        if machine == "x86_64":
            # An Intel process translated on Apple Silicon also reports x86_64.
            translated = subprocess.run(["/usr/sbin/sysctl", "-in", "sysctl.proc_translated"],
                                        capture_output=True, text=True, timeout=10)
            require(translated.returncode == 0 and translated.stdout.strip() in {"", "0"},
                    "build the x86_64 macOS archive on an Intel Mac without Rosetta translation")
        return DARWIN_TARGETS[machine]
    if system == "Linux" and machine == "x86_64":
        return LINUX_TARGET
    raise BuildError(f"no paired native target for {system} {machine}")


def verify_source(tarball, gmp):
    require(Path(tarball).is_file() and Path(tarball).stat().st_size == gmp["size"]
            and file_digest(tarball) == gmp["sha256"], f"{tarball} is not the pinned GMP {gmp['version']} source")


def fetch_source(work, gmp):
    work.mkdir(parents=True, exist_ok=True)
    tarball = work / gmp["tarball"]
    if tarball.exists():
        verify_source(tarball, gmp)
        return tarball
    with tempfile.TemporaryDirectory(prefix="gmp-download-", dir=work) as temporary:
        download = Path(temporary) / tarball.name
        for url in gmp["urls"]:
            command = ["curl", "--disable", "--fail", "--silent", "--show-error", "--location",
                       "--retry", "3", "--proto", "=https", "--proto-redir", "=https",
                       "--connect-timeout", "12", "--max-time", "120", "--max-filesize",
                       str(gmp["size"]), "--output", str(download), url]
            try:
                subprocess.run(command, check=True, timeout=150)
                verify_source(download, gmp)
            except (BuildError, subprocess.SubprocessError) as error:
                print(f"GMP source from {url}: {error}", file=sys.stderr)
                continue
            download.replace(tarball)
            return tarball
    raise BuildError("Could not acquire the pinned GMP source from any reviewed origin")


def build_environment(entry, base):
    present = sorted(name for name in AMBIENT if base.get(name))
    require(not present, f"unset {', '.join(present)}: the reviewed table fixes the GMP configuration")
    environment = {name: base[name] for name in HOST_PATHS if name in base}
    environment.update(LC_ALL="C", ZERO_AR_DATE="1")
    if "minimum_macos" in entry:
        require(base.get("MACOSX_DEPLOYMENT_TARGET") in (None, "", entry["minimum_macos"]),
                "MACOSX_DEPLOYMENT_TARGET differs from the reviewed baseline")
        environment["MACOSX_DEPLOYMENT_TARGET"] = entry["minimum_macos"]
    return environment


def configure_argv(source, entry, prefix):
    triple = entry["gmp_triple"]
    return [str(source / "configure"), f"--build={triple}", f"--host={triple}",
            "--disable-shared", "--enable-static", "--with-pic", f"--prefix={prefix}"]


def parse_config_log(text):
    """Return the configure selections that the receipt binds."""
    sections = text.split("## Output variables. ##", 1)
    require(len(sections) == 2, "config.log has no output variables")
    selected = {}
    for name in ("host", "build", "ABI", "CC", "CFLAGS", "GMP_LIMB_BITS"):
        values = re.findall(rf"(?m)^{name}='([^'\n]*)'$", sections[1])
        require(values, f"config.log does not record {name}")
        selected[name] = values[0]
    paths = re.findall(r"(?m)^path=(.*)$", text)
    require(len(paths) == 1, "config.log must record one mpn path")
    selected["path"] = paths[0].split()
    return selected


def parse_header(text):
    def define(name, pattern=r"([0-9]+)"):
        values = re.findall(rf"(?m)^#define {name}\s+{pattern}\s*$", text)
        require(len(values) == 1, f"gmp.h must define {name} once")
        return values[0]
    version = ".".join(define(name) for name in
                       ("__GNU_MP_VERSION", "__GNU_MP_VERSION_MINOR", "__GNU_MP_VERSION_PATCHLEVEL"))
    return dict(version=version, limb_bits=int(define("GMP_LIMB_BITS")), nail_bits=int(define("GMP_NAIL_BITS")),
                cflags=define("__GMP_CFLAGS", r'"([^"\n]*)"'))


def parse_check_log(text):
    totals = {}
    for name, count in re.findall(r"(?m)^# (TOTAL|PASS|SKIP|XFAIL|FAIL|XPASS|ERROR):\s+([0-9]+)$", text):
        totals[name] = totals.get(name, 0) + int(count)
    require(totals.get("PASS", 0) > 0 and not any(totals.get(name, 0) for name in FAILED_TESTS),
            "GMP's make check did not pass cleanly")
    return totals


def archive_members(library, environment):
    names = output(["ar", "t", str(library)], env=environment).splitlines()
    members = [name for name in names if name and not name.startswith(("__.SYMDEF", "/"))]
    require(members and all(name.endswith(".o") for name in members), "unexpected GMP archive members")
    return members


def archive_minimum_macos(library, members, floor, environment):
    listing = output(["otool", "-l", str(library)], env=environment)
    minimums = re.findall(r"(?m)^\s*minos ([0-9.]+)$", listing)
    require("LC_VERSION_MIN_MACOSX" not in listing and len(minimums) == len(members)
            and set(minimums) == {floor}, f"every GMP object must declare minimum macOS {floor}")
    return floor


def host_facts(entry, compiler, environment):
    facts = dict(compiler=output([compiler, "--version"], env=environment).splitlines()[0])
    if "minimum_macos" in entry:
        facts.update(macos=output(["sw_vers", "-productVersion"], env=environment).strip(),
                     sdk=output(["xcrun", "--show-sdk-version"], env=environment).strip())
    else:
        release = dict(re.findall(r'(?m)^([A-Z_]+)="?([^"\n]*)"?$', Path("/etc/os-release").read_text()))
        facts.update(os_release=f"{release.get('ID')}:{release.get('VERSION_ID')}",
                     glibc=output(["getconf", "GNU_LIBC_VERSION"], env=environment).strip())
        require(facts["os_release"] == entry["os_release"] and facts["glibc"] == f"glibc {entry['glibc']}",
                f"expected {entry['os_release']} with glibc {entry['glibc']}")
    return facts


def check_selection(selected, header, entry):
    triple = entry["gmp_triple"]
    require(selected["host"] == triple and selected["build"] == triple, "configure changed the target triple")
    require(selected["path"] == entry["gmp_path"],
            f"configure selected mpn path {selected['path']}, not the generic {entry['gmp_path']}")
    require(selected["ABI"] == "64" and selected["GMP_LIMB_BITS"] == "64", "expected the 64-bit GMP ABI")
    require("native" not in selected["CFLAGS"] and header["cflags"] == selected["CFLAGS"],
            "GMP compiler flags differ between configure and gmp.h")
    require(header["limb_bits"] == 64 and header["nail_bits"] == 0, "expected 64-bit limbs without nails")


def run_step(command, directory, environment, stream, minutes, log):
    """Run one build step in its own process group; a hung test fails the step instead of the job."""
    process = subprocess.Popen(command, cwd=directory, env=environment, stdout=stream, stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        code = process.wait(timeout=minutes * 60)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        process.wait()
        raise BuildError(f"{' '.join(command[:2])} did not finish within {minutes} minutes; see {log}") from None
    require(code == 0, f"{' '.join(command[:2])} failed; see {log}")


def build(target, tarball, work, baselines, *, environment=os.environ, jobs=None):
    entry = target_entry(baselines, target)
    require(host_target() == target, f"build the {target} archive on a native {target} host")
    environment = build_environment(entry, environment)
    gmp = baselines["gmp"]
    verify_source(tarball, gmp)
    work = Path(work).resolve(strict=True)
    source, build_directory = work / f"gmp-{gmp['version']}", work / "gmp-build"
    prefix, evidence = work / "gmp-install", work / "evidence"
    require(not any(path.exists() for path in (source, build_directory, prefix)),
            "choose a work directory without an earlier GMP build")
    evidence.mkdir(exist_ok=True)
    with tarfile.open(tarball) as archive:
        require({member.name.split("/", 1)[0] for member in archive.getmembers()} == {source.name},
                "unexpected GMP source layout")
        archive.extractall(work, filter="data")
    build_directory.mkdir()
    jobs = str(jobs or os.cpu_count() or 1)
    argv = configure_argv(source, entry, prefix)
    log = evidence / "gmp-build.log"
    steps = ((argv, 15), (["make", f"-j{jobs}"], 30), (["make", f"-j{jobs}", "check"], 20), (["make", "install"], 10))
    with open(log, "wb") as stream:
        for command, minutes in steps:
            stream.write(f"$ {' '.join(command)}\n".encode())
            stream.flush()
            run_step(command, build_directory, environment, stream, minutes, log)
    selected = parse_config_log((build_directory / "config.log").read_text(errors="replace"))
    header_path, library = prefix / "include/gmp.h", prefix / "lib/libgmp.a"
    header = parse_header(header_path.read_text())
    require(header["version"] == gmp["version"], "installed gmp.h reports another GMP version")
    check_selection(selected, header, entry)
    libraries = sorted(path.name for path in (prefix / "lib").iterdir() if path.name.startswith("libgmp"))
    require(libraries == ["libgmp.a", "libgmp.la"], f"expected only the static GMP archive, found {libraries}")
    members = archive_members(library, environment)
    library_record = dict(sha256=file_digest(library), size=library.stat().st_size, members=members)
    if "minimum_macos" in entry:
        library_record["minimum_macos"] = archive_minimum_macos(library, members, entry["minimum_macos"], environment)
    receipt = dict(
        format=RECEIPT, version=1, target=target,
        source=dict(name=gmp["tarball"], sha256=gmp["sha256"], size=gmp["size"]),
        configure=dict(argv=argv[1:], host=selected["host"], build=selected["build"], path=selected["path"],
                       abi=selected["ABI"], cc=selected["CC"], cflags=selected["CFLAGS"]),
        environment={name: environment[name] for name in ("MACOSX_DEPLOYMENT_TARGET", "ZERO_AR_DATE")
                     if name in environment},
        check=parse_check_log(log.read_text(errors="replace")),
        header=dict(sha256=file_digest(header_path), **header),
        library=library_record,
        host=host_facts(entry, selected["CC"], environment),
    )
    (evidence / "gmp-build.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    return receipt


def verify_profile(receipt, target, baselines):
    """Check target and build settings. The caller must also verify the actual header and library bytes."""
    entry = target_entry(baselines, target)
    gmp = baselines["gmp"]
    require(receipt["format"] == RECEIPT and receipt["version"] == 1 and receipt["target"] == target,
            "unexpected GMP build receipt")
    require(receipt["source"] == dict(name=gmp["tarball"], sha256=gmp["sha256"], size=gmp["size"]),
            "the receipt names another GMP source")
    require(receipt["configure"]["path"] == entry["gmp_path"]
            and receipt["configure"]["host"] == receipt["configure"]["build"] == entry["gmp_triple"],
            "the receipt does not record the generic GMP configuration")
    require(receipt["header"]["version"] == gmp["version"] and receipt["header"]["limb_bits"] == 64
            and receipt["header"]["nail_bits"] == 0, "the receipt records another GMP header")
    require(receipt["environment"].get("MACOSX_DEPLOYMENT_TARGET") == entry.get("minimum_macos")
            and receipt["library"].get("minimum_macos") == entry.get("minimum_macos"),
            "the receipt records another deployment floor")
    return entry


def verify_receipt(receipt, prefix, target, baselines):
    """Check a receipt against the reviewed table and the bytes in the prefix."""
    entry = verify_profile(receipt, target, baselines)
    prefix = Path(prefix)
    require(file_digest(prefix / "include/gmp.h") == receipt["header"]["sha256"]
            and file_digest(prefix / "lib/libgmp.a") == receipt["library"]["sha256"],
            "the GMP prefix differs from its receipt")
    return entry


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    field = commands.add_parser("baseline", help="print one reviewed value")
    field.add_argument("--target")
    field.add_argument("field", choices=("urls", "size", "minimum_macos", "glibc", "os_release"))
    source = commands.add_parser("verify-source", help="check a downloaded tarball against the pinned digest")
    source.add_argument("--tarball", type=Path, required=True)
    fetch = commands.add_parser("fetch", help="retrieve and verify the pinned GMP source")
    fetch.add_argument("--work", type=Path, required=True)
    prepare = commands.add_parser("prepare", help="retrieve, build and test GMP for the native compiler")
    prepare.add_argument("--work", type=Path, required=True)
    make = commands.add_parser("build", help="build, test and install the archive and write its receipt")
    make.add_argument("--target", required=True)
    make.add_argument("--tarball", type=Path, required=True)
    make.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    try:
        baselines = load_baselines()
        if args.command == "baseline":
            if args.field in ("urls", "size"):
                value = baselines["gmp"][args.field]
                print("\n".join(value) if args.field == "urls" else value)
            else:
                print(target_entry(baselines, args.target)[args.field])
        elif args.command == "verify-source":
            verify_source(args.tarball, baselines["gmp"])
        elif args.command == "fetch":
            fetch_source(args.work, baselines["gmp"])
        else:
            if args.command == "prepare":
                target = host_target()
                tarball = fetch_source(args.work, baselines["gmp"])
            else:
                target, tarball = args.target, args.tarball
            receipt = build(target, tarball, args.work, baselines)
            print(json.dumps(dict(target=receipt["target"], path=receipt["configure"]["path"],
                                  library=receipt["library"]["sha256"]), sort_keys=True))
    except (BuildError, OSError, KeyError, TypeError, ValueError, tomllib.TOMLDecodeError,
            tarfile.TarError, subprocess.SubprocessError) as error:
        parser.exit(1, f"pinned GMP build failed: {error}\n")


if __name__ == "__main__":
    main()
