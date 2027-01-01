#!/usr/bin/env python3
"""Compare three unsigned rehearsal ZIPs with a separately reviewed source selection.

Read local inputs only. This cannot authenticate GitHub, approve the release,
install a package, or turn source-linked trials into distribution evidence.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import io
import json
from pathlib import Path
import sys
import tarfile
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_pinned_gmp import BuildError, load_baselines, verify_profile
from check_host_source import select
from check_maintained_support import selected_pin
from check_packaged_qft import STEPS, lesson
from check_paired_checker import REFUSALS
from check_qlirgo_support import verify_locks
from check_qleisli_sources import file_digest
from check_ratification_packet import ROOT, exact_keys, json_object, read_file
from check_release_ready import COMMIT, SHA, digest, require
from check_sparse_matrix_cutover import FIXTURE, SPARSE_FIXTURE
from macos_distribution import TARGETS as MACS, unsigned_inputs
from rehearse_macos_pkg import CHECKER, CLI, GMP_LICENSES
import rehearse_source_companion as companion
import rust_notices
from stage_github_macos_signing_input import MAX_COMPONENT
from stage_qlirgo_support import support_files, verify_package
from v034_inputs import artifact
from v034_native import legacy_identity

TARGETS = (*MACS, companion.GNU)
TOOLS = "evidence/source-companion/"


def profile(version):
    require(version in ("0.3.5", "0.3.6"), "unreviewed source version")
    return "qleisli.v" + version.replace(".", "")


def selection(raw, expected, version):
    require(len(raw) <= 16384 and digest(raw) == expected, "unexpected host selection")
    plan = json_object(raw, "host selection")
    exact_keys(plan, ("format", "version", "source", "tree", "macos_inputs_sha256", "support_package_sha256",
                      "hosts"), "host selection")
    require(plan["format"] == profile(version) + "-unsigned-hosts" and type(plan["version"]) is int
            and plan["version"] == 1 and COMMIT.fullmatch(plan["source"]) and COMMIT.fullmatch(plan["tree"])
            and SHA.fullmatch(plan["macos_inputs_sha256"]) and SHA.fullmatch(plan["support_package_sha256"]),
            "wrong host profile")
    exact_keys(plan["hosts"], TARGETS, "native targets")
    for item in plan["hosts"].values():
        artifact(item)
    for key in ("run_id", "artifact_id", "zip_sha256"):
        require(len({item[key] for item in plan["hosts"].values()}) == len(TARGETS), "reused host input")
    return plan


def zip_reader(bundle):
    rows = bundle.infolist()
    names = {row.filename for row in rows}
    require(len(names) == len(rows) <= 4096 and all(row.orig_filename == row.filename for row in rows),
            "ambiguous ZIP inventory")

    def read(name, maximum=16 << 20):
        require(name in names, f"missing {name}")
        row = bundle.getinfo(name)
        require(not row.is_dir() and 0 < row.file_size <= maximum and (row.external_attr >> 28) in (0, 8),
                f"expected a bounded regular file for {name}")
        return bundle.read(row)
    return read


def record(data, name):
    value = json_object(data, name)
    require(value["format"] == "qleisli." + name and type(value["version"]) is int and value["version"] == 1,
            f"wrong {name} receipt")
    return value


def linux_payload(data, prefix, files):
    """Compare the actual Linux archive without extracting or executing its files."""
    seen = set()
    with tarfile.open(fileobj=io.BytesIO(data), mode="r|gz") as archive:
        for member in archive:
            name = member.name.removeprefix(prefix + "/")
            require(member.name == prefix + "/" + name and name in files and name not in seen
                    and member.type == tarfile.REGTYPE and member.mode == files[name]["mode"]
                    and 0 < member.size == files[name]["size"] <= MAX_COMPONENT,
                    "unexpected Linux archive member")
            require(digest(archive.extractfile(member).read()) == files[name]["sha256"],
                    "Linux archive differs from the measured payload")
            seen.add(name)
    require(seen == set(files), "incomplete Linux package")


def package(read, target, source, pair_sha, mac, images, version):
    linux = target == companion.GNU
    kind = "linux-development-package-rehearsal" if linux else "macos-pkg-rehearsal"
    report = record(read("evidence/rehearsal.json"), kind)
    prefix = f"qleisli-{version}-{target}"
    name = prefix + (".tar.gz" if linux else "-rehearsal.pkg")
    data = read("output/" + name, MAX_COMPONENT)
    archive = dict(size=len(data), sha256=digest(data))
    require(report["target"] == target and type(report["archive"]["size"]) is int
            and report["archive"] == archive | {"name" if linux else "filename": name},
            "unexpected package bytes or target")
    wide = report["wide_phase"]
    require(wide["product_version"] == version and wide["executables"] == images,
            "wrong wide-phase product or images")
    first = report["first_use"]
    if linux:
        require(report["product_version"] == version and report["source"] == source
                and report["development_pair_sha256"] == pair_sha and report["offline_runtime"]
                and first["missing_checker_refused"] is True, "wrong Linux development rehearsal")
        files = report["native"]["files"]
        examples = (first, first["bell"])
        notices = {"Lean/LICENSE", "Lean/LICENSES"}
    else:
        require(report["checkout_version"] == version and report["deployment"]["minimum_macos"] == "15.0"
                and report["identifier"] == mac["identifier"] and report["install_location"] == mac["install_location"]
                and report["payload"][CHECKER] == mac["checker"], "unexpected Mac component")
        files = {path: info for path, info in report["payload"].items() if "sha256" in info}
        examples = (first["first-qubit"], first["bell"])
        notices = {"third-party/LICENSE", "third-party/LICENSES"}
    require(all(type(row["native_requests"]) is int and row["native_requests"] > 0 for row in examples),
            "missing first-use decisions")
    notices |= {"Qleisli/LICENSE", "Qleisli/NOTICE", *("GMP/" + item for item in GMP_LICENSES)}
    expected = {CLI, CHECKER, *("share/licenses/" + item for item in notices)}
    if version == "0.3.6":
        expected.add(rust_notices.PAYLOAD)
    require(set(files) == expected, "unexpected payload inventory")
    for path, info in files.items():
        mode = 0o755 if path in (CLI, CHECKER) else 0o644
        require(info["mode"] == (mode if linux else f"{0o100000 | mode:o}") and
                type(info["size"]) is int and info["size"] > 0 and SHA.fullmatch(info["sha256"]),
                "unexpected packaged file identity")
    for path in (CLI, CHECKER):
        require(files[path]["sha256"] == images[Path(path).name], "different packaged executable")
    for item in ("LICENSE", "NOTICE"):
        require(files["share/licenses/Qleisli/" + item]["sha256"] == digest(read_file(ROOT, item)),
                "changed Qleisli legal text")
    if version == "0.3.6":
        data_notices = read_file(ROOT, rust_notices.SOURCE)
        entry = files[rust_notices.PAYLOAD]
        require(rust_notices.matches(ROOT, data_notices) and entry["size"] == len(data_notices)
                and entry["sha256"] == digest(data_notices), "missing or changed Rust dependency notices")
    if linux:
        linux_payload(data, prefix, files)
    return dict(name=name, **archive)


def verify_companion(read, target, source, pin, stdlib, images, pair_sha, legacy, version):
    raw = read(TOOLS + "receipt.json")
    trial = record(raw, "offline-source-companion")
    require(trial["source"] == source and trial["target"] == target and trial["product_version"] == version
            and trial["workspace_tests"] == "cargo-frozen-before-isolation"
            and trial["offline_checks"] == ["probes", "source_cli", "matrix"]
            and trial["network_control_denied"] is True and trial["authority"] == "test-fixtures-only"
            and trial["paired_build_sha256"] == pair_sha and trial["packaged_executables"] == images
            and trial["legacy_kernel_sha256"] == legacy and trial["pin"] == pin and trial["stdlib"] == stdlib
            and SHA.fullmatch(trial["support_package_sha256"]), "unbound source-linked rehearsal")
    verify_locks(trial["workspaces"], pin["locks"])
    for workspace, row in trial["workspaces"].items():
        log = (Path(workspace).name or "qlirgo") + ".log"
        require(row["linked_lock_sha256"] == pin["locks"][workspace]
                and digest(read(TOOLS + log)) == row["test_log_sha256"], "changed linked lock or workspace log")
    routes = trial["routes"]
    prebuilt = companion.MUSL if target == companion.GNU else target
    require(routes["prebuilt_target"] == prebuilt and set(routes["source_cli"]) == {target, prebuilt}
            and set(routes["probes"]) == set(companion.PROBES)
            and set(routes["cli_trials"]) == {"crates_io", "prebuilt"}, "incomplete offline exercises")
    for probe, expected in routes["probes"].items():
        data = read(TOOLS + probe.split("::")[-1] + ".log")
        require(digest(data) == expected, "changed offline probe")
        companion.verify_probe(data.decode(), probe)
    for route, triple in (("crates_io", target), ("prebuilt", prebuilt)):
        row = routes["cli_trials"][route]
        data = read(TOOLS + "trial-" + route + ".log")
        require(row["target"] == triple and row["source_tools"] == routes["source_cli"][triple]["tools"]
                and digest(data) == row["log_sha256"], "wrong trial route, images or transcript")
        companion.verify_trial_log(data.decode(), triple, route, row["source_tools"]["qlirgo"], row["pair_tools"]["qlirgo"])
    for triple, result in routes["source_cli"].items():
        prefix = "host-cli" if triple == target else "musl-cli"
        logs, records = {}, {}
        for operation in ("doctor", "new", "check", "doc-test"):
            name = f"{prefix}-{operation}.json"
            data = read(TOOLS + name)
            value = json_object(data, operation)
            require(value["format"] == "qlirgo.result" and value["version"] == 2 and value["command"] == operation
                    and value["outcome"] == "ok" and not value["diagnostics"], "wrong source CLI response")
            logs[name], records[operation] = digest(data), value["result"]
        require(logs == result["logs"] and set(result["tools"]) == set(companion.TOOLS), "changed CLI logs or tools")
        [checker] = records["check"]["native_decisions"]["checker_paths"]
        require(Path(checker).is_absolute() and checker.endswith("/" + CHECKER), "expected a packaged checker path")
        companion.validate_cli(records, result["tools"], Path(checker), images["qleisli-kernel"], stdlib)
    require(routes["source_cli"][target]["tools"] == trial["tools"]
            and digest(read(TOOLS + "matrix.json")) == trial["matrix_sha256"], "changed tools or matrix result")
    return dict(receipt_sha256=digest(raw), support_package_sha256=trial["support_package_sha256"])


def check_examples(read, images, version):
    qft = record(read("evidence/book-qft/report.json"), "packaged-book-qft")
    require(qft["product_version"] == version and qft["executables"] == images, "wrong packaged Book example")
    for reverse, label in ((True, "reversal"), (False, "no-reversal")):
        result = qft[label.replace("-", "_")]
        files = {name: digest(data.encode()) for name, data in lesson(reverse).items()}
        outputs = {f"{label}-{op}-{part}.json" for op in STEPS for part in ("result", "trace")}
        native = result["native_decisions"]
        require(result["files"] == files and native["complete"] is True and type(native["count"]) is int
                and type(native["requests_checked"]) is int and 0 < native["requests_checked"] <= native["count"]
                and result["outputs"] == {name: digest(read("evidence/book-qft/" + name)) for name in outputs},
                "wrong QFT sources, native decisions or transcripts")


def review_host(read, target, source, pin, stdlib, spec, mac, inputs, version):
    commit = source["commit"]
    context = (f"source_commit={commit}\nworkflow_commit={commit}\n"
               f"run_id={spec['run_id']}\nrun_attempt={spec['attempt']}\n").encode()
    require(read("evidence/run-context.txt") == context, "different rehearsal run")
    compiler = record(read("evidence/compiler-source.json"), "cli-source")
    require(compiler["product_version"] == version and compiler["source_commit"] == commit
            and compiler["manifest_sha256"] == inputs["Cargo.toml"]["sha256"]
            and compiler["lock_sha256"] == inputs["Cargo.lock"]["sha256"]
            and compiler["source_tree"] == source["tree"], "wrong compiler source")
    raw = read("evidence/paired-native-build.json")
    pair = record(raw, "paired-native-build")
    images = {"qleisli": pair["cli"]["sha256"], "qleisli-kernel": pair["checker"]["sha256"]}
    raw_gmp = read("evidence/gmp-build.json")
    build = record(raw_gmp, "gmp-build")
    try:
        verify_profile(build, target, load_baselines())
    except BuildError as error:
        raise ValueError(str(error)) from error
    gmp = dict(receipt_sha256=digest(raw_gmp),
               header_sha256=digest(read("gmp-install/include/gmp.h")),
               library_sha256=digest(read("gmp-install/lib/libgmp.a", 64 << 20)))
    require(pair["target"] == target and pair["source_commit"] == commit and pair["gmp"] == gmp
            and build["header"]["sha256"] == gmp["header_sha256"] and build["library"]["sha256"] == gmp["library_sha256"]
            and pair["cli"]["link_map"]["gmp_archive_sha256"] == gmp["library_sha256"], "wrong paired build")
    if mac is not None:
        require(mac["source_commit"] == commit and mac["source_tree"] == source["tree"]
                and mac["run_id"] == str(spec["run_id"]) and mac["attempt"] == str(spec["attempt"])
                and mac["artifact_id"] == spec["artifact_id"] and mac["artifact"]["sha256"] == spec["zip_sha256"]
                and mac["gmp"] == gmp, "Mac input review does not match the unsigned build")
    package_id = package(read, target, source, digest(raw), mac, images, version)
    smoke = record(read("evidence/checker-selection.json"), "paired-checker-smoke")
    require(smoke["executables"] == images and smoke["ambient_substitution_refused"] is True
            and set(smoke["refusals"]) == set(REFUSALS)
            and all(type(smoke["refusals"][key]) is str and expected in smoke["refusals"][key]
                    for key, expected in REFUSALS.items()), "incomplete checker refusal evidence")
    check_examples(read, images, version)
    previous = record(read("evidence/legacy-kernel.json"), "legacy-kernel")
    legacy = legacy_identity(target, previous, Path(previous["checker"]), previous["checker_sha256"])
    if mac is not None:
        require(digest(read("evidence/v0.3.1-compatibility-checker", MAX_COMPONENT)) == legacy,
                "different Mac legacy checker")
    wide = record(read("evidence/legacy-compatibility.json"), "packaged-wide-phase-preflight")
    controls = wide["legacy_compatibility"]
    require(wide["executables"] == images and wide["product_version"] == version
            and legacy != images["qleisli-kernel"] and legacy == controls["legacy_kernel_sha256"]
            and all(type(controls["mixed_checker"][op]["native_requests"]) is int
                    and controls["mixed_checker"][op]["native_requests"] == 0 for op in ("check", "run")),
            "missing wrong-version refusal")
    vectors = {name: digest(read_file(ROOT, name)) for name in (FIXTURE, SPARSE_FIXTURE)}
    for path in ("evidence/matrix-wire-cutover.json", TOOLS + "matrix.json"):
        matrix = record(read(path), "matrix-wire-cutover")
        require(matrix["product"] == version and matrix["inputs"] == vectors and matrix["gates"]
                and sum(bool(v["candidate"]) for v in matrix["finite_matrices"].values()) == 6
                and matrix["executables"] ==
                dict(reference=legacy, candidate=images["qleisli-kernel"], compiler=images["qleisli"]),
                "wrong matrix executable identities")
    checked = verify_companion(read, target, source, pin, stdlib, images, digest(raw), legacy, version)
    return dict(**spec, package=package_id, executables=images, gmp=gmp, companion=checked)


def verify(directory, expected, version):
    plan = selection(read_file(directory, "hosts.json"), expected, version)
    select(ROOT, plan["source"], plan["tree"], version)
    require(companion.VERSION == version, "unexpected source rehearsal version")
    source = dict(commit=plan["source"], tree=plan["tree"], clean=True)
    pin = selected_pin(ROOT, version)
    files, record = support_files(ROOT, plan["source"])
    require(record["product_version"] == version and record["source_tree"] == plan["tree"]
            and record["source_commit"] == plan["source"], "unexpected support source")
    crate = read_file(directory, f"qleisli-tooling-{version}.crate")
    require(0 < len(crate) <= 10 << 20 and digest(crate) == plan["support_package_sha256"],
            "different tooling package")
    package_files = verify_package(crate, files, version)
    stdlib = {path: digest(item.data) for path, item in package_files.items() if path.startswith("stdlib/")}
    raw = read_file(directory, "macos-inputs.json")
    require(digest(raw) == plan["macos_inputs_sha256"], "unexpected Mac review file")
    macs = unsigned_inputs(raw, version)
    results = {}
    for target, spec in plan["hosts"].items():
        path = directory / (target + ".zip")
        mac = macs.get(target)
        require(path.is_file() and not path.is_symlink() and 0 < path.stat().st_size <= MAX_COMPONENT
                and (mac is None or mac["artifact"]["size"] == path.stat().st_size)
                and file_digest(path) == spec["zip_sha256"], "unexpected unsigned ZIP")
        with zipfile.ZipFile(path) as bundle:
            results[target] = review_host(zip_reader(bundle), target, source, pin, stdlib, spec, mac, record["inputs"], version)
        require(results[target]["companion"]["support_package_sha256"] == plan["support_package_sha256"],
                "host used a different tooling package")
        require(file_digest(path) == spec["zip_sha256"], "changed unsigned ZIP")
    select(ROOT, plan["source"], plan["tree"], version)
    return dict(format=profile(version) + "-unsigned-review", version=1, selection_sha256=expected, source=source,
                product_version=version, support_pair=pin, support_package_sha256=plan["support_package_sha256"],
                hosts=results, release_authority=False,
                github_provenance_verified=False)


def main(version):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--directory", type=Path, required=True)
    parser.add_argument("--selection-sha256", required=True)
    args = parser.parse_args()
    try:
        print(json.dumps(verify(args.directory, args.selection_sha256, version), indent=2, sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError, tarfile.TarError, zipfile.BadZipFile) as error:
        parser.exit(1, f"Unsigned review failed: {error}\n")
