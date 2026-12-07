"""Audit maintained Qleisli sources with the paired lint and format tools.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib

from check_distribution import clean_candidate, read_archive
from check_ratification_packet import PacketError, json_object, read_file
from check_release_ready import COMMIT, SHA, capture_context, git, require, write_json
from ci_distribution import package_artifact, read_package_report
from qualify_stable_companion import materialize

ROOT = Path(__file__).resolve().parents[1]
PIN = ".github/ci/qleisli-companion.toml"
PROBE_MANIFEST = """schema-version = 2
[qrate]
name = "stdlib_probe"
version = "0.1.0"
edition = "2026"
[source]
root = "src"
[tests]
root = "tests"
[docs]
root = "docs"
"""
CONSUMER = """use std::structure::transpose_axes;
fn main() -> Bit { 0 }
"""
PROBE_SOURCE = "use std::gate::x;\nunitary fn flip(q: Q<Bit>) -> Q<Bit> {\n    x(q)\n}\n"


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def inventory(root):
    require(root.is_dir() and not root.is_symlink(), f"missing or linked source directory: {root}")
    files = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), f"linked source entry: {path}")
        if path.is_dir():
            continue
        require(path.is_file(), f"unexpected source entry: {path}")
        files[path.relative_to(root).as_posix()] = file_digest(path)
    return files


def tool_result(binary, arguments, tool, schema, command, identity, compiler, companion, env, *, cwd=None):
    process = subprocess.run([str(binary), *arguments, "--format=json"], env=env,
                             cwd=cwd, capture_output=True, timeout=90)
    report = json_object(process.stdout, f"{tool} {command}")
    require(process.returncode == 0 and report.get("outcome") == "ok",
            f"{tool} {command} failed: {report.get('diagnostics')}")
    require(report.get("format") == f"{tool}.result" and type(report.get("version")) is int
            and report["version"] == schema and report.get("command") == command,
            f"unexpected {tool} result envelope")
    result = report["result"]
    announced = result["tool"]
    require(announced.get("name") == tool and announced.get("qleisli_version") == compiler
            and announced.get("version") == companion
            and announced.get("executable_sha256") == f"sha256:{identity}"
            and file_digest(binary) == identity, f"{tool} identity differs from the qualified candidate")
    return result


def check_bundled_std(result, compiler, sources, manifest_sha, kernel):
    checked = result["native_decisions"]
    require(result["qleisli_check"].get("status") == "passed" and isinstance(checked, dict)
            and checked.get("complete") is True and checked.get("checker_paths") == [str(kernel)],
            "consumer did not check the bundled std")
    bundled_roots = checked["concrete_ir_roots"].get("bundled")
    require(type(bundled_roots) is int and bundled_roots > 0, "consumer checked no bundled std declarations")
    effective = result["effective_std"]
    std = effective["std"]
    modules = sorted(({"name": "std::" + name[:-4].replace("/", "::"), "sha256": "sha256:" + digest}
                      for name, digest in sources.items()), key=lambda item: item["name"])
    require(effective["qleisli_version"] == compiler and std["version"] == compiler
            and std["name"] == "std" and std["edition"] == "2026"
            and std["manifest_sha256"] == f"sha256:{manifest_sha}"
            and sorted(std["modules"], key=lambda item: item["name"]) == modules,
            "checked bundled std differs from the candidate stdlib")
    return std


def maintained_projects(root):
    canonical = root / "stdlib/Qlirgo.toml"
    examples = sorted((root / "examples").rglob("Qlirgo.toml"))
    require(canonical.is_file() and bool(examples), "maintained stdlib and example manifests are required")
    covered = set()
    projects = []
    for manifest in (canonical, *examples):
        require(not manifest.is_symlink(), "maintained manifest must be a regular file")
        project = manifest.parent.resolve()
        raw = manifest.read_text(encoding="utf-8")
        config = tomllib.loads(raw)
        source = project / config.get("source", {}).get("root", ".")
        require(source.resolve().is_relative_to(project), f"source root is outside its manifest directory: {manifest}")
        inputs = {name: sha for name, sha in inventory(source).items() if name.endswith(".qli")}
        paths = {(source / name).resolve().relative_to(root).as_posix() for name in inputs}
        require(inputs and covered.isdisjoint(paths), f"empty or overlapping maintained source root: {source}")
        covered.update(paths)
        projects.append(dict(manifest=manifest.relative_to(root).as_posix(), manifest_sha256=file_digest(manifest),
                             source_root=source.resolve().relative_to(root).as_posix(), files=inputs))
    actual = {f"{area}/{name}" for area in ("stdlib", "examples") for name in inventory(root / area) if name.endswith(".qli")}
    require(covered == actual, "maintained Qleisli files must be covered by exactly one manifest")
    return projects


def audit_tool(binary, mode, flag, cwd, source, env, files, compiler, companion, tool_sha):
    result = subprocess.run([str(binary), str(source), flag, "--format=json"],
                            cwd=cwd, env=env, capture_output=True, timeout=120)
    report = json_object(result.stdout, f"{binary.name} {mode} result")
    formats = {f"{binary.name}.result"}
    if binary.name == "qlilint":
        formats.add("qlinties.result")  # The schema can retain its historical identifier.
    require(report.get("format") in formats and type(report.get("version")) is int and report["version"] == 1
            and report.get("command") == mode and report.get("outcome") in ("ok", "error")
            and result.returncode == (0 if report["outcome"] == "ok" else 1), f"invalid {mode} command outcome")
    details = report["result"]
    identity = details["tool"]
    require(identity.get("name") == binary.name and identity.get("qleisli_version") == compiler
            and identity.get("version") == companion and identity.get("executable_sha256") == f"sha256:{tool_sha}",
            f"{mode} result uses a different paired tool")
    source_id = details.get("source_id")
    require(type(details.get("source_count")) is int and details["source_count"] == len(files)
            and type(source_id) is str and source_id.startswith("sha256:") and SHA.fullmatch(source_id[7:]),
            f"{mode} did not cover the maintained source inventory")
    compiler_status = details["qleisli_check"]["status"]
    success = result.returncode == 0
    if mode == "lint":
        require(not success or compiler_status == "passed", "lint succeeded without passing Qleisli checks")
        changed = []
    else:
        changed = details["changed_files"]
        require(details["check"] is True and details["updated_files"] == [] and isinstance(changed, list)
                and all(path in files for path in changed) and not (success and changed),
                "format result changed bytes or referred outside the maintained source inventory")
    return dict(status="passed" if success else "failed", compiler_status=compiler_status, source_id=source_id,
                changed_files=changed, diagnostics=report["diagnostics"])


def audit_behavior(check):
    cases = (
        ("clean", PROBE_SOURCE, "passed", "passed", []),
        ("denied-warning", PROBE_SOURCE.replace("::x;", "::{x, z};"), "failed", "passed", ["unused_import"]),
        ("format-only", PROBE_SOURCE.replace("q: Q", "q:Q"), "passed", "failed", []),
    )
    outcomes = []
    with tempfile.TemporaryDirectory(prefix="qleisli-source-audit-") as temporary:
        for name, text, lint_status, format_status, lint_ids in cases:
            project = Path(temporary) / name
            source = project / "src"
            source.mkdir(parents=True)
            (project / "Qlirgo.toml").write_text(PROBE_MANIFEST, encoding="utf-8")
            (source / "main.qli").write_text(text, encoding="utf-8")
            before = inventory(project)
            files = inventory(source)
            outcome = check(project, source, files)
            lint, fmt = outcome["lint"], outcome["format_check"]
            expected_changed = ["main.qli"] if format_status == "failed" else []
            expected_format_ids = ["formatting_required"] if expected_changed else []
            require(lint["status"] == lint_status and lint["compiler_status"] == "passed"
                    and [row["id"] for row in lint["diagnostics"]] == lint_ids,
                    f"{name} probe did not exercise the expected compiler-valid lint outcome")
            require(fmt["status"] == format_status and fmt["changed_files"] == expected_changed
                    and [row["id"] for row in fmt["diagnostics"]] == expected_format_ids,
                    f"{name} probe did not exercise the expected formatting outcome")
            require(before == inventory(project), f"paired source checks changed the {name} probe")
            outcomes.append(dict(name=name, files=before, **outcome))
    return outcomes


def _probe_embedded_std(binary, sha, kernel, compiler, companion, env, std):
    with tempfile.TemporaryDirectory(prefix="qleisli-audit-embedded-std-") as temporary:
        project = Path(temporary)
        for name in ("src", "tests", "docs"):
            (project / name).mkdir()
        manifest = project / "Qlirgo.toml"
        manifest.write_text(PROBE_MANIFEST, encoding="utf-8")
        (project / "src/main.qli").write_text(CONSUMER, encoding="utf-8")
        checked = tool_result(binary, ["check", "--manifest-path", str(manifest)],
                              "qlirgo", 2, "check", sha, compiler, companion, env)
        effective_std = check_bundled_std(checked, compiler, std["files"], std["manifest_sha256"], kernel)
        requests = checked["native_decisions"].get("requests_checked")
        require(type(checked.get("source_count")) is int and checked["source_count"] == 1
                and type(requests) is int and requests > 0,
                "the nonempty bundled std consumer made no native request")
        return effective_std, requests


def audit_embedded_std(binary, sha, kernel, compiler, companion, env, std):
    """Return the bundled std identity for the reference producer."""
    effective_std, _ = _probe_embedded_std(binary, sha, kernel, compiler, companion, env, std)
    return effective_std


def audit_maintained(root, binaries, kernel, companion, linter):
    root, binaries, kernel = root.resolve(), binaries.resolve(), kernel.resolve()
    compiler = tomllib.loads((root / "Cargo.toml").read_text(encoding="utf-8"))["package"]["version"]
    tool_shas = {name: file_digest(binaries / name) for name in (linter, "qlifmt", "qlirgo")}
    kernel_sha = file_digest(kernel)
    environment = dict(PATH=str(binaries), QLEISLI_KERNEL=str(kernel))

    def check(cwd, source, files):
        lint = audit_tool(binaries / linter, "lint", "--deny-warnings", cwd, source, environment, files,
                          compiler, companion, tool_shas[linter])
        fmt = audit_tool(binaries / "qlifmt", "fmt", "--check", cwd, source, environment, files,
                         compiler, companion, tool_shas["qlifmt"])
        require(lint["source_id"] == fmt["source_id"], "lint and format checked different sources")
        return dict(lint=lint, format_check=fmt)

    projects = maintained_projects(root)
    outcomes = [dict(project, **check((root / project["manifest"]).parent,
                                      root / project["source_root"], project["files"])) for project in projects]
    probes = audit_behavior(check)
    effective_std, native_requests = _probe_embedded_std(
        binaries / "qlirgo", tool_shas["qlirgo"], kernel, compiler, companion, environment, projects[0])
    require(projects == maintained_projects(root), "maintained Qleisli files changed during lint and format checks")
    require(file_digest(kernel) == kernel_sha and all(file_digest(binaries / name) == sha for name, sha in tool_shas.items()),
            "paired tools or checker changed during the audit")
    success = all(project["lint"]["status"] == project["format_check"]["status"] == "passed" for project in outcomes)
    return dict(format="qleisli.maintained-source-audit", version=1, product_version=compiler,
                companion_version=companion, tools=tool_shas, kernel_sha256=kernel_sha,
                std_manifest_sha256=file_digest(root / "stdlib/Qlirgo.toml"),
                scope=["stdlib", "examples"], excluded=["corpus", "tests/fixtures", "generated sources outside the maintained projects"],
                status="passed" if success else "failed", projects=outcomes, probes=probes,
                effective_std=effective_std, std_probe_native_requests=native_requests)


def selected_pair(root, *, approved_release=False):
    compiler = tomllib.loads((root / "Cargo.toml").read_text())["package"]["version"]
    if approved_release:
        from check_release_ready import Snapshot
        from stable_readiness import approved_next_companion, approved_next_requirements, reviewed_next_scope

        require(compiler == "0.3.1", "the reviewed companion selector requires Qleisli v0.3.1")
        candidate = clean_candidate(root)
        identity = dict(product_version=compiler, commit=candidate["commit"], tree=candidate["tree"])
        approved = approved_next_requirements(root, os.environ.get("RELEASE_TRUSTED_BASE"),
                                              os.environ.get("RELEASE_APPROVAL_COMMIT"))
        pin = approved_next_companion(approved, identity)
        reviewed_next_scope(root, candidate["commit"], approved, Snapshot())
        return compiler, dict(pin, linter="qlilint")

    config = tomllib.loads((root / PIN).read_text())
    pin = config["pair"].get(compiler)
    require(config["format"] == 1 and pin is not None,
            f"no pinned qlirgo source for Qleisli {compiler}")
    require(COMMIT.fullmatch(pin["commit"]) and SHA.fullmatch(pin["lock_sha256"])
            and pin["linter"] in ("qlinties", "qlilint"), "invalid maintained companion pin")
    return compiler, pin


def source_locked_compiler(lock, compiler):
    if compiler != "0.3.1":
        return False
    matches = [row for row in tomllib.loads(lock)["package"]
               if row["name"] == "qleisli" and row["version"] == compiler]
    return len(matches) == 1 and "source" not in matches[0] and "checksum" not in matches[0]


def validate_linked_lock(original, linked, compiler):
    if source_locked_compiler(original, compiler):
        require(original == linked, "candidate linking changed the pre-publication companion lock")
        return

    def packages(lock):
        rows = tomllib.loads(lock)["package"]
        result = {(row["name"], row["version"], row.get("source")): row for row in rows}
        require(len(result) == len(rows), "duplicate package in companion lock")
        return result

    previous, resolved = packages(original), packages(linked)
    local = ("qleisli", compiler, None)
    registry = [key for key in previous if key[:2] == ("qleisli", compiler)
                and key[2] and key[2].startswith("registry+")]
    require(len(registry) == 1 and local not in previous, "companion lock lacks an unambiguous exact registry dependency")
    package = dict(previous.pop(registry[0]))
    require("checksum" in package, "unverified registry dependency")
    package.pop("source")
    package.pop("checksum")
    previous[local] = package
    require(previous == resolved, "candidate override changed unrelated companion dependencies")


def verify_crate(root, crate, compiler, candidate):
    files = read_archive(crate, prefix=f"qleisli-{compiler}")
    info = json_object(files[".cargo_vcs_info.json"].data, "candidate crate VCS")
    require(info["git"]["sha1"] == candidate["commit"] and not info["git"].get("dirty"),
            "crate does not belong to the exact clean candidate")
    original = (root / "Cargo.toml").read_bytes()
    require(files["Cargo.toml.orig"].data == original and
            tomllib.loads(files["Cargo.toml"].data.decode())["package"]["version"] == compiler,
            "crate manifest differs from the candidate")
    inputs = git(root, "ls-files", "-z", "--", "src", "build.rs", "Cargo.lock")
    for name in filter(None, inputs.decode().split("\0")):
        require(files[name].data == (root / name).read_bytes(), f"crate source differs: {name}")
    current_std = inventory(root / "stdlib/src")
    embedded = {name.removeprefix("stdlib/src/"): hashlib.sha256(item.data).hexdigest()
                for name, item in files.items() if name.startswith("stdlib/src/")}
    require(embedded and embedded == current_std and
            files["stdlib/Qlirgo.toml"].data == (root / "stdlib/Qlirgo.toml").read_bytes(),
            "crate std differs from the candidate stdlib")


@contextmanager
def qualified_tools(root, companion, kernel, crate, candidate, compiler, pin, names, *, rust_target=None):
    crate_sha, kernel_sha = file_digest(crate), file_digest(kernel)
    verify_crate(root, crate, compiler, candidate)
    require(clean_candidate(companion)["commit"] == pin["commit"],
            "wrong companion checkout")
    original_lock = (companion / "Cargo.lock").read_bytes()
    require(hashlib.sha256(original_lock).hexdigest() == pin["lock_sha256"],
            "companion lock differs from the pinned source")
    lock = original_lock.decode()
    manifest = tomllib.loads((companion / "Cargo.toml").read_text())
    require(manifest["package"]["version"] == pin["version"] and
            manifest["workspace"]["dependencies"]["qleisli"] == f"={compiler}",
            "companion version or exact Qleisli dependency differs")
    with tempfile.TemporaryDirectory(prefix="qleisli-maintained-pair-") as directory:
        work = Path(directory).resolve()
        package, tools = work / "qleisli", work / "companion"
        materialize(crate, f"qleisli-{compiler}", package)
        archive = work / "companion.tar"
        archive.write_bytes(git(companion, "archive", pin["commit"]))
        materialize(archive, "", tools)
        lockfile = tools / "Cargo.lock"
        require(lockfile.read_bytes() == original_lock, "archived companion lock differs")
        target_dir = work / "target"
        env = dict(os.environ, QLEISLI_KERNEL=str(kernel), CARGO_TARGET_DIR=str(target_dir))
        env.pop("GH_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        cargo = ["cargo", "--config", "patch.crates-io.qleisli.path=" + json.dumps(str(package))]
        if source_locked_compiler(lock, compiler):
            require(pin["version"] == compiler, "pre-publication companion and compiler versions must match")
        else:
            subprocess.run([*cargo, "update", "-p", "qleisli"], cwd=tools, env=env, check=True)
        linked_lock = lockfile.read_bytes()
        validate_linked_lock(lock, linked_lock.decode(), compiler)
        linked_lock_sha = hashlib.sha256(linked_lock).hexdigest()
        rustc = subprocess.check_output(["rustc", "-vV"], text=True, env=env).strip()
        host = rustc.split("host: ")[1].splitlines()[0]
        metadata = json_object(subprocess.check_output(
            [*cargo, "metadata", "--locked", "--format-version=1", "--filter-platform", rust_target or host],
            cwd=tools, env=env), "linked companion packages")
        linked = [item for item in metadata["packages"] if item["name"] == "qleisli"]
        require(len(linked) == 1 and linked[0]["version"] == compiler and linked[0]["source"] is None
                and Path(linked[0]["manifest_path"]) == package / "Cargo.toml",
                "companion did not resolve to the candidate crate")
        target_args = ["--target", rust_target] if rust_target else []
        subprocess.run([*cargo, "build", "--locked", *target_args, *(arg for name in names for arg in ("--bin", name))],
                       cwd=tools, env=env, check=True)
        require(file_digest(lockfile) == linked_lock_sha, "companion lock changed during the locked Cargo build")
        binaries = (target_dir / rust_target if rust_target else target_dir) / "debug"
        tool_shas = {name: file_digest(binaries / name) for name in names}
        identity = dict(candidate=candidate, crate_sha256=crate_sha, kernel_sha256=kernel_sha,
                        companion_commit=pin["commit"], companion_lock_sha256=pin["lock_sha256"],
                        linked_lock_sha256=linked_lock_sha, tools=tool_shas, rustc=rustc)
        yield binaries, package, identity
        require(file_digest(crate) == crate_sha and file_digest(kernel) == kernel_sha and
                file_digest(lockfile) == linked_lock_sha and
                tool_shas == {name: file_digest(binaries / name) for name in names},
                "paired inputs changed during qualification")


def qualify(root, companion, kernel, crate, candidate, compiler, pin):
    names = ("qlirgo", pin["linter"], "qlifmt", "qlidoc")
    with qualified_tools(root, companion, kernel, crate, candidate, compiler, pin, names) as (binaries, package, identity):
        result = audit_maintained(root, binaries, kernel, pin["version"], pin["linter"])
        std = result["projects"][0]
        source = package / std["source_root"]
        destination = package.parent / "public"
        doc = tool_result(binaries / "qlidoc", [str(source), "--output", str(destination)],
                          "qlidoc", 1, "doc", identity["tools"]["qlidoc"], compiler, pin["version"],
                          dict(PATH=str(binaries), QLEISLI_KERNEL=str(kernel)))
        require(doc["source_count"] == len(std["files"]) and doc["source_id"] == std["lint"]["source_id"]
                and doc["document_private_items"] is False,
                "qlidoc checked a different source inventory")
        report = dict(result, **identity, stdlib_doc=dict(source_id=doc["source_id"],
                      source_count=doc["source_count"], files=inventory(destination)))
        if compiler == "0.3.1":
            from check_v031_companion import release_probes

            report["release_probes"] = release_probes(binaries, kernel)
        return report


def qualification_inputs(root, crate, package_report):
    candidate = clean_candidate(root)
    hosted = os.environ.get("GITHUB_ACTIONS") == "true"
    require(not hosted or package_report is not None, "hosted qualification requires the same-run package report")
    context = capture_context(root, os.environ) if hosted else None
    if package_report is not None:
        report = read_package_report(package_report, os.environ.get("PACKAGE_REPORT_SHA256"), candidate)
        crate = package_artifact(package_report, report, "crate")
    return candidate, context, crate.resolve()


def require_same_candidate(root, candidate, context):
    require(clean_candidate(root) == candidate, "candidate changed during paired qualification")
    if context is not None:
        require(capture_context(root, os.environ) == context, "hosted qualification context changed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--pin", action="store_true")
    parser.add_argument("--approved-release-pair", action="store_true")
    parser.add_argument("--companion", type=Path)
    package = parser.add_mutually_exclusive_group()
    package.add_argument("--crate", type=Path)
    package.add_argument("--package-report", type=Path)
    parser.add_argument("--kernel", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        root = args.root.resolve()
        compiler, pin = selected_pair(root, approved_release=args.approved_release_pair)
        if args.pin:
            print(pin["commit"])
            return 0
        require(args.companion and args.kernel and args.output and (args.crate or args.package_report),
                "provide a companion checkout, exact crate, kernel and output")
        require(not args.output.resolve().is_relative_to(root), "write reports outside the audited tree")
        identity, context, crate = qualification_inputs(root, args.crate, args.package_report)
        result = qualify(root, args.companion.resolve(), args.kernel.resolve(), crate,
                         identity, compiler, pin)
        require_same_candidate(root, identity, context)
        if context is not None:
            result["context"] = context
        if args.package_report is not None:
            digest = file_digest(args.package_report)
            require(digest == os.environ.get("PACKAGE_REPORT_SHA256"), "package report changed during the audit")
            result["package_report_sha256"] = digest
        write_json(args.output, result)
        return 0 if result["status"] == "passed" else 1
    except (OSError, KeyError, TypeError, ValueError, subprocess.SubprocessError) as failure:
        print(f"maintained Qleisli sources: {failure}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
