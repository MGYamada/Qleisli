"""Recheck companion diagnostics and bounded file use for the v0.3.1 pair.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
from pathlib import Path
import subprocess
import tempfile

from check_qleisli_sources import PROBE_MANIFEST, audit_tool, file_digest, inventory
from check_ratification_packet import json_object
from check_release_ready import SHA, require

GROUPED_IMPORT = """use std::gate::{x, z};
use std::state::init0;

observe fn main() -> Bit {
    measure_z(x(init0()))
}
"""
WIDE = 280
LIMIT = 256
UNFORMATTED = "fn main()->Bit{0}\n"
FORMATTED = "fn main() -> Bit {\n    0\n}\n"


def write_project(root):
    for name in ("src", "tests", "docs"):
        (root / name).mkdir(parents=True)
    manifest = root / "Qlirgo.toml"
    manifest.write_text(PROBE_MANIFEST, encoding="utf-8")
    return manifest


def grouped_import(binary, env):
    sha = file_digest(binary)
    with tempfile.TemporaryDirectory(prefix="qleisli-v031-lint-range-") as temporary:
        root = Path(temporary)
        write_project(root)
        src = root / "src"
        main = src / "main.qli"
        main.write_text(GROUPED_IMPORT, encoding="utf-8")
        before = inventory(root)
        lint = audit_tool(binary, "lint", "--deny-warnings", root, src, env, inventory(src), "0.3.1", "0.3.1", sha)
        diagnostics = lint["diagnostics"]
        require(lint["status"] == "failed" and lint["compiler_status"] == "passed" and len(diagnostics) == 1,
                "expected a single grouped-import lint on valid source")
        diagnostic = diagnostics[0]
        require(diagnostic["id"] == "unused_import" and "`z`" in diagnostic["message"]
                and diagnostic["primary"] == {"path": "main.qli", "start": 19, "end": 20, "line": 1, "column": 20}
                and GROUPED_IMPORT.encode()[19:20] == b"z",
                "machine-readable lint did not pick the unused grouped-import member")

        text = subprocess.run([str(binary), str(src), "--deny-warnings"], cwd=root, env=env,
                              capture_output=True, text=True, timeout=90)
        warnings = [line for line in text.stderr.splitlines() if "warning[" in line]
        require(text.returncode == 1 and len(warnings) == 1
                and warnings[0].startswith("main.qli:1:20: warning[unused_import]:")
                and "`z`" in warnings[0] and inventory(root) == before,
                "text lint did not identify only the unused member or changed the project")
        main.write_text(GROUPED_IMPORT.replace(", z", "", 1), encoding="utf-8")
        repaired = audit_tool(binary, "lint", "--deny-warnings", root, src, env, inventory(src), "0.3.1", "0.3.1", sha)
        require(repaired["status"] == "passed" and repaired["compiler_status"] == "passed"
                and repaired["diagnostics"] == [], "retaining the used grouped-import member did not pass")
    return dict(range=diagnostic["primary"], lint=diagnostic["id"], text=warnings[0], repair="passed")


def capped_result(binary, arguments, command, cwd, env, *, code=0):
    launch = ["/bin/sh", "-c", f'ulimit -n {LIMIT} && exec "$@"', "descriptor-limit",
              str(binary), *arguments, "--format=json"]
    process = subprocess.run(launch, cwd=cwd, env=env, capture_output=True, timeout=120)
    report = json_object(process.stdout, f"{binary.name} low-descriptor {command}")
    schema = 2 if binary.name == "qlirgo" else 1
    require(process.returncode == code and report.get("outcome") == ("error" if code else "ok")
            and report.get("command") == command and report.get("format") == f"{binary.name}.result"
            and type(report.get("version")) is int and report["version"] == schema,
            f"{binary.name} {command} did not complete with the expected status at {LIMIT} descriptors")
    return report


def bounded_format(qlirgo, formatter, env, project):
    manifest = write_project(project)
    source = project / "src"
    paths = [f"module_{index:03}.qli" for index in range(WIDE)]
    for name in paths:
        (source / name).write_text(UNFORMATTED, encoding="utf-8")
    # Check via the orchestrator before applying any edits directly.
    before = inventory(project)
    single = source / paths[0]
    single_plan = capped_result(formatter, [str(single), "--check"], "fmt", project, env, code=1)["result"]
    orchestrated = ["fmt", "--check", "--manifest-path", str(manifest)]
    reported = capped_result(qlirgo, orchestrated, "fmt", project, env, code=1)
    check = reported["result"]
    require(check["source_count"] == WIDE and check["check"] is True
            and check["changed_files"] == paths and check["updated_files"] == []
            and inventory(project) == before, "orchestrated --check did not preserve all source bytes")
    require(check["tool"]["executable_sha256"] == f"sha256:{file_digest(formatter)}"
            and check["orchestrator"]["executable_sha256"] == f"sha256:{file_digest(qlirgo)}",
            "orchestrated check used different candidate tools")

    direct = capped_result(formatter, [str(source)], "fmt", project, env)["result"]
    require(direct["source_id"] == check["source_id"] and direct["updated_files"] == paths
            and direct["formatted_source_id"] == check["formatted_source_id"]
            and all((source / name).read_text(encoding="utf-8") == FORMATTED for name in paths),
            "direct formatting did not apply the checked edits")
    checked = capped_result(qlirgo, orchestrated, "fmt", project, env)["result"]
    require(checked["changed_files"] == checked["updated_files"] == []
            and checked["source_id"] == direct["formatted_source_id"],
            "formatted sources did not pass the same orchestrated check")

    formatted = inventory(project)
    stale = capped_result(formatter, [str(single), f"--expect-source-id={single_plan['source_id']}"],
                          "fmt", project, env, code=1)
    require([row["id"] for row in stale["diagnostics"]] == ["source_changed"]
            and inventory(project) == formatted, "stale staging identity did not reject without writes")

    single.write_text(UNFORMATTED, encoding="utf-8")
    (source / "zz_invalid.qli").write_text("fn incomplete", encoding="utf-8")
    invalid = inventory(project)
    refusal = capped_result(formatter, [str(source)], "fmt", project, env, code=1)
    require([row["id"] for row in refusal["diagnostics"]] == ["parse"]
            and inventory(project) == invalid, "formatter wrote files before rejecting invalid source")
    return dict(sources=WIDE, direct_updates=len(direct["updated_files"]),
                orchestrated_check_preserved_bytes=True, stale_identity_preserved_bytes=True,
                invalid_source_preserved_bytes=True)


def wide_docs_build(qlirgo, kernel, env, project):
    manifest = write_project(project)
    (project / "src" / "main.qli").write_text(FORMATTED, encoding="utf-8")
    for index in range(WIDE):
        sibling = project / "docs" / f"part_{index:03}"
        sibling.mkdir()
        (sibling / "index.md").write_text(f"# Part {index}\n", encoding="utf-8")
    args = ["build", "--manifest-path", str(manifest)]
    first = capped_result(qlirgo, args, "build", project, env)["result"]
    tool_sha = file_digest(qlirgo)
    identity = first["input_id"]
    require(identity.startswith("sha256:") and SHA.fullmatch(identity[7:]), "invalid build input identity")
    relative = f"target/qlirgo/{identity[7:]}/{tool_sha}"
    require(first["artifact_path"] == relative and first["qleisli_check"]["status"] == "passed"
            and first["native_decisions"]["checker_paths"] == [str(kernel)]
            and first["tool"]["executable_sha256"] == f"sha256:{tool_sha}", "build used different paired inputs")
    artifact = project / relative
    expected = {f"snapshot/{name}": sha for name, sha in inventory(project).items() if not name.startswith("target/")}
    saved = inventory(artifact)
    require(set(saved) == {"module-index.json", "build-record.json", *expected}
            and all(saved[name] == sha for name, sha in expected.items()),
            "wide documentation build changed the input bytes or inventory")
    second = capped_result(qlirgo, args, "build", project, env)["result"]
    require(second == first and inventory(artifact) == saved, "repeated build changed the validated artifact")
    (artifact / "unlisted.txt").write_text("unlisted\n", encoding="utf-8")
    changed = inventory(artifact)
    refused = capped_result(qlirgo, args, "build", project, env, code=1)
    require([row["id"] for row in refused["diagnostics"]] == ["artifact_mismatch"]
            and inventory(artifact) == changed, "build did not refuse the altered inventory without overwriting")
    return dict(docs_siblings=WIDE, artifact_path=relative, inventory_files=len(saved),
                reused_validated_artifact=True, rejected_extra_file=True)


def release_probes(binaries, kernel):
    env = dict(PATH=str(binaries), QLEISLI_KERNEL=str(kernel))
    grouped = grouped_import(binaries / "qlilint", env)
    with tempfile.TemporaryDirectory(prefix="qleisli-v031-descriptors-") as temporary:
        root = Path(temporary).resolve()
        formatting = bounded_format(binaries / "qlirgo", binaries / "qlifmt", env, root / "format")
        build = wide_docs_build(binaries / "qlirgo", kernel, env, root / "build")
    return dict(grouped_import=grouped, descriptor_limit=LIMIT, formatting=formatting, build_reuse=build)


def verify_release_probes(probes, qlirgo_sha256):
    require(type(probes) is dict and probes.get("descriptor_limit") == LIMIT,
            "missing v0.3.1 companion release probes")
    grouped = probes["grouped_import"]
    text = grouped["text"]
    require(grouped["lint"] == "unused_import" and grouped["repair"] == "passed"
            and grouped["range"] == {"path": "main.qli", "start": 19, "end": 20, "line": 1, "column": 20}
            and text.startswith("main.qli:1:20: warning[unused_import]:") and "`z`" in text,
            "missing exact grouped-import range and repair evidence")
    formatting = probes["formatting"]
    require(formatting["sources"] == WIDE and formatting["direct_updates"] == WIDE
            and all(formatting[key] is True for key in ("orchestrated_check_preserved_bytes",
                                                       "stale_identity_preserved_bytes",
                                                       "invalid_source_preserved_bytes")),
            "missing low-descriptor formatting evidence")
    reuse = probes["build_reuse"]
    path = reuse["artifact_path"].split("/")
    require(reuse["docs_siblings"] == WIDE and reuse["inventory_files"] == WIDE + 4
            and reuse["reused_validated_artifact"] is True and reuse["rejected_extra_file"] is True
            and len(path) == 4 and path[:2] == ["target", "qlirgo"] and SHA.fullmatch(path[2])
            and type(qlirgo_sha256) is str and SHA.fullmatch(qlirgo_sha256) and path[3] == qlirgo_sha256,
            "missing low-descriptor build reuse and artifact inventory evidence")
