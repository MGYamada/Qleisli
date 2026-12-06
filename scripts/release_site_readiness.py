"""Bind the checked versioned site to the same-run v0.3.1 distribution.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import tomllib

from assemble_release_site import RECEIPT, check_retained_release, read_stdlib_reference, validate_qptl
from check_ratification_packet import json_object
from check_release_ready import SHA, archive_bytes, digest, require
from stable_readiness import approved_next_companion

VERSION = "0.3.1"
JOB = "check-versioned-site"
MAINTAINED_JOB = "check-qleisli"


def artifact_name(context):
    return f"versioned-site-{context['commit']}-{context['attempt']}"


def verify_package(root, distribution, identity, stdlib, snapshot):
    require(distribution.keys() == {"distribution.json", "package.crate", "source.tar"},
            "missing complete distribution receipt for the release site")
    report = json_object(distribution["distribution.json"], "joined distribution report")
    require(report.get("format") == "qleisli.distribution-validation"
            and type(report.get("version")) is int and report["version"] == 2
            and report.get("status") == "passed" and "archive_rust" in report
            and report.get("candidate") == dict(commit=identity["commit"], tree=identity["tree"], clean=True)
            and report.get("package", {}).get("version") == VERSION,
            "site requires the completed distribution for the exact candidate")
    require(report.get("package_report_sha256") == stdlib["package_report_sha256"],
            "stdlib API used a different package producer report than distribution")
    crate = distribution["package.crate"]
    crate_sha = digest(crate)
    require(report.get("crate", {}).get("sha256") == stdlib.get("crate_sha256") == crate_sha,
            "stdlib API used a different crate than distribution")

    contents = archive_bytes(crate, prefix=f"qleisli-{VERSION}")
    vcs = json_object(contents[".cargo_vcs_info.json"].data, "release crate source")
    require(vcs["git"].get("sha1") == identity["commit"] and not vcs["git"].get("dirty"),
            "release site crate is for a different source commit")
    manifest = contents["stdlib/Qlirgo.toml"].data
    require(snapshot.read(root, "stdlib/Qlirgo.toml") == manifest,
            "release site crate bundled a different std manifest")
    std = stdlib["effective_std"]
    require(std.get("name") == "std" and std.get("version") == VERSION and std.get("edition") == "2026"
            and std.get("manifest_sha256") == f"sha256:{digest(manifest)}"
            and tomllib.loads(manifest.decode())["qrate"]["version"] == VERSION,
            "stdlib API used a different std manifest than the candidate crate")
    prefix = "stdlib/src/"
    sources = {name: item.data for name, item in contents.items()
               if name.startswith(prefix) and name.endswith(".qli")}
    expected_sources = {path.relative_to(root).as_posix() for path in (root / prefix).rglob("*.qli")}
    require(sources and sources.keys() == expected_sources, "release crate omitted or added bundled std sources")
    modules = sorted(
        (dict(name="std::" + name.removeprefix(prefix).removesuffix(".qli").replace("/", "::"),
              sha256=f"sha256:{digest(data)}") for name, data in sources.items()),
        key=lambda item: item["name"],
    )
    require(std["modules"] == modules, "stdlib API used different bundled source modules")
    for name, data in sources.items():
        require(snapshot.read(root, name) == data, f"bundled source differs from the release candidate: {name}")


def verify_site(root, evidence, job, context, approved, distribution, snapshot):
    expected = job.get("outputs", {}).get("site_manifest_sha256")
    require(job.get("result") == "success" and type(expected) is str and SHA.fullmatch(expected),
            "missing checked same-run versioned site")
    directory = evidence / artifact_name(context)
    site_root = directory / f"v{VERSION}"
    identity = dict(product_version=VERSION, commit=context["commit"], tree=context["tree"])
    raw = snapshot.read(site_root, RECEIPT)
    require(digest(raw) == expected, "release site differs from the trusted producer digest")
    site = check_retained_release(site_root, manifest_sha256=expected)
    require(site["candidate"] == identity, "release site is for a different version or candidate")

    qptl = snapshot.read(directory, "qptl-reference.json")
    require(digest(qptl) == site["inputs"]["qptl-html"], "release site has a different QPTL receipt")
    prefix = "api/qptl/"
    qptl_files = {name.removeprefix(prefix): value for name, value in site["files"].items()
                  if name.startswith(prefix)}
    validate_qptl(root, qptl, qptl_files, identity, context)

    stdlib = read_stdlib_reference(snapshot.read(directory, "stdlib-reference.json"),
                                   site["inputs"]["stdlib-markdown"], identity, context)
    pin = approved_next_companion(approved, identity)
    require((stdlib.get("companion_commit"), stdlib.get("companion_version"), stdlib.get("companion_lock_sha256"))
            == (pin["commit"], pin["version"], pin["lock_sha256"]),
            "stdlib API used a different approved companion")
    verify_package(root, distribution, identity, stdlib, snapshot)
    return stdlib


def verify_maintained_pair(evidence, job, context, stdlib, snapshot, checker_sha256):
    from check_v031_companion import verify_release_probes

    expected = job.get("outputs", {}).get("audit_sha256")
    require(job.get("result") == "success" and type(expected) is str and SHA.fullmatch(expected),
            "missing checked same-run maintained source audit")
    directory = evidence / f"maintained-qleisli-{context['commit']}-{context['attempt']}"
    raw = snapshot.read(directory, "maintained-qleisli.json")
    require(digest(raw) == expected, "maintained source audit differs from the trusted producer digest")
    audit = json_object(raw, "maintained source audit")
    require(audit.get("format") == "qleisli.maintained-source-audit"
            and type(audit.get("version")) is int and audit["version"] == 1
            and audit.get("status") == "passed" and audit.get("product_version") == VERSION,
            "unknown or failed maintained source audit")
    require(audit.get("context") == context and audit.get("candidate") ==
            dict(commit=context["commit"], tree=context["tree"], clean=True),
            "maintained source audit is for a different candidate or run")
    for name in ("package_report_sha256", "crate_sha256", "companion_commit", "companion_version",
                 "companion_lock_sha256", "linked_lock_sha256", "effective_std"):
        require(audit.get(name) == stdlib[name], f"maintained source audit used a different {name}")
    require(audit.get("kernel_sha256") == stdlib.get("kernel_sha256") == checker_sha256,
            "maintained sources and stdlib API must use the same-run Linux distribution checker")
    verify_release_probes(audit.get("release_probes"), audit.get("tools", {}).get("qlirgo"))
