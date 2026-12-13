"""Measure a pre-publication candidate, keeping the actual tools on the runner.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from zipfile import ZipFile

import check_v032_draft as draft
from check_distribution import digest, require
from check_qleisli_sources import file_digest

DRIVER = Path(__file__).with_name("candidate_driver.rs")


def identity(file):
    require(file.is_file() and not file.is_symlink() and file.stat().st_size > 0, "invalid payload")
    return {"bytes": file.stat().st_size, "sha256": "sha256:" + file_digest(file)}


def package(folder, path):
    # Record exactly four files, with fixed archive metadata on every host.
    with tarfile.open(path, "x:", format=tarfile.USTAR_FORMAT) as stream:
        for name in sorted(draft.TOOLS):
            exe = folder / name
            item = tarfile.TarInfo("bin/" + name)
            item.mode = 0o755
            item.size = exe.stat().st_size
            with exe.open("rb") as data:
                stream.addfile(item, data)
    with tarfile.open(path, "r:") as stream:
        require(stream.getnames() == ["bin/" + k for k in sorted(draft.TOOLS)], "unexpected tar entries")
        for item in stream.getmembers():
            require(item.isfile() and digest(stream.extractfile(item).read()) ==
                    file_digest(folder / Path(item.name).name), "wrong candidate member")


def measure(work, target):
    root = work / "target/release"
    deps = root / "deps"
    (lib,) = deps.glob("libqlirgo_tools-*.rlib")
    stock = {k: identity(root / k) for k in draft.TOOLS}
    candidate = work / "candidate-bin"
    candidate.mkdir(mode=0o700)
    for name in draft.TOOLS:
        if name != "qlirgo":
            shutil.copy2(root / name, candidate / name)

    # f3e0b330b exposes run_qualified and verify_acquired_assets through its library.
    # Keep its ordinary CLI intact. Use the separate driver in the candidate only.
    cmd = ["rustc", "--edition=2024", "-O", "--crate-name", "candidate_driver",
           "-L", f"dependency={deps}", "--extern", f"qlirgo_tools={lib}",
           "--remap-path-prefix", f"{DRIVER.parent}=/candidate", str(DRIVER),
           "-o", str(candidate / "qlirgo")]
    for _ in range(2):
        subprocess.run(cmd, check=True, timeout=300)
        current = {k: identity(candidate / k) for k in draft.TOOLS}
        if _ == 0:
            first = current
    require(first == current and stock["qlirgo"] != current["qlirgo"], "driver relink mismatch")
    archive = work / "candidate.tar"
    package(candidate, archive)
    with ZipFile(work / "support.zip") as z:
        crate = z.read("maintained-support/package-target/package/qleisli-tooling-0.3.2.crate")
    require(digest(crate) == draft.CRATE, "unreviewed support")
    support = work / "qleisli-tooling-0.3.2.crate"
    with support.open("xb") as out:
        out.write(crate)
    return dict(source=draft.SOURCE, companion=draft.PAIR, target=target, driver=identity(DRIVER),
                stock=stock, executables=current, companion_asset=identity(archive),
                support_crate=identity(support), rustc=subprocess.check_output(["rustc", "-vV"], text=True))


def main():
    action, directory, target = sys.argv[1:]
    work = Path(directory).resolve(strict=True)
    require(target in draft.PACKAGES, "unexpected platform")
    if action == "support":
        content = draft.api("actions/artifacts/16642348253/zip")
        require(digest(content) == draft.SUPPORT, "unexpected CI inputs")
        with (work / "support.zip").open("xb") as out:
            out.write(content)
        return
    require(action == "build" and "GH_TOKEN" not in os.environ and "GITHUB_TOKEN" not in os.environ,
            "unexpected stage or credential")
    if target.endswith("darwin"):
        os.environ["MACOSX_DEPLOYMENT_TARGET"] = "15.0"
    draft.stage(work, target)
    report = measure(work, target)
    inputs = json.loads((work / "inputs.json").read_bytes())
    require(inputs["tools"] == {k: v["sha256"][7:] for k, v in report["stock"].items()}, "stock tools changed")
    report.update(inputs=inputs, image=os.environ.get("ImageVersion"), runner=os.environ.get("ImageOS"),
                  controller=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"],
                  attempt=os.environ["GITHUB_RUN_ATTEMPT"])
    draft.save(work / "measured.json", report)


if __name__ == "__main__":
    main()
