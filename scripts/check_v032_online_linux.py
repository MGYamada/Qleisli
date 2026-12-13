"""Exercise the authenticated Linux candidate online, outside the source tree.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import io
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
from zipfile import ZipFile

from check_distribution import digest, extract_checked, read_archive, require
from rehearse_linux_package import REQUEST, ROOT, TARGET, audit_extracted_package, read_file

SOURCE = "c194dfdaf36dbdab44288ec7dcc4bb57a3679150"
ARTIFACT = "fbb54750353a32b5bab6dc3d285f68e3d8d3a60456cce5d812f5c6ebeb549ba0"
RECEIPT = "ad99fa8271b1ddd854016b42beb48c97c7e3d6ca2b3ae800792f765d22583c4e"
BASELINE = "6f7e5e919d23b915a091febfc39d34c98afddb2e5f7c6a3276b594cbc0912f91"
PACKAGE = "7c061e384797cfaefef5f0e38895c58fdcbc815a899b8a8d21737454c5f03c01"


def load(archive):
    require(digest(archive) == ARTIFACT, "wrong Actions archive")
    with ZipFile(io.BytesIO(archive)) as bundle:
        raw = bundle.read("evidence/rehearsal.json")
        policy = bundle.read("evidence/ubuntu-baseline.json")
        require(digest(raw) == RECEIPT and digest(policy) == BASELINE, "unreviewed evidence")
        candidate = json.loads(raw)
        entry = candidate["archive"]
        require(candidate["source"]["commit"] == SOURCE and candidate["target"] == TARGET
                and candidate["native"]["baseline_sha256"] == BASELINE, "wrong candidate")
        require(entry["name"] == f"qleisli-0.3.2-{TARGET}.tar.gz", "wrong filename")
        payload = bundle.read("output/" + entry["name"])
        require(digest(payload) == entry["sha256"] == PACKAGE and len(payload) == entry["size"] == 42836144,
                "different distribution bytes")
    return candidate, policy, read_archive(io.BytesIO(payload), entry["name"].removesuffix(".tar.gz"))


def main(work):
    require(os.geteuid() != 0 and not work.is_relative_to(ROOT) and "GH_TOKEN" not in os.environ,
            "use a fresh external directory without credentials")
    require(platform.machine() == "x86_64" and platform.freedesktop_os_release()["VERSION_ID"] == "24.04"
            and os.confstr("CS_GNU_LIBC_VERSION") == "glibc 2.39", "wrong native baseline")
    candidate, policy, files = load((work / "archive.zip").read_bytes())
    request = read_file(ROOT, REQUEST)
    pinned = subprocess.check_output(["git", "--no-replace-objects", "show", SOURCE + ":" + REQUEST], cwd=ROOT)
    require(request == pinned, "request fixture mismatch")
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        expanded = root / "package"
        extract_checked(files, expanded)
        seen = audit_extracted_package(expanded, root, "0.3.2", request, policy, BASELINE, None)
    for key in ("native", "first_use", "wide_phase"):
        require(json.loads(json.dumps(seen[key], allow_nan=False)) == candidate[key], "changed " + key)
    online = seen["online_runtime"]
    offline = candidate["offline_runtime"]
    require(any(x != "lo" for x in online["network"]["interfaces"]) and offline["network"]["interfaces"] == ["lo"],
            "both network conditions are required")
    require(online["operations"].keys() == offline["operations"].keys(), "changed operation inventory")
    for name, result in online["operations"].items():
        require(result["executed"] == offline["operations"][name]["executed"], "changed executables: " + name)
    with (work / "observed.json").open("x") as out:
        json.dump(dict(source=SOURCE, target=TARGET, archive=candidate["archive"], input_zip=ARTIFACT,
                       receipt_sha256=RECEIPT, abi="Ubuntu 24.04 / glibc 2.39", **seen),
                  out, sort_keys=True, indent=2, allow_nan=False)
    print("Online first use matches the pinned archive.", len(online["operations"]), "operations")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
