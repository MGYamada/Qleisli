"""Bind the v0.3.5 public pair to each reviewed Qleisli download and its replay.

The companion controller authenticates its release and builds separately.
These checks cannot issue a record or authorize a release.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from check_release_ready import require
from v034_native import upstream
from v034_pair_use import check_pass, routes
from v034_transfer import digest
from v035_companion import SUPPORT, VERSION, encode
import v035_public as public
from verify_v033_acquisition import check_pair

FORMAT = "qlirgo.v035-pair-observation"
RELEASE_ID = 499686403
TAG_OBJECT = "e17e7609b28e249a68f08205323908d09041c061"
REQUIREMENTS = "254394d0a243101a2a5521a0997eadea89f21f2b99ff8a6fb646d370cc8640e0"
# examples/provision_verified_pair.rs from the signed qlirgo v0.3.5 tag.
INSTALLER = "sha256:11a17eea71701d7c797628ed8c726e6952fa5cb5ef1e80c010448c5aa3e487be"
# SHA-256 of encode(selection(...)) and of the original verified public
# replay receipt. The source-only companion is replaced on both routes.
SELECTIONS = {
    "aarch64-apple-darwin": "0cdbaeee6af29e61a523056d4610e5f041328ecf5a81d81e378aee3648ab2fdd",
    "x86_64-apple-darwin": "520fb0a7d5176f76275cf331d6084d5c7c31858a3f426ec109f2a7d2b589002b",
    "x86_64-unknown-linux-gnu": "11394c7a85da4eb3cea4391b1e6ba8727b8346442cafa14405c776526078571c",
}
REPLAYS = {
    "aarch64-apple-darwin": "sha256:f8896133653fc9d3092c95cfe1312619c5e61360ddc41bb07ad3330b3ecfa1aa",
    "x86_64-apple-darwin": "sha256:40141530aeb8d621cc00b9b8561fbcf54a24fcff334a479a03335957c333f383",
    "x86_64-unknown-linux-gnu": "sha256:ca3f5942e374e4ea61332853c31317171fb74a8ae982de2bd1e59f193f40f6f1",
}


def selection(snapshot):
    fields = {k: snapshot[k] for k in ("target", "os_abi", "upstream_asset", "std_content_id",
                                       "compatibility_id", "support_crate", "candidate_id", "public_id")}
    return dict(fields, qleisli=snapshot["executables"]["qleisli"], kernel=snapshot["executables"]["kernel"])


def check_selection(policy, snapshot):
    """Compare authenticated documents with the completed public qualification."""
    routes(policy, snapshot)
    target = policy["target"]
    require(policy["source_commit"] == public.SOURCE and policy["requirements_sha256"] == "sha256:" + REQUIREMENTS
            and snapshot["product_version"] == VERSION and policy["os_abi"] == snapshot["os_abi"]
            and digest(encode(selection(snapshot))) == SELECTIONS[target], "different v0.3.5 public selection")
    if policy["stage"] == "pair":
        require(snapshot["test_scope"]["previous_replay_id"] == REPLAYS[target], "different public replay")


def check_report(report, snapshot):
    """Check the operation before installing Qleisli and again in the isolated process."""
    acquired, host = report["acquisition"], report["target"]
    require(report["format"] == FORMAT and type(report["version"]) is int and report["version"] == 1
            and report["release_authority"] is False and report["source"] == public.SOURCE
            and report["requirements_sha256"] == REQUIREMENTS and acquired["product_version"] == VERSION
            and acquired["format"] == "qleisli.v035-acquisition-input"
            and type(acquired["version"]) is int and acquired["version"] == 1, "wrong pair report")
    check_pair(acquired, report["phase"], report["route"], host)
    check_pass(report, acquired)
    receipt = report["public"]
    name = upstream(host, version=VERSION)
    require(report["package"] == name and receipt["tag"] == public.TAG and receipt["release_id"] == RELEASE_ID
            and receipt["tag_object"] == TAG_OBJECT and receipt["signer_sha256"] == public.SIGNER
            and receipt["anonymous"] is True and receipt["url"] == public.DOWNLOAD + name,
            "different public download")
    if acquired["stage"] == "installed":
        require(report["installer_source_sha256"] == INSTALLER
                and report["installer_target"] == acquired["companion_target"], "wrong installed helper")
    else:
        require(not {"installer_source_sha256", "installer_target"}.intersection(report), "helper during trial")
    check_selection(acquired, snapshot)
    require({k: receipt["package"][k] for k in ("bytes", "sha256")} == snapshot["upstream_asset"],
            "different public package")
