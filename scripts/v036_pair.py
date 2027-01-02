"""Bind the v0.3.6 public pair to each reviewed Qleisli download and its replay.

The companion controller authenticates its release and builds separately.
These checks cannot issue a record or authorize a release.

Copyright 2027 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from check_release_ready import require
from v034_native import upstream
from v034_pair_use import check_pass, routes
from v034_transfer import digest
from native_companion import encode
from v035_pair import selection
from v036_public import VERSION
import v036_public as public
from verify_v033_acquisition import check_pair

SUPPORT = "qleisli-tooling-0.3.6.crate"
FORMAT = "qlirgo.v036-pair-observation"
RELEASE_ID = 507035008
TAG_OBJECT = "1a558bd5daa2178b5ef8ce9da621ce490b60cb78"
REQUIREMENTS = "9c3aef48512b06c81bb015a351ffd895cb5f8ed6c18095f6d9d589dfdaa1c72b"
# examples/provision_verified_pair.rs from the signed qlirgo v0.3.6 tag.
INSTALLER = "sha256:8189d3bb62771ba22e503ecd87335c429156786563e88b2ba5b5d46266bc5f3d"
# SHA-256 of encode(selection(...)) and of the original verified public
# replay receipt. The source-only companion is replaced on both routes.
SELECTIONS = {
    "aarch64-apple-darwin": "c24dea890328c0d02f6766e7cfe78e6594ef86578ea10afee263859222fb8c02",
    "x86_64-apple-darwin": "c6c2cce60432f2f7f31a89b22d0943011c68e72fef6ebfb89f046b5f1ed73dbc",
    "x86_64-unknown-linux-gnu": "069af30f056d7a260b183ab77edce343a5b007f0a2c9c49e9e757d88e0b180db",
}
REPLAYS = {
    "aarch64-apple-darwin": "sha256:5ec383a1f706aa645f8d24dee57caf3748cc2664b6c32d396be5038c562920e4",
    "x86_64-apple-darwin": "sha256:1465b57098f61743be294430c6c7284b2ef0187b628f3101e9b5e0df091ac980",
    "x86_64-unknown-linux-gnu": "sha256:1792b8d416d971f47f04a7fcbc72254345f6ea4858eda8ec2eebab1edfa513ab",
}


def check_selection(policy, snapshot):
    """Compare authenticated documents with the completed public qualification."""
    routes(policy, snapshot)
    target = policy["target"]
    require(policy["max_offline_seconds"] == 86_400, "wrong v0.3.6 offline lifetime")
    require(policy["source_commit"] == public.SOURCE and policy["requirements_sha256"] == "sha256:" + REQUIREMENTS
            and snapshot["product_version"] == VERSION and policy["os_abi"] == snapshot["os_abi"]
            and digest(encode(selection(snapshot))) == SELECTIONS[target], "different v0.3.6 public selection")
    if policy["stage"] == "pair":
        require(snapshot["test_scope"]["max_offline_seconds"] == 86_400, "different trial lifetime")
        require(snapshot["test_scope"]["previous_replay_id"] == REPLAYS[target], "different public replay")


def check_report(report, snapshot):
    """Check the operation before installing Qleisli and again in the isolated process."""
    acquired, host = report["acquisition"], report["target"]
    require(report["format"] == FORMAT and type(report["version"]) is int and report["version"] == 1
            and report["release_authority"] is False and report["source"] == public.SOURCE
            and report["requirements_sha256"] == REQUIREMENTS and acquired["product_version"] == VERSION
            and acquired["format"] == "qleisli.v036-acquisition-input"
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
