#!/usr/bin/env python3
"""Repeat first use on a downloaded Qleisli GitHub Releases archive.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import json
import os
from pathlib import Path
import stat
import subprocess
import tarfile
import tempfile

from audit_linux_native import TARGET, file_record, read_policy, sha256
from audit_linux_runtime import add_network_arguments, network_snapshot
from check_distribution import DistributionError, clean_candidate, digest, extract_checked, read_archive, require
from check_ratification_packet import PacketError, json_object, read_file
from rehearse_linux_package import FIRST_USE_OPERATIONS, REQUEST, WIDE_VERSIONS, audit_extracted_package, source_metadata

PUBLIC_ASSETS = "https://github.com/MGYamada/Qleisli/releases/download"


def copy_download(download, archive, expected):
    descriptor = os.open(download, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(descriptor, "rb") as source:
        status = os.fstat(source.fileno())
        require(stat.S_ISREG(status.st_mode) and not status.st_mode & 0o7000,
                "download must be a regular file with an ordinary mode")
        require(status.st_size == expected["size"], "download size differs from the qualified archive")
        with archive.open("xb") as snapshot:
            remaining = status.st_size
            while remaining:
                block = source.read(min(remaining, 1024 * 1024))
                require(block, "download was truncated during capture")
                snapshot.write(block)
                remaining -= len(block)
            require(not source.read(1), "download grew during capture")
    recorded, _ = file_record(archive)
    require(recorded["size"] == expected["size"] and recorded["sha256"] == expected["sha256"],
            "download bytes differ from the qualified archive")
    return recorded


def verify_public_archive(source, download, asset_url, raw_candidate, candidate_digest, raw_policy, *, online_netns):
    require(digest(raw_candidate) == candidate_digest, "candidate record differs from the trusted SHA-256")
    candidate = json_object(raw_candidate, "Linux candidate rehearsal")
    require(candidate.get("format") == "qleisli.linux-package-rehearsal"
            and "development_pair_sha256" not in candidate
            and type(candidate.get("version")) is int and candidate["version"] == 1
            and candidate.get("target") == TARGET, "unknown Linux candidate rehearsal format or target")
    source = source.resolve(strict=True)
    metadata = source_metadata(source)
    require(all(candidate.get(key) == value for key, value in metadata.items()),
            "source commit, tree or standard library manifest differs from the qualified candidate")
    version = metadata["product_version"]
    prefix = f"qleisli-{version}-{TARGET}"
    expected = candidate.get("archive")
    require(type(expected) is dict and expected.keys() == {"name", "sha256", "size"}
            and expected["name"] == prefix + ".tar.gz" and sha256(expected["sha256"])
            and type(expected["size"]) is int and expected["size"] > 0,
            "invalid qualified Linux archive identity")
    require(asset_url == f"{PUBLIC_ASSETS}/v{version}/{expected['name']}",
            "expected the versioned GitHub Releases URL for the qualified Linux archive")
    native = candidate.get("native")
    first_use = candidate.get("first_use")
    require(type(native) is dict and sha256(native.get("baseline_sha256")) and type(first_use) is dict,
            "candidate rehearsal is missing its checked baseline or first-use observation")
    if version in WIDE_VERSIONS:
        wide = candidate.get("wide_phase")
        require(type(wide) is dict and wide.get("format") == "qleisli.packaged-wide-phase-preflight"
                and wide.get("product_version") == version,
                f"candidate rehearsal is missing its v{version} wide-phase observation")
    baseline_digest = native["baseline_sha256"]
    read_policy(raw_policy, baseline_digest)
    network_snapshot(online_netns)
    request = read_file(source, REQUEST)
    with tempfile.TemporaryDirectory(prefix="qleisli-public-linux-") as temporary:
        work = Path(temporary).resolve()
        archive = work / expected["name"]
        recorded = copy_download(download, archive, expected)
        expanded = work / prefix
        extract_checked(read_archive(archive, prefix), expanded)
        observations = audit_extracted_package(expanded, work, version, request, raw_policy,
                                               baseline_digest, online_netns, source=source)
        require(observations["native"] == native, "download startup dependencies or installed files differ from the candidate")
        require(observations["first_use"] == first_use, "download first use differs from the candidate")
        if version in WIDE_VERSIONS:
            # Native Reply.payload tuples are arrays in the candidate's JSON record.
            require(json.dumps(observations.get("wide_phase"), sort_keys=True, allow_nan=False)
                    == json.dumps(wide, sort_keys=True, allow_nan=False),
                    "download wide-phase observation differs from the candidate")
            offline = candidate.get("offline_runtime")
            require(type(offline) is dict and offline.get("format") == "qleisli.linux-offline-runtime-observation"
                    and type(offline.get("network")) is dict and offline["network"].get("interfaces") == ["lo"]
                    and type(offline.get("operations")) is dict,
                    "candidate rehearsal is missing its offline runtime trace")
            runtime = observations["online_runtime" if online_netns is None else "offline_runtime"]
            for operation in FIRST_USE_OPERATIONS:
                original = offline["operations"].get(operation)
                require(type(original) is dict and original.get("executed") == runtime["operations"][operation]["executed"],
                        f"download {operation} executable identities differ from the candidate")
        require(file_record(archive)[0] == recorded, "download snapshot changed during verification")
        require(clean_candidate(source) == metadata["source"], "source changed during public archive verification")
    mode = "online" if online_netns is None else "offline"
    return dict(format=f"qleisli.linux-public-archive-{mode}-receipt", version=1, target=TARGET, **metadata,
                candidate_record_sha256=candidate_digest, asset_url=asset_url,
                archive=dict(name=expected["name"], sha256=recorded["sha256"], size=recorded["size"]),
                **observations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", required=True, type=Path)
    parser.add_argument("--download", required=True, type=Path)
    parser.add_argument("--asset-url", required=True, help="versioned GitHub Releases URL used for acquisition")
    parser.add_argument("--candidate-record", required=True, type=Path)
    parser.add_argument("--candidate-record-sha256", required=True)
    parser.add_argument("--policy", required=True, type=Path)
    add_network_arguments(parser)
    args = parser.parse_args()
    try:
        report = verify_public_archive(args.source_root, args.download, args.asset_url,
                                       args.candidate_record.read_bytes(), args.candidate_record_sha256,
                                       args.policy.read_bytes(), online_netns=args.online_netns)
    except (DistributionError, PacketError, OSError, ValueError, KeyError, tarfile.TarError,
            subprocess.SubprocessError) as error:
        parser.exit(1, f"Linux public archive verification failed: {error}\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
