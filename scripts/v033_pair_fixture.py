#!/usr/bin/env python3
"""Synthetic inputs for one GNU source-pair rehearsal. No production authority.

Only public metadata enters the fixture. No repository or release credential
is used. Each disposable Ed25519 key lives in a private temporary directory.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_v033_acquisition as acq
from check_distribution import require

SOURCE = "27f99702dfaba6e9940f1823e1e86dd0d363db47"
TREE = "c5bfdb62bc47fe244f75d0094d8c55218599715a"
CRITERIA = "sha256:1a802cd9a7f1137a44c78a252e510c49fc231e87e9519dda02653a538d8a4ac4"
APPROVAL = "sha256:3636f67e17cc4c6439e8d43aa1991232ca874f5a88db8e08e8cfe12ed9c9573b"
BASELINE = "6f7e5e919d23b915a091febfc39d34c98afddb2e5f7c6a3276b594cbc0912f91"
UPSTREAM_ZIP = "sha256:0fa637b7e7079eb9895b07112d6d25a32232ae8e8ce2aa723b5edb9e2cade5dc"
PREPARATION = "sha256:6460cd574dc016607834263fa1d42af94350b18dfafc6cf5a16c110357d9e2e4"
REVIEWER = {"bytes":6023968,"sha256":"sha256:72011edcc6dd7a4e931a71ed962152b5b6989ccc77b0836bb7ae3f50ae4d356b"}
ABI = "fixture-only Ubuntu 24.04 x86_64 glibc 2.39"
ROUTE = dict(route="candidate", target=acq.GNU, companion_target=acq.GNU)
LIMIT = 7200
INPUTS = {
    "upstream_asset": {
        "bytes": 42962539,
        "sha256": "sha256:5854ed574e1b48ee8f2941d1327c19d498874a0da83026396de4d8b0bd4c81d2"
    },
    "companion_asset": {
        "bytes": 49131520,
        "sha256": "sha256:3270cb9fc91f6429224d515f9f197090630076615c13e7bd9a4bf765f6c31ceb"
    },
    "support_crate": {
        "bytes": 1109140,
        "sha256": "sha256:2e4e7b777dff57b04e3bb2193ba8b0275e7047e76ba5ae54e072a5eadd361edb"
    },
    "executables": {
        "kernel": {
            "bytes": 134710288,
            "sha256": "sha256:940b127e157fd28e790f997720b447b055b399852911bb9d927c086bd05db152"
        },
        "qleisli": {
            "bytes": 13556552,
            "sha256": "sha256:947fbc53062493a7bb4c5d373e053b50c113baf02409f1152928293f1f124fba"
        },
        "qlidoc": {
            "bytes": 8198824,
            "sha256": "sha256:c08612ca98791a1360fbd4dfcdd922da3cd3055dc0e3a803dd4ecf51d6846ade"
        },
        "qlifmt": {
            "bytes": 7199240,
            "sha256": "sha256:90c4f909cfbfd49248caa3d5528fceeb30d7f800d4353728783c1c7581744102"
        },
        "qlilint": {
            "bytes": 14071912,
            "sha256": "sha256:b3597f71ff9f07219aa29b45c2235ba43fd2201472c59e5fe1db9cd9d38c8dd4"
        },
        "qlirgo": {
            "bytes": 19656560,
            "sha256": "sha256:3449270009febedd30c162ab4934ca2962b2f82a5ac3b88ea02e20c4d8742c9d"
        }
    },
    "std_content_id": "sha256:fe66835d18c2b96e05062c87189f5879790791714dd0d0e099cb1a64fe5ad901",
    "compatibility_id": "sha256:140543b449596ca1b59ed580b0727237cc1c7fcbb6b07ab83aaaf78899b2614a",
    "reviewed_build_files": {
        "upstream_build_id": "sha256:847384db7f6fbcfeadd8424b0fe2acb4ee61b50abb2f81a9cbd1f3037d847346",
        "companion_build_id": "sha256:0ba10ab9e7626618ab8347d99fc46de05696634336efe9629319af7d7d425e2d"
    }
}
COMPATIBLE = {
    "format": "qlirgo.pair-compatibility",
    "schema": 2,
    "qleisli_version": "0.3.3",
    "qlirgo_version": "0.3.3",
    "edition": "2026",
    "qrate_schema": 2,
    "profile": "finite-v0",
    "std_content_id": "sha256:fe66835d18c2b96e05062c87189f5879790791714dd0d0e099cb1a64fe5ad901",
    "support_crate_sha256": "sha256:2e4e7b777dff57b04e3bb2193ba8b0275e7047e76ba5ae54e072a5eadd361edb",
    "native": {
        "request": "QLR1",
        "response": "qleisli.native-result 4"
    },
    "rinfty": {
        "format": "rinfty-sparse-v1",
        "max_exponent": 1000000,
        "max_terms": 4096,
        "max_wire_bytes": 262144,
        "read": [
            "word_u64",
            "wide_gmp"
        ],
        "write": "wide_gmp"
    },
    "runtime": {
        "gmp": "static",
        "tooling_requires_gmp": False,
        "finite_matrix": {
            "domain": "rinfty-dyadic",
            "format": "qleisli.finite-matrix",
            "max_dimension": 256,
            "read": [
                2
            ],
            "write": 2
        }
    }
}


def enc(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def sha(data):
    return "sha256:" + sha256(data).hexdigest()


def put(path, data):
    with path.open("xb") as stream:
        stream.write(data)
    return sha(data)


def context(commit, run):
    require(re.fullmatch("[0-9a-f]{40}", commit) and re.fullmatch("[1-9][0-9]+", run), "invalid controller")
    return dict(controller=commit, run=run, attempt=1, fixture=True, release_authority=False)


def inputs(info, epoch):
    assets = {k: v for k, v in INPUTS.items() if k != "reviewed_build_files"}
    require(sha(enc(COMPATIBLE)) == assets["compatibility_id"], "changed compatibility bytes")
    scope = dict(stage="candidate", max_offline_seconds=LIMIT,
                 trust_root_id=sha(enc(["throwaway test authorities only", info])),
                 time_source_id=sha(enc(["unattested fixture UTC", info])), **INPUTS["reviewed_build_files"])
    dates = dict(issued_at=epoch, expires_at=epoch + LIMIT)
    snap = dict(**ROUTE, **dates, **assets, test_scope=scope, schema=2, os_abi=ABI, profile="finite-v0",
                product_version="0.3.3", edition="2026", qrate_schema=2)
    revoked = dict(**ROUTE, **dates, schema=1, revoked=[sha(b"unrelated fixture")])
    acq.check_compatibility(enc(COMPATIBLE), snap)
    return snap, revoked


def common(snap, rev):
    return dict(**ROUTE, stage="candidate", os_abi=ABI, max_offline_seconds=LIMIT,
                snapshot_sha256=sha(enc(snap)), revocations_sha256=sha(enc(rev)))


def policy(snap, rev, key, replay=None):
    p = dict(**common(snap, rev), source_commit=SOURCE, requirements_sha256=CRITERIA,
             clock="system_utc", key_sha256=sha(key), **{k: snap["test_scope"][k] for k in acq.BUILDS})
    if replay is not None:
        p["replay_sha256"] = sha(replay)
    acq.check_policy(p)
    return p


def disposable(snap, rev, replay=None):
    with tempfile.TemporaryDirectory(prefix="fixture-") as tmp:
        path = Path(tmp).resolve()
        key = path / "temporary"
        env = dict(HOME=str(path), PATH="/usr/bin:/bin", LC_ALL="C")
        def ssh(*cmd, data=None):
            return subprocess.run(["/usr/bin/ssh-keygen", *cmd], input=data, env=env, cwd=path,
                                  capture_output=True, check=True, timeout=30).stdout
        ssh("-q", "-t", "ed25519", "-C", "trial-fixture-only", "-N", "", "-f", key)
        public = key.with_suffix(".pub").read_bytes()
        p = policy(snap, rev, public, replay)
        message = acq.statement(enc(p), enc(snap), enc(rev))
        signature = ssh("-Y", "sign", "-f", key, "-n", acq.NAMESPACE, data=message)
    acq.verify_statement(acq.NAMESPACE, public, signature, message)
    return dict(policy=p, public=public.decode("ascii"), signature=signature.decode("ascii"))


def seed(info):
    snap, rev = inputs(info, int(time.time()))
    return dict(**info, snapshot=snap, revocations=rev, **disposable(snap, rev))


def verify_seed(data, expected, info):
    require(sha(data) == expected, "changed test packet")
    packet = json.loads(data)
    snap, rev = inputs(info, packet["snapshot"]["issued_at"])
    key = packet["public"].encode("ascii")
    p = policy(snap, rev, key)
    require(enc(dict(**info, snapshot=snap, revocations=rev, policy=p, public=packet["public"],
                     signature=packet["signature"])) == data, "unexpected test packet")
    acq.verify_statement(acq.NAMESPACE, key, packet["signature"].encode("ascii"),
                         acq.statement(enc(p), enc(snap), enc(rev)))
    for doc, version in ((snap, 2), (rev, 1)):
        acq.check_window(doc, version, p, int(time.time()))
    return packet


if __name__ == "__main__":
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    require(os.environ["GITHUB_RUN_ATTEMPT"] == "1", "use a fresh test workflow")
    info = context(os.environ["GITHUB_SHA"], os.environ["GITHUB_RUN_ID"])
    data = enc(seed(info))
    verify_seed(data, sha(data), info)
    require(b"PRIVATE KEY" not in data and len(data) <= 16384, "unexpected export")
    print("pin=" + put(args.output, data))
