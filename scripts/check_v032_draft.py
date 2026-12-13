"""Read-only verification of the v0.3.2 draft. Do not log or re-upload package bytes.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import io
import json
import os
from pathlib import Path
import platform
import plistlib
import socket
import subprocess
import sys
import tarfile
from zipfile import ZipFile

from check_distribution import digest, extract_checked, git, read_archive, require, verify_extracted_source
from check_maintained_support import RUST, build_workspace, fetch_companion, selected_pin, verify_locks
from check_qleisli_sources import file_digest
from check_qlirgo_support import TOOLS, WORKSPACES, capture_companion
from check_v032_wide_package import check as check_wide
from rehearse_macos_pkg import first_use, inventory
from stage_qlirgo_support import ROOT, support_files, verify_package

SOURCE = "c194dfdaf36dbdab44288ec7dcc4bb57a3679150"
PAIR = "f3e0b330b2eb6de3eed1b1d3687b4c751283b7bd"
VERSION = "0.3.2"
REPO = "repos/MGYamada/Qleisli"
EXAMPLE = "8b176bc06de450383d666fc109b6ae024643430d4edc694d22bbd562eb5a96ad"
TAG = "3b65825c624622347f3f3bc1271b354d6017c864361d4824143488dbc5fd316e"
CRATE = "7a309f2b0107dd2e3ccb41538e50c8f618f4df06389b3963c59db88c0f87ca93"
SUPPORT = "05882eca635a4d24495d5de45262f2c548311279053243e0ea8ecc72e4aab581"
PACKAGES = {
    "aarch64-apple-darwin": (
        876169040, "qleisli-0.3.2-aarch64-apple-darwin.pkg", 38892624,
        "f659259ebe2a8a8d6cb57aa3bde17732061f7f860cb61be2be78247d7a224f31",
        "91da01cd08cc619767b971493dfed38c059c582d8740e8bbd3c3e1cf0a92c308",
        "cf106f7241352a64c9631a365ff42b1f5be74c6c69cd492c23cef77313949381",
    ),
    "x86_64-apple-darwin": (
        876169333, "qleisli-0.3.2-x86_64-apple-darwin.pkg", 42781379,
        "9e68350bb8e4385b58527d4c01f1db0dc714ec249875fdd6c0a7162a874d65c4",
        "05780b978bfe1f7e369034fe68922959079e65bbe472a36050cac7c01e86bfae",
        "36206ba97ca64bf5c105269f5396c261c2a5a717f586a0290ad36193c4c57571",
    ),
    "x86_64-unknown-linux-gnu": (
        876169746, "qleisli-0.3.2-x86_64-unknown-linux-gnu.tar.gz", 42836144,
        "7c061e384797cfaefef5f0e38895c58fdcbc815a899b8a8d21737454c5f03c01",
        "f0ceba7239e9bf87a1a41761b15069e97044ec71b30f7531d14be82229b592f8",
        "dd3bd69dc1cd3f747adb4ec008a10a5860851af745029f75290c1788e5ac78bd",
    ),
}


def api(path, *, download=False):
    header = ["-H", "Accept: application/octet-stream"] if download else []
    allowed = {"releases/480758404", "releases/assets/876170992", "actions/artifacts/16642348253/zip"}
    allowed.update(f"releases/assets/{p[0]}" for p in PACKAGES.values())
    require(path in allowed, "unapproved resource")
    return subprocess.check_output(["gh", "api", "--method", "GET", *header, f"{REPO}/{path}"], timeout=300)


def save(path, data):
    with path.open("x") as out:
        json.dump(data, out, indent=2, sort_keys=True)


def acquire(work, target):
    ident, name, size, sha, _, _ = PACKAGES[target]
    release = json.loads(api("releases/480758404"))
    require(release["id"] == 480758404 and release["target_commitish"] == SOURCE and release["draft"] is True
            and release["tag_name"] == "v0.3.2" and release["published_at"] is None, "wrong release")
    asset, = [x for x in release["assets"] if x["id"] == ident]
    require(asset["name"] == name and asset["state"] == "uploaded" and asset["size"] == size
            and asset["digest"] == "sha256:" + sha, "unexpected draft asset")
    checks = api("releases/assets/876170992", download=True)
    require(digest(checks) == "a982840e5a1252b18e832381a174adc275baa5e2b61dc74c118f0e82291ce19e"
            and f"{sha}  {name}".encode() in checks.splitlines(), "wrong draft checksums")
    pkg = api(f"releases/assets/{ident}", download=True)
    require(len(pkg) == size and digest(pkg) == sha, "download differs from the reviewed package")
    (work / name).write_bytes(pkg)
    support = api("actions/artifacts/16642348253/zip")
    require(digest(support) == SUPPORT, "support archive digest mismatch")
    (work / "support.zip").write_bytes(support)
    print("Verified exact draft package and supporting CI artifact.")


def stage(work, target):
    require("GH_TOKEN" not in os.environ and file_digest(work / "support.zip") == SUPPORT, "invalid stage")
    with ZipFile(work / "support.zip") as z:
        crate = z.read("maintained-support/package-target/package/qleisli-tooling-0.3.2.crate")
        report = json.loads(z.read("maintained-support/report.json"))
    files, identity = support_files(ROOT, SOURCE)
    pin = selected_pin(ROOT, VERSION)
    require(digest(crate) == report["support_package_sha256"] == CRATE and
            report["companion_commit"] == pin["commit"] == PAIR and
            report["candidate"] == dict(clean=True, commit=SOURCE, tree=identity["source_tree"]), "wrong pairing")
    package = verify_package(crate, files, VERSION)
    support, companion = work / "support", work / "companion"
    sources, locks = capture_companion(fetch_companion(work, PAIR), PAIR, support, VERSION, package["Cargo.lock"].data)
    verify_locks(locks, pin["locks"])
    extract_checked(package, support)
    extract_checked(sources, companion)
    env = dict(os.environ, CARGO_TARGET_DIR=str(work / "target"))
    if target.endswith("darwin"):
        env["MACOSX_DEPLOYMENT_TARGET"] = "15.0"
        arch = "arm64" if target.startswith("aarch64") else "x86_64"
        require(platform.machine() == arch and platform.mac_ver()[0].startswith("15."), "wrong macOS runner")
    else:
        require(platform.freedesktop_os_release()["VERSION_ID"] == "24.04"
                and os.confstr("CS_GNU_LIBC_VERSION") == "glibc 2.39", "wrong Ubuntu baseline")
    rust = subprocess.check_output(["rustc", "-vV"], text=True).splitlines()
    require(f"release: {RUST}" in rust and f"host: {target}" in rust, "wrong native toolchain")
    for w in WORKSPACES:
        label = Path(w).name or "qlirgo"
        build_workspace(companion / w, label, support, VERSION, target, work, env, offline=False)
        md = json.loads((work / (label + ".metadata.json")).read_bytes())
        require(not any("gmp" in p["name"] or "mpfr" in p["name"] for p in md["packages"]), "native dependency")
    verify_extracted_source(sources, companion)
    verify_extracted_source(package, support)
    tools = {k: file_digest(work / "target/release" / k) for k in TOOLS}
    origin = work / "example-origin"
    ref = "refs/tags/v0.1.0"
    git(work, "init", "--quiet", "--object-format=sha256", str(origin))
    git(origin, "-c", "protocol.version=2", "fetch", "--depth=1", "--no-tags",
        "https://github.com/Qleisli/example.git", f"{ref}:{ref}")
    require(git(origin, "rev-parse", "--show-object-format=storage", ref, ref + "^{commit}").decode().splitlines()
            == ["sha256", TAG, EXAMPLE] and b"-----BEGIN" not in git(origin, "cat-file", "tag", TAG),
            "unexpected example object format, tag or commit")
    with tarfile.open(fileobj=io.BytesIO(git(origin, "archive", "--format=tar", EXAMPLE))) as bundle:
        bundle.extractall(work / "example", filter="data")
    save(work / "inputs.json", dict(source=SOURCE, companion=PAIR, support=CRATE, package=PACKAGES[target],
         locks=pin["locks"], tools=tools, target=target, example=EXAMPLE, tag=TAG, host=platform.platform()))


def install_mac(work, target, file):
    from sign_macos_package import checked_product, verify_gatekeeper
    from v032_distribution import check_product

    subprocess.run(["/usr/bin/xcrun", "stapler", "validate", file], check=True)
    verify_gatekeeper(file)
    info, _ = checked_product(file, target, "15.0", "XG8FD487GZ", work / "inspection")
    check_product(info, target)
    prefix = Path(info["install_location"])
    require(not os.path.lexists(prefix) and prefix.resolve() == prefix, "expected a clean destination")
    identifier = info["component"]["identifier"]
    require(identifier not in subprocess.check_output(["/usr/sbin/pkgutil", "--pkgs"], text=True).splitlines(),
            "existing package registration")
    require(file_digest(file) == PACKAGES[target][3], "changed installer")
    subprocess.run(["/usr/bin/sudo", "-n", "/usr/bin/sandbox-exec", "-p", PROFILE,
                    "/usr/sbin/installer", "-pkg", file, "-target", "/"], timeout=300, check=True)
    reg = plistlib.loads(subprocess.check_output(["/usr/sbin/pkgutil", "--pkg-info-plist", identifier]))
    require(reg["pkg-version"] == VERSION and reg["volume"] == "/" and
            reg["install-location"].strip("/") == str(prefix).lstrip("/")
            and inventory(prefix) == info["payload"], "installed payload mismatch")
    return prefix


PROFILE = "(version 1) (allow default) (deny network*)"


def isolate(work, target):
    name = PACKAGES[target][1]
    require(file_digest(work / name) == PACKAGES[target][3], "package changed")
    home = work / "fresh-home"
    home.mkdir()
    env = dict(HOME=str(home), TMPDIR=str(home), PATH="/usr/bin:/bin", LC_ALL="C")
    cmd = [sys.executable, "-B", Path(__file__).resolve(), "offline", work, target]
    if target.endswith("darwin"):
        prefix = install_mac(work, target, work / name)
        with socket.create_server(("127.0.0.1", 0)) as listener:
            address = listener.getsockname()
            with socket.create_connection(address, timeout=5), listener.accept()[0]:
                pass
            subprocess.run(["/usr/bin/sandbox-exec", "-p", PROFILE, *cmd, str(address[1]), prefix],
                           cwd=work, env=env, check=True, timeout=900)
    else:
        subprocess.run(["sudo", "-n", "unshare", "--net", "--", "setpriv", "--reuid", str(os.getuid()),
                        "--regid", str(os.getgid()), "--init-groups", "--no-new-privs", "--", "/usr/bin/env",
                        "-i", *(f"{k}={v}" for k, v in env.items()), *cmd, os.readlink("/proc/self/ns/net"),
                        work / "payload"], cwd=work, check=True, timeout=900)


def offline(work, target, control, prefix):
    require(os.geteuid() != 0, "test as an unprivileged user")
    _, name, _, archive, cli, checker = PACKAGES[target]
    require(file_digest(work / name) == archive, "changed asset")
    if target.endswith("darwin"):
        try:
            with socket.create_connection(("127.0.0.1", int(control)), timeout=2):
                raise ValueError("network isolation failed")
        except PermissionError:
            pass
        network = dict(loopback_refused=True)
        isolation = "installer client and first-use processes sandboxed, OS services outside observation"
    else:
        from audit_linux_runtime import offline_network

        # A network-only unshare inherits the host sysfs mount. Query the active namespace.
        network = offline_network(control)
        files = read_archive(io.BytesIO((work / name).read_bytes()), name.removesuffix(".tar.gz"))
        extract_checked(files, prefix)
        isolation = "extraction and first use in a separate network namespace"

    before = inventory(prefix)
    require(before["bin/qleisli"]["sha256"] == cli and before["bin/qleisli-kernel"]["sha256"] == checker,
            "wrong native pair")
    from check_signed_v032 import check_installed
    check_installed(work, target, prefix)
    smoke = first_use(prefix)
    wide = check_wide(prefix, cli, checker)
    require(len(wide["coefficients"]) == 10 and len(wide["checked_phases"]) == 6, "incomplete wide checks")
    tools = work / "target/release"
    meta = json.loads((work / "inputs.json").read_bytes())
    require({k: file_digest(tools / k) for k in TOOLS} == meta["tools"], "changed companion tools")
    env = dict(HOME=str(work / "fresh-home"), TMPDIR=str(work / "fresh-home"), PATH=str(tools),
               QLEISLI_KERNEL=str(prefix / "bin/qleisli-kernel"))
    results = {}
    for op in ("doctor", "check", "build"):
        report = json.loads(subprocess.check_output([tools / "qlirgo", op, "--format=json"], cwd=work / "example",
                                                    env=env, timeout=300))
        require(report["outcome"] == "ok" and not report["diagnostics"], "qlirgo failed")
        item = report["result"]
        if op == "doctor":
            require(len(item["checks"]) == 4 and all(x["status"] == "ready" for x in item["checks"]), "doctor")
            continue
        native = item["native_decisions"]
        require(native["complete"] and native["requests_checked"] == 15 and native["count"] == 275
                and item["source_count"] == 12 and item["qleisli_check"]["status"] == "passed"
                and item["input_id"] == "sha256:94f1dcdf4685e9bcf41b4e8b18567c6505e149d6b32a10bbbfbae416c474cba0"
                and native["checker_paths"] == [env["QLEISLI_KERNEL"]], "unverified example")
        results[op] = dict(requests=native["requests_checked"], decisions=native["count"], input_id=item["input_id"])
    env["QLEISLI_KERNEL"] = str(work / "missing")
    refusal = subprocess.run([tools / "qlirgo", "check", "--format=json"], cwd=work / "example",
                             env=env, capture_output=True, timeout=180)
    failed = json.loads(refusal.stdout)
    require(refusal.returncode and failed["outcome"] == "error" and failed["result"]["native_decisions"] is None
            and "cannot resolve Lean checker" in failed["diagnostics"][0]["message"], "unexpected fallback")
    require(inventory(prefix) == before, "package changed during first use")
    save(work / "results.json", dict(target=target, package_sha256=archive, isolation=isolation, network=network,
         companion=PAIR, example=EXAMPLE, doctor="ready", commands=results, missing_checker_refused=True,
         first_use=smoke, wide_coefficients=len(wide["coefficients"]), wide_phases=len(wide["checked_phases"]),
         route="source-pinned development checkout with explicit kernel, no public pairing or acquisition claim"))
    print("Verified offline first use, wide arithmetic and the source-pinned example.")


if __name__ == "__main__":
    action, folder, target_name, *args = sys.argv[1:]
    require(target_name in PACKAGES, "unsupported target")
    directory = Path(folder).resolve(strict=True)
    if action == "offline":
        offline(directory, target_name, args[0], Path(args[1]))
    else:
        {"acquire": acquire, "stage": stage, "isolate": isolate}[action](directory, target_name)
