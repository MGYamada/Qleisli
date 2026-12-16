"""Repeat the exact v0.3.3 Linux archive checks on separate clean hosts.

The reviewed requirements fix the source, input job, archive, CLI and checker.
The seven GNU/Ubuntu identities use the previously retained independent
baseline. A host image change requires review. No release or trial authority.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import io
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

from audit_linux_native import audit, bound_os_file, inventory, read_policy
from audit_linux_runtime import RuntimeAudit, network_snapshot, trace_paths
from check_distribution import DistributionError, clean_candidate, digest, extract_checked, read_archive, require
from check_paired_checker import smoke
from check_qleisli_sources import file_digest
from check_sparse_matrix_cutover import check as matrices
from check_v032_wide_package import check as wide
from rehearse_linux_package import CLI, KERNEL, ROOT, TARGET, rehearse

SOURCE = "27f99702dfaba6e9940f1823e1e86dd0d363db47"
TREE = "c5bfdb62bc47fe244f75d0094d8c55218599715a"
REQUIREMENTS = "1a802cd9a7f1137a44c78a252e510c49fc231e87e9519dda02653a538d8a4ac4"
APPROVAL = "3636f67e17cc4c6439e8d43aa1991232ca874f5a88db8e08e8cfe12ed9c9573b"
BASELINE = "6f7e5e919d23b915a091febfc39d34c98afddb2e5f7c6a3276b594cbc0912f91"
LEGACY = "91e02b43202a653ac302670ab734adc4cc90695b807df743b039845fe913ba5f"
ORIGINAL = "f04644a9bee05f63b15e4794e124de6a540d8e7f58304e23a9728c736594eba9"
ARCHIVE = "0fa637b7e7079eb9895b07112d6d25a32232ae8e8ce2aa723b5edb9e2cade5dc"
PRODUCT = "0.3.3"


def approved_input():
    raw = (ROOT / "release/v0.3.3-requirements.json").read_bytes()
    decision = (ROOT / "release/v0.3.3-requirements-approval.json").read_bytes()
    require(digest(raw) == REQUIREMENTS and digest(decision) == APPROVAL, "requirements or approval changed")
    req = json.loads(raw)
    require(req["candidate"] == SOURCE and req["scope"]["source_tree"] == TREE, "wrong source selection")
    approved = req["scope"]["distribution"]["unsigned_rehearsals"][TARGET]
    require((approved["run_id"], approved["attempt"], approved["artifact_id"], approved["zip_sha256"])
            == (49691159285, 1, 16952838396, ARCHIVE), "wrong original build")
    return approved


def load_archive(data):
    approved = approved_input()
    require(len(data) == 43429367 and digest(data) == ARCHIVE, "wrong Linux input ZIP")
    with ZipFile(io.BytesIO(data)) as z:
        require(len(z.namelist()) == len(set(z.namelist())), "duplicate ZIP member")
        policy = z.read("evidence/ubuntu-baseline.json")
        baseline = read_policy(policy, BASELINE)
        require(baseline["gmp"] is None and len(baseline["os_libraries"]) == 7, "unexpected baseline")
        raw = z.read("evidence/rehearsal.json")
        require(digest(raw) == ORIGINAL, "wrong development receipt")
        prior = json.loads(raw)
        require(prior["format"] == "qleisli.linux-development-package-rehearsal"
                and prior["source"] == dict(commit=SOURCE, tree=TREE, clean=True)
                and prior["target"] == TARGET and prior["product_version"] == PRODUCT
                and prior["native"]["baseline_sha256"] == BASELINE, "original ZIP provenance")
        package = approved["package"]
        require(prior["archive"] == package, "original archive claim")
        tar = z.read("output/" + package["name"])
        require(len(tar) == package["size"] and digest(tar) == package["sha256"], "unexpected tarball")
        files = read_archive(io.BytesIO(tar), package["name"].removesuffix(".tar.gz"))
        require(len(files) == 9 and {k: dict(mode=v.mode, size=len(v.data), sha256=digest(v.data))
                for k, v in files.items()} == prior["native"]["files"], "archive inventory")
        pair_raw = z.read("evidence/paired-native-build.json")
        pair = json.loads(pair_raw)
        require(digest(pair_raw) == prior["development_pair_sha256"] and pair["source_commit"] == SOURCE
                and pair["target"] == TARGET and pair["gmp"]["receipt_sha256"] == digest(z.read("evidence/gmp-build.json")),
                "paired build")
        for key, binary in (("cli", CLI), ("checker", KERNEL)):
            require(digest(files[binary].data) == pair[key]["sha256"] == approved["executables"][Path(binary).name],
                    "wrong selected executable")
        require(json.loads(z.read("evidence/legacy-kernel.json"))["checker_sha256"] == LEGACY, "legacy checker")
        matrix = json.loads(z.read("evidence/matrix-wire-cutover.json"))
        compatibility = json.loads(z.read("evidence/legacy-compatibility.json"))
    return prior, tar, files, policy, matrix, compatibility


def controls(payload, work, previous):
    # Trace copied executables in a separate prefix. The installed bytes stay unchanged.
    observations = []
    tracer = Path(shutil.which("strace")).resolve(strict=True)

    def observed(command, **options):
        binary = Path(command[0])
        checker = binary.with_name("qleisli-kernel")
        trace = work / f"control-{len(observations)}"
        result = subprocess.run([tracer, "--kill-on-exit", "-ff", "-qq", "-yy", "-s", "4096",
                                 "-e", "trace=execve,execveat,mmap,socket,connect", "-o", trace, "--", *command], **options)
        executed = set()
        for path in sorted(trace.parent.glob(trace.name + ".*")):
            rows = path.read_text(encoding="ascii").splitlines()
            network = [line for line in rows if line.startswith(("socket(", "connect("))]
            require(not any("AF_INET" in line for line in network), "unexpected Internet socket")
            launched, _ = trace_paths(line for line in rows if not line.startswith(("socket(", "connect(")))
            executed.update(launched)
        expected = {str(binary)}
        if result.returncode == 0:
            expected.add(str(checker))
            require(file_digest(checker) == file_digest(payload / KERNEL), "changed relocated checker")
        require(executed == expected and file_digest(binary) == file_digest(payload / CLI),
                "unexpected checker, subprocess or substitute")
        observations.append(dict(command=command[1], status=result.returncode, checker_started=str(checker) in executed,
                                 internet_socket_attempts=0,
                                 stdout_sha256=digest(result.stdout), stderr_sha256=digest(result.stderr)))
        return result

    result = smoke(payload / CLI, payload / KERNEL, legacy=previous, runner=observed, require_bound_identity=True)
    require(set(result["refusals"]) == {"missing", "wrong_release", "modified", "explicit", "symlink"}
            and [o["status"] for o in observations] == [0] * 3 + [1] * 6, "incomplete refusal controls")
    return dict(checks=result, observations=observations)


def dependency_refusals(payload, work, prior, policy, netns):
    # Exercise copies of the policy and throwaway payload entries only.
    baseline = read_policy(policy, BASELINE)
    libraries = baseline["os_libraries"]
    runtime = RuntimeAudit(payload, prior["native"], baseline, work, netns)
    denied = {}

    def reject(name, action, message):
        try:
            action()
        except DistributionError as error:
            require(message in str(error), f"unrelated failure in {name}: {error}")
            denied[name] = str(error)
        else:
            raise AssertionError("unexpected native dependency acceptance: " + name)

    reject("outside", lambda: runtime.bind("/usr/local/lib/libgmp.so.10"), "outside the payload")
    reject("unapproved-policy", lambda: read_policy(policy + b" ", BASELINE), "policy digest differs")
    missing = json.loads(policy)
    missing["os_libraries"].pop("libc.so.6")
    raw = json.dumps(missing).encode()
    reject("missing", lambda: audit(payload, raw, digest(raw)), "outside the reviewed baseline")
    library = "libc.so.6"
    path = Path(libraries[library]["path"])
    changed = libraries | {library: dict(path=str(path), sha256="0" * 64)}
    reject("modified", lambda: bound_os_file(library, path, changed), "OS library bytes differ")
    fake = work / library
    shutil.copyfile(path, fake)
    reject("host-path", lambda: bound_os_file(library, fake, libraries), "different OS library path")
    extra = payload / "libextra.so"
    require(not extra.exists() and not extra.is_symlink(), "unexpected pre-existing library")
    try:
        shutil.copyfile(path, extra)
        reject("extra-elf", lambda: audit(payload, policy, BASELINE), "native image inventory differs")
    finally:
        extra.unlink()
    return denied


def check_environment(env):
    require(not any(k.startswith("LD_") or k in {"GH_TOKEN", "GITHUB_TOKEN", "QLEISLI_KERNEL"} for k in env),
            "unexpected credentials or runtime overrides")


def run(source, work, old, netns):
    network = network_snapshot(netns)
    require(os.geteuid() != 0 and platform.machine() == "x86_64"
            and platform.freedesktop_os_release()["ID"] == "ubuntu"
            and platform.freedesktop_os_release()["VERSION_ID"] == "24.04"
            and os.confstr("CS_GNU_LIBC_VERSION") == "glibc 2.39", "expected unprivileged Ubuntu 24.04 x86_64")
    check_environment(os.environ)
    require(not work.is_relative_to(source) and not work.is_relative_to(ROOT) and ROOT != source,
            "isolate the controller, distribution and source")
    require(clean_candidate(source) == dict(commit=SOURCE, tree=TREE, clean=True), "wrong product checkout")
    require(old.is_file() and not old.is_symlink() and file_digest(old) == LEGACY, "wrong historical control")
    # Open and expand the input only inside the chosen network environment.
    prior, tar, files, policy, matrix, compatibility = load_archive((work / "archive.zip").read_bytes())
    previous = (old, LEGACY)
    mode = "offline" if netns is not None else "online"
    output = work / "records"
    output.mkdir()
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        temp = Path(tmp)
        stage = temp / "input"
        extract_checked(files, stage)
        exes = approved_input()["executables"]
        receipt = rehearse(source, stage, temp, policy, BASELINE, exes["qleisli"], exes["qleisli-kernel"],
                            online_netns=netns, wide_phase=True)
        require((temp / prior["archive"]["name"]).read_bytes() == tar, "recreated archive differs")
        require("development_pair_sha256" not in receipt and receipt["format"] ==
                ("qleisli.linux-package-rehearsal" if netns else "qleisli.linux-online-package-rehearsal"),
                "wrong rehearsal scope")
        for name in ("archive", "source", "native", "wide_phase", "first_use", "std_source_manifest_sha256"):
            require(json.loads(json.dumps(receipt[name])) == prior[name], "changed " + name)
        actual = receipt[mode + "_runtime"]["operations"]
        require(len(actual) == 29 and actual == prior["offline_runtime"]["operations"], "runtime inventory changed")
        relocated = temp / "another directory" / "relocated"
        relocated.parent.mkdir()
        stage.rename(relocated)
        cli, kernel = (relocated / CLI, exes["qleisli"]), (relocated / KERNEL, exes["qleisli-kernel"])
        checked = controls(relocated, temp, previous)
        rejected = dependency_refusals(relocated, temp, prior, policy, netns)
        cutover = matrices(cli, previous, kernel)
        compat = wide(relocated, cli[1], kernel[1], version=PRODUCT, legacy=previous)
        require(json.loads(json.dumps(cutover)) == matrix, "matrix replay differs")
        require(json.loads(json.dumps(compat)) == compatibility, "wide compatibility replay differs")
        require(inventory(relocated)[0] == prior["native"]["files"] and network_snapshot(netns) == network,
                "inventory or network changed")
    for name, obj in (("rehearsal", receipt), ("matrix", cutover), ("wide", compat), ("controls", checked),
                      ("dependencies", rejected), ("baseline", read_policy(policy, BASELINE))):
        with (output / (name + ".json")).open("x") as stream:
            json.dump(obj, stream, sort_keys=True, indent=2)
            stream.write("\n")
    summary = dict(source=SOURCE, source_tree=TREE, requirements=REQUIREMENTS, approval=APPROVAL, mode=mode,
                   abi="Ubuntu 24.04 x86_64 glibc 2.39", input_zip=ARCHIVE, baseline=BASELINE, archive=prior["archive"],
                   network=network, before_unpack=True, runtime=len(actual), release_authority=False,
                   authenticated_trial=False, public_download=False, files={
                       f.name: file_digest(f) for f in sorted(output.glob("*.json"))})
    with (output / "verification.json").open("x") as stream:
        json.dump(summary, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("legacy", type=Path)
    parser.add_argument("--online-netns")
    args = parser.parse_args()
    run(args.source.resolve(strict=True), args.work.resolve(strict=True), args.legacy, args.online_netns)
