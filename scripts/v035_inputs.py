"""Check native trial inputs against the release and stage chosen by the entry point.

The v0.3.5 candidate and public entry points retain their original profile.
Each v0.3.6 entry point accepts only its independently reviewed stage.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import tempfile
from types import ModuleType, SimpleNamespace
from typing import NamedTuple

from check_ratification_packet import exact_keys, json_object
from check_release_ready import SHA, require
import v034_clock as clock
import v034_inputs as hosted
import v034_native as native
from v034_public import PHASES
from v034_transfer import digest, put
from native_companion import GNU, TARGETS, encode, native_host, pin
from native_measurement import PLAN, Measurement, check_selection as check_plan
import v035_measure as measure
import v035_public as public
import v035_transfer as transfer
from verify_v033_acquisition import signed_inputs

MODES = {"initial": ["online", "fresh_offline"], "replay": ["replay"]}
# SHA-256 of encode(selection(...)) from the reviewed installations and paired
# measurements. Changes require another inventory review, never a retry override.
SELECTIONS = {
    "aarch64-apple-darwin": "3ce3b1e55cf28faf8621d6afd7f7f6afaca45c6798eaca23652b70cb45805333",
    "x86_64-apple-darwin": "84fb6cd57e34bf386c89b87a3e66f30c897a522be36de041f22729c31773df89",
    "x86_64-unknown-linux-gnu": "44d8103880bbc2b0ffd9149b589b8ae4e901aa4b216d0983f58896d93c41c48d",
}


class Profile(NamedTuple):
    """The workflow code supplies this choice. No plan field may select its own verifier."""

    measurement: Measurement
    selections: dict
    publication: ModuleType | None = None

    @property
    def version(self):
        return self.measurement.version

    @property
    def label(self):
        return self.measurement.label

    @property
    def support(self):
        return f"qleisli-tooling-{self.version}.crate"

    def stage(self, published):
        if published:
            require(self.publication is not None and self.publication.VERSION == self.version,
                    "missing or mismatched public release selection")
            return "public"
        require(self.selections, "missing candidate selection")
        return "candidate"


V035 = Profile(measure.PROFILE, SELECTIONS, public)


def dispatch(raw, expected, controller, *, published=False, profile=V035):
    stage = profile.stage(published)
    modes = PHASES if published else MODES
    require(len(raw) <= 48000 and digest(raw) == expected, f"unexpected {stage} plan")
    plan = json_object(raw, f"{stage} plan")
    exact_keys(plan, PLAN | {"hosts"} | ({"release"} if published else set()), f"{stage} inputs")
    if published:
        profile.publication.decision(plan["release"])
    check_plan(plan, controller)
    phase = plan["phase"]
    require(plan["format"] == f"qleisli.{profile.label}-{stage}-plan" and phase in modes
            and type(plan["hosts"]) is dict and 0 < len(plan["hosts"]) <= len(TARGETS),
            f"expected initial or replay {stage} trials")
    rows = []
    for target, host in plan["hosts"].items():
        require(target in TARGETS and type(host) is dict and host["modes"] == list(modes[phase]),
                "require the complete set of native passes for this phase")
        hosted.host_inputs(target, host, phase)
        rows.extend(dict(target=target, runner=hosted.RUNNERS[target], mode=mode) for mode in host["modes"])
    return plan, rows


def selection(plan, target, snapshot):
    host = plan["hosts"][target]
    inputs = dict(target=target, support=plan["support"], build_sha256=host["build_sha256"],
                  platform_sha256=host["platform_sha256"], upstream_asset=snapshot["upstream_asset"],
                  qleisli=snapshot["executables"]["qleisli"], kernel=snapshot["executables"]["kernel"])
    if target != GNU:
        inputs.update(team_sha256=digest(host["apple_team"].encode("ascii")),
                      **{key: host[key] for key in ("signed_controller", "envelope", "receipts", "transfer_sha256")})
    return inputs


def check_selection(plan, target, snapshot, *, profile=V035):
    require(digest(encode(selection(plan, target, snapshot))) == profile.selections[target],
            "changed candidate inventory, measurements or transfer")


def documents(plan, target, *, published=False, profile=V035):
    """Check signature, clock policy, expiry and revocations before scheduling or fetching."""
    host = plan["hosts"][target]
    stage = profile.stage(published)
    require(plan["phase"] in (PHASES if published else MODES), "wrong verification stage")
    replay = plan["phase"] in ("replay", "public_replay")
    with tempfile.TemporaryDirectory() as tmp:
        root = native.record_inputs(Path(tmp), host, replay, published=published)
        args = SimpleNamespace(records=root, policy=root / "policy.json", policy_sha256=host["policy_sha256"],
                               key=root / "authority.pub", signature=root / "policy.sig")
        policy, snapshot, revocations, _ = signed_inputs(args, version=profile.version, published=published)
        if published:
            prior = json_object((root / "previous-replay.json").read_bytes(), "candidate replay")
            require(revocations["issued_at"] > prior["revocations_as_of"]
                    or (revocations["issued_at"] == prior["revocations_as_of"]
                        and policy["revocations_sha256"] == prior["revocations_sha256"]),
                    "stale public revocations")
    require(policy["source_commit"] == plan["source"] and policy["target"] == target
            and policy["requirements_sha256"] == "sha256:" + plan["requirements_sha256"]
            and policy["os_abi"] == host["os_abi"] and policy["key_sha256"] == host["authority_sha256"]
            and policy["time_source_id"] == clock.source_id(stage)
            and snapshot["support_crate"]["sha256"] == plan["support_sha256"]
            and ("replay_sha256" in policy) == replay, f"wrong signed {stage} selection")
    if published:
        profile.publication.check_selection(plan, target, snapshot)
    else:
        check_selection(plan, target, snapshot, profile=profile)
    return snapshot


def installer(plan, scope, target, work, snapshot, *, profile=V035):
    host = plan["hosts"][target]
    filename = native.upstream(target, version=profile.version)
    package = snapshot["upstream_asset"]
    if target == GNU:
        spec = scope["distribution"]["unsigned_rehearsals"][GNU]
        require(spec["package"] == dict(name=filename, size=package["bytes"],
                                        sha256=package["sha256"].removeprefix("sha256:")), "wrong GNU selection")
        name = f"development-linux-pair-{plan['source']}-{spec['attempt']}"
        raw = hosted.download(spec, "unsigned-package-linux.yml", plan["source"], name, "output/" + filename)
        require(pin(raw) == package["sha256"] and len(raw) == package["bytes"], "wrong GNU package")
        put(work / filename, raw)
        return {}
    signed = host["signed_controller"]
    hosted.git("merge-base", "--is-ancestor", plan["approval"], signed)
    hosted.git("merge-base", "--is-ancestor", signed, plan["controller"])
    run = host["envelope"]["run_id"]
    workflow = "macos-signing-rehearsal.yml"
    raw = hosted.download(host["receipts"], workflow, signed, f"macos-signed-candidate-receipts-{target}-{run}-1",
                          "qualification-transfer.json", maximum=65536)
    require(digest(raw) == host["transfer_sha256"], "unreviewed verification transfer")
    record = json_object(raw, "verification transfer")
    recipient = record["recipient_der_sha256"]
    expected = dict(format=f"qleisli.{profile.label}-verification-transfer", version=1, source_commit=plan["source"],
                    target=target, filename=filename, recipient_der_sha256=recipient,
                    archive=dict(size=package["bytes"], sha256=package["sha256"].removeprefix("sha256:")),
                    retention_sha256=record["retention_sha256"], cms_sha256=record["cms_sha256"])
    require(encode(record) == encode(expected) and SHA.fullmatch(record["retention_sha256"])
            and SHA.fullmatch(record["cms_sha256"]) and record["retention_sha256"] != record["cms_sha256"],
            "wrong installer or transfer scope")
    transfer.certificate(os.environ["VERIFICATION_DER_BASE64"], recipient, before_signing=False)
    envelope = f"qualification-{profile.label}.cms"
    data = hosted.download(host["envelope"], workflow, signed, f"verification-{profile.label}-{target}-{run}-1", envelope)
    require(digest(data) == record["cms_sha256"], "wrong encrypted verification copy")
    put(work / "transfer.json", raw)
    put(work / envelope, data)
    return dict(transfer=digest(raw), recipient=recipient)


def protected(*, published=False, profile=V035):
    plan, rows = dispatch(*hosted.protected_dispatch(), published=published, profile=profile)
    require(os.environ["GITHUB_TRIGGERING_ACTOR"] == os.environ["GITHUB_ACTOR"], "unexpected triggering actor")
    return plan, rows


def job(plan):
    target, mode = os.environ["TARGET"], os.environ["MODE"]
    require(target in plan["hosts"] and mode in plan["hosts"][target]["modes"], "wrong native job")
    native_host(target)
    return target, mode, Path(os.environ["MEASURE"])


def prepare(action, plan, rows, *, published=False, profile=V035):
    profile.stage(published)
    scope = profile.measurement.review(plan)
    if published:
        head = hosted.api("/git/ref/heads/main")
        require(head["ref"] == "refs/heads/main" and head["object"]["type"] == "commit"
                and head["object"]["sha"] == plan["controller"], "main changed after dispatch")
        release = profile.publication
        signer = dict(commit=release.CRITERIA, sha256=release.SIGNER, path=f"release/{release.TAG}-signer.txt")
        require(scope["distribution"]["signer_record"] == signer, "unapproved public signer record")
    require(scope["companion"]["tree"] == plan["companion_tree"], "unapproved companion tree")
    if action == "plan":
        for target in plan["hosts"]:
            documents(plan, target, published=published, profile=profile)
        return dict(source=plan["source"], companion=plan["companion"], matrix=encode(dict(include=rows)).decode().strip())
    require(action == "fetch", "unsupported native action")
    target, _, work = job(plan)
    require(os.environ["AUTHORITY_SHA256"] == plan["hosts"][target]["authority_sha256"],
            "acquisition key differs from the independent environment pin")
    snapshot = documents(plan, target, published=published, profile=profile)
    require(snapshot["std_content_id"] == scope["source_audit"]["std_content_id"], "wrong standard library")
    hosted.fetch_support(plan, work, profile.support)
    put(work / "scope.json", encode(scope))
    if published:
        return {}
    return installer(plan, scope, target, work, snapshot, profile=profile)
