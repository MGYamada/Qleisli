#!/usr/bin/env python3
"""Run protected GitHub signing stages with only the credentials each stage needs.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from types import SimpleNamespace
from xml.etree import ElementTree

from check_macos_signing_credentials import IDENTITY_CATEGORIES, NOTARY_PROFILE, read_inputs, temporary_credentials
from check_ratification_packet import PacketError, json_object
from check_release_ready import require
from notarize_macos_package import finish, submit, write_record
from rehearse_macos_pkg import CHECKER, CLI, run
from macos_distribution import check_product, signing_input
from sign_macos_package import (DISTRIBUTION_VERSIONS, SIGNING_VERSIONS, identity_of, prepare,
                                require_native_target, sign_prebuild_image)


def receipt(path):
    return json_object(path.read_bytes(), path.name)


def signing_route(selection, team):
    return dict(target=selection["target"], minimum_macos=selection["minimum_macos"], team=team)


def sign_checker(work, selection, records):
    categories = ("Application",)
    inputs = read_inputs(os.environ, categories=categories, notary=False)
    route = signing_route(selection, inputs["APPLE_TEAM_ID"])
    original = work / "staged/payload" / CHECKER
    signed = work / "signed-checker"
    with temporary_credentials(inputs, categories=categories, notary=False, signing=True) as keychain:
        args = SimpleNamespace(**route, keychain=keychain, kind="checker", image=original, output=signed,
                               sha256=selection["checker"]["sha256"],
                               application_identity=inputs["APPLE_APPLICATION_IDENTITY"])
        result = sign_prebuild_image(args)
    signed.replace(original)
    write_record(records / "checker-signing.json", result)


def sign_product(work, selection, records, *, distribution=False):
    inputs = read_inputs(os.environ, notary=False)
    route = signing_route(selection, inputs["APPLE_TEAM_ID"])
    payload = work / "staged/payload"
    checker = receipt(records / "checker-signing.json")
    require(checker["target"] == route["target"] and checker["team"] == route["team"]
            and checker["input_sha256"] == selection["checker"]["sha256"]
            and identity_of(payload / CHECKER) == checker["image"],
            "staged checker differs from the signed checker receipt")
    built, cli = work / "compiler/target/release/qleisli", receipt(records / "cli-build.json")
    require(cli["format"] == "qleisli.paired-cli-build" and cli["version"] == 1 and cli["target"] == route["target"]
            and cli["source_commit"] == selection["source_commit"] and cli["gmp"] == selection["gmp"]
            and cli["checker"] == checker["image"]
            and identity_of(built) == {name: cli["cli"][name] for name in ("size", "sha256")},
            "the paired CLI differs from its build receipt")
    shutil.copyfile(built, payload / CLI)
    component = work / "paired-component.pkg"
    run("/usr/bin/pkgbuild", "--root", payload, "--identifier", selection["identifier"],
        "--version", selection["product_version"], "--install-location", selection["install_location"],
        "--ownership", "recommended", component)
    name = "signed-distribution.pkg" if distribution else "signed-rehearsal.pkg"
    with temporary_credentials(inputs, categories=IDENTITY_CATEGORIES, notary=False, signing=True) as keychain:
        args = SimpleNamespace(**route, keychain=keychain, component=component, output=work / name,
                               sha256=identity_of(component)["sha256"],
                               application_identity=inputs["APPLE_APPLICATION_IDENTITY"],
                               installer_identity=inputs["APPLE_INSTALLER_IDENTITY"])
        result = prepare(args, distribution_version=selection["product_version"] if distribution else None)
    if distribution:
        check_product(result, selection["target"], selection["product_version"])
    write_record(records / "product-signing.json", result)


def notarize(work, selection, records, *, distribution=False):
    inputs = read_inputs(os.environ, categories=(), notary=True)
    route = signing_route(selection, inputs["APPLE_TEAM_ID"])
    product = receipt(records / "product-signing.json")
    require(product["team"] == route["team"] and product["target"] == route["target"],
            "signed product receipt differs from the selected route")
    kind = "distribution" if distribution else "rehearsal"
    if distribution:
        check_product(product, selection["target"], selection["product_version"])
    with temporary_credentials(inputs, categories=(), notary=True) as keychain:
        args = SimpleNamespace(**route, keychain=keychain, notary_profile=NOTARY_PROFILE, wait_seconds=3600,
                               archive=work / f"signed-{kind}.pkg", sha256=product["archive"]["sha256"],
                               submission=records / "submission.json", output=work / f"stapled-{kind}.pkg")
        submit(args)
        result = finish(args)
    if distribution:
        check_product(result, selection["target"], selection["product_version"])
        require(result["payload"] == product["payload"], "stapling changed the distribution payload")
    write_record(records / "stapled-product.json", result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    stages = {"sign-product": sign_product, "notarize": notarize}
    parser.add_argument("stage", choices=("sign-checker", *stages))
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    try:
        selection = receipt(args.work / "staged/selection.json")
        require_native_target(selection["target"])
        records = args.work / "receipts"
        records.mkdir(exist_ok=True)
        distribution = os.environ.get("DISTRIBUTION_CANDIDATE", "false")
        require(distribution in ("true", "false"), "invalid signing mode")
        allowed = DISTRIBUTION_VERSIONS if distribution == "true" else SIGNING_VERSIONS
        require(selection["product_version"] in allowed, "unsupported signing product version")
        if distribution == "true":
            if selection["product_version"] in ("0.3.5", "0.3.6"):
                from v035_transfer import require_prepared
                require_prepared(args.work, selection, os.environ)
            selection = signing_input(selection)
        if args.stage == "sign-checker":
            if distribution == "true":
                write_record(records / "distribution-input.json", selection)
            sign_checker(args.work, selection, records)
        else:
            stages[args.stage](args.work, selection, records, distribution=distribution == "true")
    except (PacketError, OSError, ValueError, KeyError, TypeError, ElementTree.ParseError,
            subprocess.SubprocessError) as error:
        parser.exit(1, f"GitHub macOS signing {args.stage} failed: {error}\n")


if __name__ == "__main__":
    main()
