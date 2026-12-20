#!/usr/bin/env python3
"""Authenticate pinned v0.3.4 acquisition inputs using a distinct SSH namespace.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import verify_v033_acquisition as paired

VERSION = "0.3.4"
NAMESPACE = paired.namespace(VERSION)


def statement(policy, snapshot, revocations):
    return paired.statement(policy, snapshot, revocations, version=VERSION)


def trial_subject(snapshot):
    return paired.trial_subject(snapshot, version=VERSION)


def verify(args):
    return paired.verify(args, version=VERSION)


if __name__ == "__main__":
    paired.main(VERSION)
