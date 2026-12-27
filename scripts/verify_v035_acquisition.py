#!/usr/bin/env python3
"""Authenticate v0.3.5 candidate or explicitly selected public inputs using a distinct SSH namespace.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import verify_v033_acquisition as paired

VERSION = "0.3.5"
NAMESPACE = paired.namespace(VERSION)


def statement(policy, snapshot, revocations):
    return paired.statement(policy, snapshot, revocations, version=VERSION)


def trial_subject(snapshot):
    return paired.trial_subject(snapshot, version=VERSION)


def verify(args):
    return paired.verify(args, version=VERSION)


def verify_public(args):
    return paired.verify(args, version=VERSION, published=True)


if __name__ == "__main__":
    paired.main(VERSION)
