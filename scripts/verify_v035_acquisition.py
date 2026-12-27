#!/usr/bin/env python3
"""Authenticate v0.3.5 acquisition inputs using a distinct SSH namespace.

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


def signed_pair_inputs(args, *, phase, route, target):
    """Check the signed documents before obtaining a published companion."""
    return paired.signed_inputs(args, version=VERSION, pair=(phase, route, target))


def verify_pair(args, *, phase, route, target):
    """Repeat authentication and compare all three actual archives on the native host."""
    return paired.verify(args, version=VERSION, pair=(phase, route, target))


if __name__ == "__main__":
    paired.main(VERSION)
