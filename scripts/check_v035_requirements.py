#!/usr/bin/env python3
"""Authenticate the separate v0.3.5 criteria and the exact pair selected by the candidate.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from check_qleisli_sources import PIN
import paired_requirements

PRODUCT_VERSION = "0.3.5"
REQUIREMENTS = "release/v0.3.5-requirements.json"
REVIEW = "release/v0.3.5-requirements-review.md"
APPROVAL = "release/v0.3.5-requirements-approval.json"


def check(root, base, approval_commit, *, api=None, candidate=None):
    return paired_requirements.check(root, base, approval_commit, version=PRODUCT_VERSION,
                                     api=api, candidate=candidate)


if __name__ == "__main__":
    paired_requirements.main(PRODUCT_VERSION)
