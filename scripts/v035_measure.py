#!/usr/bin/env python3
"""Measure the independently selected v0.3.5 source pair on three native hosts.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_v035_requirements as criteria
from native_measurement import OBJECTS, PLAN, Measurement, check_selection

PROFILE = Measurement(criteria)

# The existing candidate and public trials use only the v0.3.5 profile.
environment_identity = PROFILE.environment_identity
review = PROFILE.review
compare = PROFILE.compare


if __name__ == "__main__":
    [_, action] = sys.argv
    PROFILE.main(action)
