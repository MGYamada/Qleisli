#!/usr/bin/env python3
"""Run v0.3.6 public installation trials on the approved protected workflow.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from v035_inputs import Profile
import v035_public_trial as workflow
from v036_measure import PROFILE as measurement
import v036_public as public

PROFILE = Profile(measurement, {}, public)


def main(action):
    workflow.main(action, profile=PROFILE)


if __name__ == "__main__":
    [_, command] = sys.argv
    main(command)
