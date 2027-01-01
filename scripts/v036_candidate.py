#!/usr/bin/env python3
"""Run only the protected v0.3.6 candidate trials on fresh native hosts.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_release_ready import require
import v034_inputs as hosted
import v035_candidate as native
from v035_inputs import Profile
from v036_measure import PROFILE as measurement

WORKFLOW = hosted.REPO + "/.github/workflows/v036-candidate-qualification.yml@refs/heads/main"
# SHA-256 of encode(selection(...)) from the original measurement run and
# the reviewed delivery inventories. Change only after a fresh review.
SELECTIONS = {
    "aarch64-apple-darwin": "4396462095420be84b545285fbdf0664e7b770d6b99ddea27204606138f88ba5",
    "x86_64-apple-darwin": "a789f6d53daa2f42dbdd02d0d5197800cb5595a2c52d2e4ca7571a32786c86bd",
    "x86_64-unknown-linux-gnu": "5f433447d2190a0d1a6cd8cd29b2fc28a620b48281a92b71582faad57da7a1be",
}
PROFILE = Profile(measurement, SELECTIONS)


def main(action):
    require(os.environ.get("GITHUB_WORKFLOW_REF") == WORKFLOW, "unexpected candidate workflow")
    if action in ("plan", "fetch"):
        head = hosted.api("/git/ref/heads/main")
        require(head["ref"] == "refs/heads/main" and head["object"]["type"] == "commit"
                and head["object"]["sha"] == os.environ["GITHUB_SHA"], "main changed after dispatch")
    native.main(action, profile=PROFILE)


if __name__ == "__main__":
    [_, command] = sys.argv
    main(command)
