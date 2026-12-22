#!/usr/bin/env python3
"""Build a reproducible source companion for a v0.3.5 trial without executing the product.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import native_companion as native
from native_companion import ARCHIVE, GNU, TARGETS, TOOLS, encode, identity, image, install, native_host, pack, pin

VERSION = "0.3.5"
SUPPORT = "qleisli-tooling-0.3.5.crate"


def build(work, product, companion, rust_bin, plan, *, offline=False):
    pair = native.Pair(VERSION, plan.get("companion"), plan.get("companion_tree"))
    return native.build(work, product, companion, rust_bin, plan, pair, offline=offline)
