#!/usr/bin/env python3
"""Build a reproducible source companion for a v0.3.4 trial without executing the product.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import native_companion as native
from native_companion import ARCHIVE, GNU, TARGETS, TOOLS, encode, identity, image, install, native_host, pack, pin

VERSION = "0.3.4"
COMPANION = "cf0138d1ef17d2e87bf05dc16f9a92c190f37963"
COMPANION_TREE = "bae2840db9d160bbdd6db5cee7c7bcca24518266"
SUPPORT = "qleisli-tooling-0.3.4.crate"


def resolve(workspace, package, target, env):
    return native.resolve(workspace, package, target, env, VERSION)


def build(work, product, companion, rust_bin, plan, *, offline=False):
    pair = native.Pair(VERSION, COMPANION, COMPANION_TREE)
    return native.build(work, product, companion, rust_bin, plan, pair, offline=offline)
