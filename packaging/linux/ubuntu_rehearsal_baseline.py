"""Record the known OS library identities for the Ubuntu 24.04 build rehearsal.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import hashlib
import json
from pathlib import Path

INTERPRETER = Path("/lib64/ld-linux-x86-64.so.2")
OS_DIRECTORY = Path("/usr/lib/x86_64-linux-gnu")
SONAMES = ("libc.so.6", "libdl.so.2", "libgcc_s.so.1", "libm.so.6", "libpthread.so.0", "librt.so.1")


def identity(path):
    resolved = path.resolve(strict=True)
    with resolved.open("rb") as stream:
        checksum = hashlib.file_digest(stream, "sha256").hexdigest()
    return {"path": str(resolved), "sha256": checksum}


def main():
    libraries = {name: identity(OS_DIRECTORY / name) for name in SONAMES}
    libraries[INTERPRETER.name] = identity(INTERPRETER)
    policy = dict(format="qleisli.linux-native-baseline", version=1, target="x86_64-unknown-linux-gnu",
                  interpreter=str(INTERPRETER), gmp=None, os_libraries=libraries)
    print(json.dumps(policy, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
