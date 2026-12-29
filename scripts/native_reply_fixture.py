"""Damage one selected reply while retaining all preceding real checks.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
from pathlib import Path
import sys


def damaged_reply(directory, kernel, mode):
    path = directory / 'bad-reply'
    # The host clears the environment. Record the interpreter and the real
    # checker explicitly and handle both one-shot and stream framing.
    path.write_text(f'#!{sys.executable}\nkernel = {str(Path(kernel).resolve())!r}\nmode = {mode.encode()!r}\n' + r'''
import struct
import subprocess
import sys


def check(packet):
    result = subprocess.run([kernel, '--verify-request'], input=packet, capture_output=True, timeout=45)
    assert result.returncode in (0, 1), result
    _, version, length = struct.unpack_from('<3I', packet, 4)
    reply = result.stdout
    if packet[16 + version:16 + version + length] == mode:
        assert result.returncode == 0
        reply = reply[:-1]
    return result.returncode, reply


if sys.argv[1:] == ['--verify-request']:
    status, response = check(sys.stdin.buffer.read())
    sys.stdout.buffer.write(response)
    sys.exit(status)
assert sys.argv[1:] == ['--verify-request-stream']
while size := sys.stdin.buffer.read(4):
    status, response = check(sys.stdin.buffer.read(int.from_bytes(size, 'little')))
    sys.stdout.buffer.write(struct.pack('<BI', status, len(response)) + response)
    sys.stdout.buffer.flush()
''')
    path.chmod(0o700)
    return str(path)
