"""Check that bounded native stream frames retain independent exact decisions.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
import gzip
import json
import os
from pathlib import Path
import selectors
import struct
import subprocess
import time
import tomllib
import unittest

from native_packet import envelope, parse_reply, verification_projection, verification_request
from test_native_execution_protocol import FIXTURE, WORK_REPLY, inner, qdv

ROOT = Path(__file__).resolve().parents[1]
FRAME_LIMIT = 256


def framed(packet):
    return struct.pack("<I", len(packet)) + packet


def replies(data):
    cursor = 0
    result = []
    while cursor < len(data):
        if len(data) - cursor < 5:
            raise ValueError("truncated native reply header")
        status, length = struct.unpack_from("<BI", data, cursor)
        cursor += 5
        if status not in (0, 1) or not 0 < length <= len(data) - cursor:
            raise ValueError("invalid native reply frame")
        result.append((status, data[cursor:cursor + length]))
        cursor += length
    return result


def read_exact(stream, size, deadline):
    data = bytearray()
    with selectors.DefaultSelector() as selector:
        selector.register(stream, selectors.EVENT_READ)
        while len(data) < size:
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not selector.select(remaining):
                raise TimeoutError("native stream must reply before request EOF")
            chunk = os.read(stream.fileno(), size - len(data))
            if not chunk:
                raise EOFError("native stream closed during its reply")
            data.extend(chunk)
    return bytes(data)


class NativeRequestStream(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        fixture = json.loads((FIXTURE / "finite-graph-vectors.json").read_text(encoding="utf-8"))[0]
        cls.original = inner(fixture["artifact"])
        cls.view = qdv(fixture["view"])
        cls.product = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))["package"]["version"]

    def run_kernel(self, mode, body):
        result = subprocess.run([str(self.kernel), mode], input=body, capture_output=True, timeout=90)
        self.assertEqual(result.stderr, b"")
        return result

    def packet(self, *, product=None, budget=20_000_000, mode="--qirf-native", execution=True):
        body = envelope("2026", self.original, self.view if execution else b"")
        return verification_request(product or self.product, mode, body, budget=budget)

    def test_classical_history_and_work_are_local_to_each_root(self):
        # Reuse the bounded 6,000-constant regression, including its last ID.
        source = ROOT / "tests/fixtures/review_v030alpha/classical-6000.qirf.gz"
        artifact = json.loads(gzip.decompress(source.read_bytes()))
        program = artifact["programs"][0]
        self.assertEqual(len(program["operations"]), 6000)
        self.assertEqual(program["classical_outputs"], [5999])

        def packet(budget):
            original = envelope("2026", inner(artifact))
            return verification_request(self.product, "--qirf-native", original, budget=budget)

        exact = packet(12016)
        short = packet(12015)
        # Every instruction reads its predecessor. A duplicate at the very
        # end must fail even when the original output is still in scope.
        program["operations"][1:] = [
            dict(tag="classical_not", input=i - 1, output=i) for i in range(1, 6000)
        ]
        chain = packet(12016)
        program["operations"][-1]["output"] = 0
        program["classical_outputs"] = [0]
        duplicate = packet(20_000_000)
        packets = [exact, short, chain, duplicate, exact]
        stream = self.run_kernel("--verify-request-stream", b"".join(map(framed, packets)))
        self.assertEqual(stream.returncode, 0)
        rows = replies(stream.stdout)
        self.assertEqual([status for status, _ in rows], [0, 1, 0, 1, 0])
        self.assertEqual(rows[0], rows[-1])
        for item, (_, output), error in zip(
                packets, rows, [None, "limit", None, "invalid_ir", None], strict=True):
            projected = verification_projection(output, item)
            if error == "limit":
                self.assertEqual(item, short)
                self.assertEqual(projected, WORK_REPLY)
                continue
            reply = parse_reply(projected, edition="2026",
                                product=self.product, mode="--qirf-native", scope="inspection")
            self.assertEqual(reply.error, error)
            if error is None:
                self.assertEqual((reply.claim, reply.payload), ("accepted", ("12016", "0")))

    def test_mixed_modes_and_rejections_match_independent_replies(self):
        packets = [self.packet(), self.packet(product="99.0.0"), self.packet(mode="--qirf-native+R_infty"),
                   self.packet(budget=0), self.packet(execution=False), self.packet(mode="--qirf-native+R_3")]
        independent = [self.run_kernel("--verify-request", packet) for packet in packets]
        self.assertEqual([row.returncode for row in independent], [0, 1, 0, 1, 0, 0])
        stream = self.run_kernel("--verify-request-stream", b"".join(map(framed, packets)))
        self.assertEqual(stream.returncode, 0)
        emitted = replies(stream.stdout)
        self.assertEqual(emitted, [(row.returncode, row.stdout) for row in independent])
        for packet, (_, answer) in zip(packets, emitted, strict=True):
            verification_projection(answer, packet)
        self.assertEqual(verification_projection(emitted[3][1], packets[3]), WORK_REPLY)

    def test_replies_before_eof_between_fragmented_requests(self):
        packet = self.packet()
        expected = self.run_kernel("--verify-request", packet)
        with subprocess.Popen([str(self.kernel), "--verify-request-stream"], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0) as child:
            try:
                for _ in range(2):
                    request = framed(packet)
                    child.stdin.write(request[:2])
                    child.stdin.write(request[2:])
                    deadline = time.monotonic() + 15
                    header = read_exact(child.stdout, 5, deadline)
                    status, length = struct.unpack("<BI", header)
                    self.assertEqual((status, length), (0, len(expected.stdout)))
                    self.assertEqual(read_exact(child.stdout, length, deadline), expected.stdout)
                child.stdin.close()
                self.assertEqual(child.wait(timeout=15), 0)
                self.assertEqual(child.stdout.read(), b"")
                self.assertEqual(child.stderr.read(), b"")
            finally:
                if child.poll() is None:
                    child.kill()

    def test_refuses_missing_or_oversized_frame_without_a_decision(self):
        packet = self.packet()
        for frame in (b"\x04\x00\x00", struct.pack("<I", 0), struct.pack("<I", (64 << 20) + 145),
                      framed(packet)[:-1]):
            with self.subTest(prefix=frame[:4]):
                stream = self.run_kernel("--verify-request-stream", frame)
                self.assertEqual((stream.returncode, stream.stdout), (2, b""))
        successful = self.run_kernel("--verify-request", packet)
        stream = self.run_kernel("--verify-request-stream", framed(packet) + b"\x10")
        self.assertEqual(stream.returncode, 2)
        self.assertEqual(replies(stream.stdout), [(0, successful.stdout)])

    def test_frame_cap_rejects_additional_input_after_the_last_decision(self):
        packet = b"not a verification request"
        expected = self.run_kernel("--verify-request", packet)
        stream = self.run_kernel("--verify-request-stream", framed(packet) * FRAME_LIMIT)
        self.assertEqual(stream.returncode, 0)
        self.assertEqual(replies(stream.stdout), [(1, expected.stdout)] * FRAME_LIMIT)
        beyond = self.run_kernel("--verify-request-stream", framed(packet) * (FRAME_LIMIT + 1))
        self.assertEqual(beyond.returncode, 2)
        self.assertEqual(beyond.stdout, stream.stdout)

    def test_flat_array_filling_the_largest_packet_is_walked_to_its_last_element(self):
        # QLV3 header 28, QDV1 array header 9, then one byte per null element (#881).
        count = (64 << 20) - 28 - len(self.original) - 9
        elements = bytearray(count)

        def packet(last):
            elements[-1] = last
            view = b"QDV1\x05" + struct.pack("<I", count) + elements
            return verification_request(self.product, "--qirf-native", envelope("2026", self.original, view))

        # A complete walk leaves only the byte comparison to refuse the view.
        # An unknown tag in the last element is refused by the walk itself.
        complete, unknown, small = packet(0), packet(0xFF), self.packet()
        answers = [self.run_kernel("--verify-request", item) for item in (complete, unknown, small)]
        self.assertEqual([row.returncode for row in answers], [1, 1, 0])
        for item, row, code in ((complete, answers[0], b"decoded_view"), (unknown, answers[1], b"format")):
            self.assertEqual(verification_projection(row.stdout, item),
                             b"qleisli.native-result 3\nerror\n" + code + b"\n")
        stream = self.run_kernel("--verify-request-stream", framed(complete) + framed(small))
        self.assertEqual(stream.returncode, 0)
        self.assertEqual(replies(stream.stdout), [(1, answers[0].stdout), (0, answers[2].stdout)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", type=Path, default=ROOT / "lean-kernel/.lake/build/bin/qleisli-kernel")
    args, remaining = parser.parse_known_args()
    NativeRequestStream.kernel = args.kernel.resolve()
    unittest.main(argv=[__file__, *remaining])
