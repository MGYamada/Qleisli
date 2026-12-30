"""One anonymous GET and a bounded public Latest visibility check. No release writes.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from dataclasses import dataclass
from email.utils import format_datetime, parsedate_to_datetime
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time
from urllib.parse import urlsplit

from check_release_ready import require
from verify_v032_acquisition import digest
from verify_v033_acquisition import natural, pin

REPOS = ("Qleisli", "qlirgo")
ORIGINS = ("github.com", "api.github.com", "static.crates.io", "crates.io")


@dataclass(frozen=True)
class Response:
    code: int
    status: int | None
    body: bytes = b""
    date: str | None = None
    retry_after: str | None = None
    tag: str | None = None


def http_date(value):
    if not value or len(value) > 64:
        return None
    try:
        parsed = parsedate_to_datetime(value)
        canonical = format_datetime(parsed, usegmt=True)
        return canonical if canonical == value else None
    except (TypeError, ValueError, OverflowError):
        return None


def get(url, limit, timeout):
    """One curl invocation. Never expose curl output, redirects or signed URLs."""
    uri = urlsplit(url)
    require(uri.scheme == "https" and uri.netloc in ORIGINS and not uri.query and not uri.fragment
            and not any(c.isspace() or ord(c) < 32 for c in url)
            and natural(limit) and limit <= 512 << 20 and 0.01 <= timeout <= 30, "invalid public read")
    with tempfile.TemporaryDirectory() as tmp:
        body, head = Path(tmp) / "body", Path(tmp) / "headers"
        cmd = ["/usr/bin/curl", "--disable", "--no-netrc", "--silent", "--fail", "--location",
               "--max-redirs", "5", "--proto", "=https", "--proto-redir", "=https", "--globoff",
               "--max-time", f"{timeout:.3f}", "--max-filesize", str(limit), "--output", str(body),
               "--dump-header", str(head), "--write-out", "%{http_code}\n%{url_effective}", url]
        try:
            result = subprocess.run(cmd, capture_output=True, env={"LC_ALL": "C"}, timeout=timeout)
        except subprocess.TimeoutExpired:
            return Response(28, None)
        code, _, landing = result.stdout.partition(b"\n")
        status = int(code) if re.fullmatch(rb"[1-5][0-9]{2}", code) else None
        headers = {}
        if head.exists():
            require(head.stat().st_size <= 256 << 10, "headers too large")
            for line in head.read_bytes().splitlines():
                if line.startswith(b"HTTP/"):
                    headers.clear()
                    continue
                name, colon, value = line.partition(b":")
                if colon and name.lower() in (b"retry-after", b"date"):
                    require(name.lower() not in headers, "duplicate timing header")
                    headers[name.lower()] = value.strip().decode("latin-1")
        match = re.fullmatch(rb"https://github\.com/MGYamada/(Qleisli|qlirgo)/releases/tag/(v[0-9.]+)", landing)
        tag = match[2].decode() if match and uri.path == "/MGYamada/" + match[1].decode() + "/releases/latest" else None
        data = b""
        if result.returncode == 0 and status == 200:
            require(body.is_file() and 0 < body.stat().st_size <= limit, "empty or oversized read")
            data = body.read_bytes()
        return Response(result.returncode, status, data, http_date(headers.get(b"date")),
                        headers.get(b"retry-after"), tag)


def latest(repo, name, expected, events, *, read=get, clock=time.monotonic, wait=time.sleep,
           attempts=3, seconds=30):
    """Only a stale *known* Latest alias is polled. An unexpected asset is terminal."""
    require(repo in REPOS and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,180}", name)
            and natural(attempts) and attempts <= 3 and natural(seconds) and seconds <= 30, "invalid probe")
    pin(expected)
    start = clock()
    end = start + seconds
    base = f"https://github.com/MGYamada/{repo}/releases/"

    def probe(kind, path, limit, attempt):
        remaining = end - clock()
        require(remaining >= 0.01, "poll budget exhausted")
        reply = read(base + path, limit, remaining)
        now = clock()
        events.append(dict(endpoint=kind, attempt=attempt, elapsed_ms=int((now - start) * 1000),
                           curl_exit=reply.code, http_status=reply.status, date=http_date(reply.date),
                           sha256=digest(reply.body) if reply.body else None))
        require(start <= now < end and reply.code == 0 and reply.status == 200 and reply.body
                and events[-1]["date"], "public response unavailable, expired or undated")
        return reply

    for attempt in range(1, attempts + 1):
        answer = probe("latest", "latest", 8 << 20, attempt)
        if answer.tag == "v0.3.6":
            break
        require(answer.tag == "v0.3.5" and attempt < attempts and clock() + 2 < end,
                "Latest stale or unrecognized")
        wait(2)
    for kind, path in [("versioned", "download/v0.3.6/"), ("latest_asset", "latest/download/")]:
        response = probe(kind, path + name, 512 << 20, 1)
        require(digest(response.body) == expected, "public asset differs from the reviewed bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", choices=REPOS)
    parser.add_argument("name")
    parser.add_argument("digest")
    args = parser.parse_args()
    log = []
    try:
        latest(args.repo, args.name, args.digest, log)
    finally:
        print(json.dumps(log, sort_keys=True))
