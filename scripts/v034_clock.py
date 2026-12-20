#!/usr/bin/env python3
"""Compare the runner's UTC clock before acquisition and measure elapsed time locally.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from datetime import timezone
from email.utils import format_datetime, parsedate_to_datetime
import re
import time
import urllib.request

from check_release_ready import require
from v034_companion import encode, pin

SECOND = 1_000_000_000
RULE = dict(format="qleisli.v034-clock", version=1, stage="candidate", clock="system_utc",
            source="https://api.github.com/rate_limit", max_age_seconds=1, max_round_trip_seconds=10,
            max_skew_seconds=5, max_elapsed_drift_seconds=5, redirects=False, credentials=False)
TIME_SOURCE = pin(encode(RULE))


def policy(stage):
    require(stage in ("candidate", "public", "pair", "installed"), "unsupported clock scope")
    return dict(RULE, stage=stage)


def source_id(stage):
    return pin(encode(policy(stage)))


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise ValueError("unexpected clock redirect")


def sample():
    return dict(utc_ns=time.time_ns(), monotonic_ns=time.monotonic_ns())


def interval(first, last):
    for item in (first, last):
        require(type(item) is dict and set(item) == {"utc_ns", "monotonic_ns"}
                and all(type(n) is int and n > 0 for n in item.values()), "invalid clock observation")
    wall = last["utc_ns"] - first["utc_ns"]
    elapsed = last["monotonic_ns"] - first["monotonic_ns"]
    require(min(wall, elapsed) >= 0 and abs(wall - elapsed) <= RULE["max_elapsed_drift_seconds"] * SECOND,
            "clock rollback or excessive elapsed time drift")
    return max(wall, elapsed)


def check_reference(data, stage="candidate"):
    require(type(data) is dict and set(data) == {"start", "end", "date", "age", "source_id"}
            and data["source_id"] == source_id(stage), "unknown clock source")
    require(interval(data["start"], data["end"]) <= RULE["max_round_trip_seconds"] * SECOND,
            "slow clock reference")
    require(type(data["age"]) is int and 0 <= data["age"] <= RULE["max_age_seconds"], "stale clock reference")
    try:
        ref = parsedate_to_datetime(data["date"])
        require(ref.tzinfo == timezone.utc and data["date"] == format_datetime(ref, usegmt=True),
                "expected a canonical UTC date")
        stamp = int(ref.timestamp()) * SECOND
    except (TypeError, OverflowError, AttributeError) as error:
        raise ValueError("invalid clock reference") from error
    skew = RULE["max_skew_seconds"] * SECOND
    require(data["start"]["utc_ns"] - skew <= stamp <= data["end"]["utc_ns"] + skew,
            "runner clock disagrees with UTC reference")


def reference(stage="candidate"):
    expected = source_id(stage)
    request = urllib.request.Request(RULE["source"], headers={
        "User-Agent": "Qleisli-qualification", "Cache-Control": "no-cache", "Pragma": "no-cache"})
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect)
    start = sample()
    with opener.open(request, timeout=RULE["max_round_trip_seconds"]) as response:
        dates = response.headers.get_all("Date", [])
        ages = response.headers.get_all("Age", [])
        require(response.status == 200 and response.url == RULE["source"] and len(dates) == 1
                and (not ages or len(ages) == 1 and re.fullmatch("[0-9]+", ages[0])), "invalid UTC response")
        result = dict(start=start, end=sample(), date=dates[0], age=int(ages[0]) if ages else 0, source_id=expected)
    check_reference(result, stage)
    return result


def check(reference_record, receipt, acquired, finished=None):
    check_reference(reference_record, receipt["stage"])
    require(receipt["clock"] == RULE["clock"] and receipt["time_source_id"] == reference_record["source_id"],
            "clock policy differs from approved acquisition")
    first = reference_record["end"]
    interval(first, acquired)
    at = receipt["acquired_at"]
    require(type(at) is int and first["utc_ns"] // SECOND <= at <= acquired["utc_ns"] // SECOND,
            "acquisition outside observed interval")
    last = acquired if finished is None else finished
    elapsed = interval(first, last)
    interval(acquired, last)
    limit = receipt["max_offline_seconds"] * SECOND
    require(last["utc_ns"] < receipt["expires_at"] * SECOND and last["utc_ns"] - at * SECOND <= limit
            and elapsed <= limit, "expired acquisition or elapsed offline limit")
