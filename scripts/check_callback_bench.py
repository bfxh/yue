#!/usr/bin/env python3
"""检查 yue-callback-bench JSON 的字段完整性、单调性与宽松上限。"""
from __future__ import annotations
import json
import sys

REQUIRED = (
    "mode", "master_rate", "block", "callbacks", "deadline_us", "compute_ms",
    "p50_us", "p90_us", "p99_us", "max_us", "deadline_misses", "sink",
)
# 宽松上限：只拦截数量级退化或死循环，不追求微基准稳定性。
MAX_COMPUTE_MS = 60_000.0
MAX_DEADLINE_US = 5_000.0


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_callback_bench.py <callback-bench.json>", file=sys.stderr)
        return 2
    data = json.load(open(sys.argv[1], encoding="utf-8"))
    missing = [k for k in REQUIRED if k not in data]
    if missing:
        print(f"missing fields: {missing}", file=sys.stderr)
        return 1
    errors: list[str] = []
    if str(data["mode"]) not in ("polyphase_fir", "zero_order_hold"):
        errors.append(f"unexpected mode: {data['mode']}")
    if int(data["master_rate"]) != 48_000:
        errors.append(f"unexpected master_rate: {data['master_rate']}")
    if int(data["block"]) != 64:
        errors.append(f"unexpected block: {data['block']}")
    if int(data["callbacks"]) != 37_500:
        errors.append(f"unexpected callbacks: {data['callbacks']}")
    deadline = float(data["deadline_us"])
    if not (0.0 < deadline <= MAX_DEADLINE_US):
        errors.append(f"deadline_us out of range: {deadline}")
    compute = float(data["compute_ms"])
    if not (0.0 < compute <= MAX_COMPUTE_MS):
        errors.append(f"compute_ms out of range: {compute}")
    p50, p90, p99, mx = (float(data[k]) for k in ("p50_us", "p90_us", "p99_us", "max_us"))
    if not (0.0 < p50 <= p90 <= p99 <= mx):
        errors.append(f"percentiles not ordered: {p50}, {p90}, {p99}, {mx}")
    misses = int(data["deadline_misses"])
    if not (0 <= misses <= int(data["callbacks"])):
        errors.append(f"deadline_misses out of range: {misses}")
    sink = str(data["sink"])
    if len(sink) != 16 or any(c not in "0123456789abcdef" for c in sink):
        errors.append(f"bad sink: {sink}")
    if errors:
        for e in errors:
            print(f"✗ {e}", file=sys.stderr)
        return 1
    print(f"mode={data['mode']} callbacks={data['callbacks']} deadline_us={deadline:.3f} "
          f"p50={p50:.3f} p90={p90:.3f} p99={p99:.3f} max={mx:.3f} misses={misses} "
          f"compute_ms={compute:.3f}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())