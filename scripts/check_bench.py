#!/usr/bin/env python3
"""检查 yue-bench JSON 输出完整性、以及宽松的 CI 回归上限。"""
from __future__ import annotations
import json
import sys

EXPECTED = {
    "graph_block_256x64", "fir_resample_48k", "fft_convolve_4096x512",
    "mix8_4096", "sha256_4mib", "rle_200k", "voice_active_ids_4096",
}
# 宽松上限（毫秒）：只拦截数量级退化或死循环，不追求微基准稳定性。
CEILINGS_MS = {
    "graph_block_256x64": 2000.0,
    "fir_resample_48k": 2000.0,
    "fft_convolve_4096x512": 2000.0,
    "mix8_4096": 2000.0,
    "sha256_4mib": 2000.0,
    "rle_200k": 2000.0,
    "voice_active_ids_4096": 2000.0,
}

def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_bench.py <bench.json>", file=sys.stderr)
        return 2
    data = json.load(open(sys.argv[1], encoding="utf-8"))
    missing = EXPECTED - set(data)
    if missing:
        print(f"missing metrics: {sorted(missing)}", file=sys.stderr)
        return 1
    bad = []
    for name in sorted(EXPECTED):
        ms = float(data[name]["ms"])
        if ms <= 0 or ms > CEILINGS_MS[name]:
            bad.append((name, ms))
    if bad:
        print(f"benchmark out of range: {bad}", file=sys.stderr)
        return 1
    for name in sorted(EXPECTED):
        print(f"{name}: {data[name]['ms']:.3f} ms")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
