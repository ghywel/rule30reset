"""Replay every reported scan witness using Python integer rows and scalar checks."""
import json
import gzip
from pathlib import Path
import sys


WIDTH, TICKS, AGE, X0 = 16385, 4096, 8192, -8192
PAD = AGE + TICKS + 64
NWORDS = (WIDTH + 2 * PAD + 63) // 64
LIMIT = (1 << 64) - 1


def splitmix(seed, index):
    value = (seed + 0x9E3779B97F4A7C15 * (1 + index)) & LIMIT
    value = ((value ^ (value >> 30)) * 0xBF58476D1CE4E5B9) & LIMIT
    value = ((value ^ (value >> 27)) * 0x94D049BB133111EB) & LIMIT
    return value ^ (value >> 31)


def rows(kind, seed):
    if kind == "iid":
        for j in range(TICKS):
            yield [splitmix(0xB14547A44D44ED89, j * NWORDS + k)
                   for k in range(PAD // 64, (PAD + WIDTH + 63) // 64)]
        return
    if kind == "singleton":
        row = 1 << (PAD - X0)
    else:
        row = int.from_bytes(b"".join(splitmix(seed, k).to_bytes(8, "little")
                                      for k in range(NWORDS)), "little")
    low = (1 << WIDTH) - 1
    for t in range(AGE + TICKS):
        if t >= AGE:
            yield ((row >> PAD) & low).to_bytes((WIDTH + 7) // 8, "little")
        row = (row << 1) ^ (row | (row >> 1))


def primitives(pattern):
    return all(pattern != pattern[:d] * (len(pattern) // d)
               for d in range(1, len(pattern)) if len(pattern) % d == 0)


def replay(results):
    kind, = {r["data"] for r in results}
    a = list(rows(kind, 0x524F573330412031))
    b = list(rows("fair", 0x524F573330422032)) if kind == "cross" else a

    def cell(grid, t, x):
        i = x - X0
        if kind == "iid":
            return (grid[t][i // 64] >> (i % 64)) & 1
        return (grid[t][i // 8] >> (i % 8)) & 1

    for r in results:
        s, lag, n = r["age"] - AGE, r["lag"], r["length"]
        x, y = r["x"], r["y"]
        pattern, p = tuple(map(int, r["mask"])), r["period"]
        assert x < y and n >= 27 and len(pattern) == p and primitives(pattern)
        if r["scope"] == "centre":
            assert 0 in (x, y)
        if r["record"] == "gap_band":
            assert r["bin"] <= y - x < 2 * r["bin"]
        u = tuple(cell(a, s + k, x) for k in range(n))
        v = tuple(cell(b, s + k + lag, y) for k in range(n))
        assert all((i ^ j) == pattern[k % p] for k, (i, j) in enumerate(zip(u, v)))
        assert all(sum(i != j for i, j in zip(w, w[1:])) >= 4 for w in (u, v))
        if r["filter"] == "rich":
            assert all(len({w[k:k+4] for k in range(n-3)}) >= 10 for w in (u, v))
        for k in (-1, n):
            if 0 <= s+k < TICKS and 0 <= s+k+lag < TICKS:
                assert cell(a, s+k, x) ^ cell(b, s+k+lag, y) != pattern[k % p]
    print(f"{kind}: all {len(results)} published records replayed")


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        path = Path(filename)
        raw = gzip.decompress(path.read_bytes()).decode() if path.suffix == ".gz" else path.read_text()
        records = [json.loads(line) for line in raw.splitlines()]
        for dataset in sorted({r["data"] for r in records}):
            replay([r for r in records if r["data"] == dataset])
