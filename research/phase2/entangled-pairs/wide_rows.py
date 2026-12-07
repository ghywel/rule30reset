"""Make binary row slices for wide_pairs.cpp. All coordinates are physical."""
import argparse
import random
from pathlib import Path


def rows(kind, radius, ticks, seed):
    width = 2 * radius + 1
    mask = (1 << width) - 1
    rng = random.Random(seed)
    if kind == "singleton":
        row = 1
        for _ in range(radius):
            row = (row << 2) ^ ((row << 1) | row)
        for dt in range(ticks):
            yield (row >> dt) & mask
            row = (row << 2) ^ ((row << 1) | row)
    elif kind == "fair":
        row = rng.getrandbits(width + 2 * ticks)
        for _ in range(ticks):
            yield (row >> ticks) & mask
            row = (row << 1) ^ (row | (row >> 1))
    else:
        for _ in range(ticks):
            yield rng.getrandbits(width)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    ap.add_argument("kind", choices=["singleton", "fair", "iid"])
    ap.add_argument("--radius", type=int, default=131072)
    ap.add_argument("--ticks", type=int, default=384)
    ap.add_argument("--seed", type=int, default=20261207)
    args = ap.parse_args()
    with args.output.open("wb") as f:
        for row in rows(args.kind, args.radius, args.ticks, args.seed):
            f.write(row.to_bytes((2 * args.radius + 8) // 8, "little"))
