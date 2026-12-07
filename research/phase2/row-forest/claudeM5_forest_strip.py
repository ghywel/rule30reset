"""Row forest of Rule 30 from one black cell: the strip between the free pair of sweeps (development run, M269).

usage: python3 claudeM5_forest_strip.py S        (S = last source age; needs about 2 S^2 bytes)

Sweeps are as in claudeM5_forest_merges.py (`advance` in Galindo's `Rule30RowForest`, kit PR #610). For each
source s = 1 mod 16 from 1025 this follows the sweeps of s - 1 and s column by column. The strip's height at a
column is the difference of their ages after that column: the number of ticks there that root s carries.
It prints
  - the west-end rule: no sweep stands on a white cell whose western neighbour is white;
  - the least period of each sampled wheel (diagonal x + t = w) over the last 1,200 ticks held, by first
    appearance;
  - the strip's height at depth 706, and its range by the ray -x/t of the reading;
  - whether the readings west of x = -0.26 t give one height at each depth, and how many closures lie at those
    depths.
"""
import sys
from collections import Counter
import numpy as np

S = int(sys.argv[1])
T = 2 * S + 4
W = S + 1
cells = np.zeros((T, W), dtype=np.uint8)
off = T + 2
row = 1 << off
full = (1 << (2 * off + 1)) - 1
for t in range(T):
    seg = (row >> (off - S)) & ((1 << W) - 1)
    b = np.frombuffer(seg.to_bytes((W + 7) // 8, 'little'), dtype=np.uint8)
    cells[t] = np.unpackbits(b, bitorder='little')[:W]
    row = ((row << 1) ^ (row | (row >> 1))) & full
assert cells[0, S] == 1 and cells[1, S - 1] == 1 and cells[2, S] == 0
print(f'source ages to {S}')

# wheel w at tick t is the cell (t, w - t)
period = {}
for w in list(range(2000)) + list(range(2000, T, 97)):
    ts = np.arange(w, min(T, w + S + 1))[-1200:]
    if len(ts) < 600:
        continue
    seq = cells[ts, w - ts + S]
    period[w] = next((p for p in (1, 2, 4, 8, 16, 32, 64) if np.array_equal(seq[p:], seq[:-p])), None)
best = 0
for w in sorted(period):
    if period[w] is None:
        print(f'  wheels from {w}: no period to 64 (not settled in the ticks held)')
        break
    if period[w] > best:
        best = period[w]
        print(f'  first wheel of least period {best:2d}: {w}')
print(f'  largest period among the settled wheels sampled: {best}')

a = np.arange(S + 1, dtype=np.int64)
srcs = [int(s) for s in range(1025, S + 1, 16)]
rays = [(1.0, 0.6), (0.6, 0.4), (0.4, 0.3), (0.3, 0.26), (0.26, 0.24), (0.24, 0.2), (0.2, 0.1), (0.1, 0.0)]
seen = [Counter() for _ in rays]
at706 = Counter()
lo_h = np.full(S + 2, 10**9)                # least and greatest height at each depth, west of x = -0.26 t
hi_h = np.full(S + 2, -1)
closed = {}                                 # source -> depth at which its strip first closes
bad = 0
for x in range(-S, 1):
    idx = np.arange(-x, S + 1)
    ages = a[idx]
    white = cells[ages, x + S] == 0
    if x > -S:
        inside = (x - 1) >= -ages
        bad += int(np.sum(white & inside & (cells[ages, x - 1 + S] == 0)))
    a[idx] = ages + white
    for s in srcs:
        depth = x + s + 1                       # columns the sweep of s has crossed
        if depth < 706:
            continue
        h = int(a[s] - a[s - 1])
        if depth == 706:
            at706[h] += 1
        r = -x / int(a[s - 1])
        if r >= 0.26:
            lo_h[depth] = min(lo_h[depth], h)
            hi_h[depth] = max(hi_h[depth], h)
        if h == 0 and s not in closed:
            closed[s] = depth
        for k, (hi, lo) in enumerate(rays):
            if lo <= r < hi:
                seen[k][h] += 1
print(f'  sweeps on a white cell whose western neighbour is white: {bad}')
print(f'  strip height after 706 columns: {dict(at706)} ({len(srcs)} cohorts)')
for (hi, lo), c in zip(rays, seen):
    n = sum(c.values())
    print(f'  ray {lo:.2f} <= -x/t < {hi:.2f}: {n:8d} readings, height {min(c):3d} to {max(c):3d}, closed in {c[0]}')
deep = int(np.nonzero(hi_h >= 0)[0].max())
one = bool(np.all(lo_h[706:deep + 1] == hi_h[706:deep + 1]))
print(f'  west of x = -0.26 t, depths 706 to {deep}: one height at each depth: {one}; '
      f'range {int(lo_h[706:deep + 1].min())} to {int(hi_h[706:deep + 1].max())}')
print(f'  strips that close: {len(closed)}; at depths to {deep}: {sum(1 for d in closed.values() if d <= deep)}')
