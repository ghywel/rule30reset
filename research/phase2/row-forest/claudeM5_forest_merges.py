"""Row forest of Rule 30 from one black cell: where neighbouring sweeps merge (development run, M269).

usage: python3 claudeM5_forest_merges.py S        (S = last source age; needs about 2 S^2 bytes)

The sweep from source m starts at age m on the left-edge cell -m and crosses the columns -m, ..., 0. At each
column it keeps its age on a black cell and gains one tick on a white cell (`advance` in Galindo's
`Rule30RowForest`, kit PR #610). Two sweeps that hold the same age after the same column stay together.
For each m this records the first column after which the sweeps of m and m - 1 agree:
  depth = number of columns the sweep of m has crossed by then; (x, t) = that column and the common age.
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

a = np.arange(S + 1, dtype=np.int64)
depth = np.full(S + 1, -1, dtype=np.int64)
mx = np.zeros(S + 1, dtype=np.int64)
mt = np.zeros(S + 1, dtype=np.int64)
for x in range(-S, 1):
    idx = np.arange(-x, S + 1)
    ages = a[idx]
    a[idx] = ages + (cells[ages, x + S] == 0)
    m = np.arange(-x + 1, S + 1)
    eq = (a[m] == a[m - 1]) & (depth[m] < 0)
    depth[m[eq]] = x + m[eq] + 1
    mx[m[eq]] = x
    mt[m[eq]] = a[m[eq]]
assert a.max() < T

print('source ages to %d' % S)
table = [(6, (0, 2, 4, 6, 8, 10, 12, 14)), (29, (7, 15)), (113, (5, 13)), (196, (3, 11)), (706, (9,))]
for d0, cls in table:
    ms = [m for m in range(1, S + 1) if m % 16 in cls and m > d0]
    last = max([m for m in ms if depth[m] != d0], default=0)
    good = [m for m in ms if m > last]
    print('  m = %s mod 16: merges with m - 1 after %3d columns, for every m from %d (%d sources)'
          % ('/'.join(map(str, cls)), d0, good[0], len(good)))
free = [m for m in range(1025, S + 1) if m % 16 == 1]
merged = [m for m in free if depth[m] >= 0]
cnt = Counter(int(depth[m]) for m in merged)
print('  m = 1 mod 16, from 1025: %d sources; %d merge before the centre, at %d distinct depths, the least %d'
      % (len(free), len(merged), len(cnt), min(cnt)))
share = np.array([depth[m] / m for m in merged])
ray = np.array([-mx[m] / mt[m] for m in merged])
print('  share of the way to the centre at the merge: least %.3f, median %.3f' % (share.min(), np.median(share)))
lo = 1025
for hi in (4000, 8000, 11000, 14001, 20001, 30001):
    hi = min(hi, S + 1)
    rr = [-mx[m] / mt[m] for m in merged if lo <= m < hi]
    if rr:
        print('  sources %5d to %5d: %3d merges, westmost at x = -%.4f t, median -%.4f t'
              % (lo, hi - 1, len(rr), max(rr), float(np.median(rr))))
    if hi == S + 1:
        break
    lo = hi
print('  merges with -x/t >= 0.24: %d' % int((ray >= 0.24).sum()))
