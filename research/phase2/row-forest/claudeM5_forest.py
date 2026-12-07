"""Row forest of Rule 30 from one black cell: clearance times at the centre (development run, M269).

usage: python3 claudeM5_forest.py S        (S = last source age; needs about 2 S^2 bytes)

Definitions as in Galindo's `Rule30RowForest` (kit PR #610):
  advance z t = t if cell t z is black, t + 1 if it is white;
  clearance(m) = the age reached by starting at age m on the left-edge cell -m and applying `advance` at the
  columns -m, ..., 0 in turn.
Root m carries the centre ticks t with clearance(m-1) <= t < clearance(m).
"""
import sys
from collections import Counter
import numpy as np

S = int(sys.argv[1])
T = 2 * S + 4
W = S + 1                                   # sites -S .. 0; column index = site + S
cells = np.zeros((T, W), dtype=np.uint8)
off = T + 2                                 # bit i of the row integer is site i - off
row = 1 << off
full = (1 << (2 * off + 1)) - 1
for t in range(T):
    seg = (row >> (off - S)) & ((1 << W) - 1)
    b = np.frombuffer(seg.to_bytes((W + 7) // 8, 'little'), dtype=np.uint8)
    cells[t] = np.unpackbits(b, bitorder='little')[:W]
    row = ((row << 1) ^ (row | (row >> 1))) & full      # new(x) = cell(x-1) XOR (cell(x) OR cell(x+1))
assert cells[0, S] == 1 and cells[1, S - 1] == 1 and cells[1, S] == 1 and cells[2, S] == 0

a = np.arange(S + 1, dtype=np.int64)        # a[m] = current age of the sweep from source m
for x in range(-S, 1):
    idx = np.arange(-x, S + 1)              # sources that have started
    ages = a[idx]
    a[idx] = ages + (cells[ages, x + S] == 0)
assert a.max() < T and bool((np.diff(a) >= 0).all())

d = np.diff(a)                              # d[m-1] = number of centre ticks carried by root m
roots = np.arange(1, S + 1)
carriers = roots[d > 0]
print('source ages to %d; clearance(%d) = %d; ratio %.4f' % (S, S, a[S], a[S] / S))
cohorts = [s for s in range(1025, S - 15) if s % 16 == 1]
bad = [s for s in cohorts if a[s + 15] != a[s]]
print('cohorts s = 1 mod 16 from 1025: %d; with clearance(s+15) != clearance(s): %d' % (len(cohorts), len(bad)))
late = carriers[carriers >= 1025]
print('carriers from 1025: %d; all = 1 mod 16: %s' % (len(late), bool((late % 16 == 1).all())))
for M in (32, 64, 128, 256):
    c = Counter((late % M).tolist())
    v = sorted(c.values())
    print('  modulus %3d: %2d of %2d classes present, counts %d to %d' % (M, len(c), M // 16, v[0], v[-1]))
lo = 1025
for hi in (2000, 4000, 8000, 16000, 32000):
    hi = min(hi, S + 1)
    sel = carriers[(carriers >= lo) & (carriers < hi)]
    if len(sel):
        print('  sources %5d to %5d: %3d carriers, %.3f per sixteen, mean packet %.1f ticks, longest %d'
              % (lo, hi - 1, len(sel), len(sel) * 16 / (hi - lo), d[sel - 1].mean(), d[sel - 1].max()))
    if hi == S + 1:
        break
    lo = hi
