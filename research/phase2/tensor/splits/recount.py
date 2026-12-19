"""claudeM5: independent cross-checks for the R284-R286 carrying read and the first-split census.

usage: python3 -I recount.py PREFIX17 PREFIX20 CENSUS16
  PREFIX17   output prefix of `splits 131072 15 ...` (seed columns and skip lookbacks to 2^17)
  PREFIX20   output prefix of `splits 1048576 22 ...`
  CENSUS16   output of `census PREFIX20 65536 24 22`
Checks, with assertions:
  1. the skip table for lookbacks 0-15 on dates r..131071 equals gptM5's ../visible/resolved.txt;
  2. the square (87, 32, 7, 69), the depth-14 set (16337, 57184, 59353, 47412) and the return at 31100/31112;
  3. a Python recount of the census on the first 2^16 ticks equals the C++ census, depths 1-24.
"""
import pathlib, sys

HERE = pathlib.Path(__file__).resolve().parent
p17, p20, c16 = sys.argv[1:4]


def load(prefix, T):
    cols = open(prefix + '.cols').read().split()[:T]
    rho = open(prefix + '.rho', 'rb').read()[:T]
    C = [int(c[0]) for c in cols]
    W = [int(c[1]) for c in cols]
    E = [int(c[2]) for c in cols]
    return C, W, E, [c | e for c, e in zip(C, E)], rho


# 1. the skip table
T = 131072
C, W, E, Y, rho = load(p17, T)
ref = {}
for line in open(HERE.parent / 'visible' / 'resolved.txt'):
    f = line.split()
    if f and f[0].isdigit():
        ref[int(f[0])] = tuple(map(int, f[2:6]))
for r in range(16):
    comp = sum(1 for i in range(r, T) if rho[i] > r)
    best = d = 0
    end = None
    for i in range(r, T):
        if rho[i] <= r:
            d += 1
            if d > best:
                best, end = d, i
        else:
            d = 0
    assert (comp, best, end - best + 1, end) == ref[r], r
print('skip table, lookbacks 0-15: equal to resolved.txt')

# 2. witnesses
jp = lambda t, n: (tuple(C[t - n:t + 1]), tuple(W[t - n:t]))
square = {87: (0, 0), 32: (0, 1), 7: (1, 0), 69: (1, 1)}
assert len({jp(t, 4) for t in square}) == 1 and jp(87, 4) == ((1, 1, 1, 0, 0), (0, 0, 1, 0))
assert all((C[t], W[t], Y[t]) == (0,) + f and C[t + 1] == f[0] ^ f[1] for t, f in square.items())
four = [16337, 57184, 59353, 47412]
assert len({jp(t, 14) for t in four}) == 1
assert [(C[t], W[t], E[t]) for t in four] == [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1)]
a, b = 31100, 31112
assert jp(a, 10) == jp(b, 10) and all(rho[v] <= 10 for v in range(a, b))
assert [(C[a + k], W[a + k], Y[a + k]) == (C[b + k], W[b + k], Y[b + k]) for k in range(3)] == [True, True, False]
assert (C[a + 2], W[a + 2], W[b + 2], Y[a + 2], Y[b + 2], C[a + 3], C[b + 3]) == (1, 0, 1, 1, 1, 1, 0)
print('witnesses: square, depth-14 set and the 31100/31112 return hold (the split at 31102 has a black centre)')

# 3. census recount on 2^16
T = 65536
C, W, E, Y, rho = load(p20, T)
skip = lambda v, lb: rho[v] != 255 and rho[v] <= lb
ref = {int(l.split()[1]): tuple(map(int, l.split()[2:])) for l in open(c16) if l.startswith('census ') and l.split()[1].isdigit()}
for m in range(1, 25):
    last, cnt = {}, [0] * 8
    for x in range(m, T - 1):
        k = (tuple(C[x - m:x + 1]), tuple(W[x - m:x]))
        if k in last:
            x1, x2 = last[k], x
            cnt[0] += 1
            dw, dy = W[x1] != W[x2], Y[x1] != Y[x2]
            if not dw and not dy:
                cnt[1] += 1
            elif dw and not dy:
                if C[x1]:
                    cnt[2] += 1
                else:
                    cnt[3] += 1
                    cnt[6] += skip(x1, m)
            elif dy and not dw:
                cnt[4] += 1
            else:
                cnt[5] += 1
            cnt[7] += dy and (skip(x1, m) or skip(x2, m))
        last[k] = x
    assert tuple(cnt) == ref[m], m
print('census recount, depths 1-24 on 2^16 ticks: equal to the C++ census')
