"""The bound beside a black column, on the single black cell itself. seed.py TICKS

For every run of at least six black ticks in a column, the pairs white, black to its right are counted at each tick of the
run. A front that is not locked when the run starts may gain at most 2 t + 4 cells in t ticks.
"""
import sys

T = int(sys.argv[1])
O = T + 2
rows, x = [], 1 << O
for _ in range(T + 1):
    rows.append(x)
    x = (x << 1) ^ (x | (x >> 1))


def front(t, c):
    w, k = rows[t] >> (c + 1 + O), 0
    while w & 3 == 2:
        w >>= 2
        k += 2
    return k, w & 1023


runs = locked = 0
excess = {}
for c in range(-(T // 2), T // 2 + 1):
    t = abs(c)
    while t <= T:
        a = t
        while t <= T and rows[t] >> (c + O) & 1:
            t += 1
        if t <= T and t - a >= 6:
            runs += 1
            p, w = front(a, c)
            if w in (0b0011110001, 0b0101110001):
                locked += 1
            else:
                for s in range(1, t - a):
                    e = front(a + s, c)[0] - p - 2 * s
                    excess[e] = excess.get(e, 0) + 1
        t += 1
assert max(excess) <= 4
print('ticks', T, 'black runs of six or more', runs, 'locked at the start', locked)
print('gain minus 2t, how often:', sorted(excess.items(), reverse=True)[:5])
