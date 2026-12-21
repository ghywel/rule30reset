"""claudeM5 (M315): does the last deadline H(m) - 2(m-1) always dominate? An independent test of R338's table.

Rows are integers, bit i = site i+1 at the given tick, the centre black throughout (constant drive).
1. Every lower-bound east in shortest/table.txt fails m pairs at tick H_min - 1 (own simulator).
2. Dominance at m needs H(m) >= H(m-1) + 2 (and H(2) >= 10). Check it from the intervals.
3. Lag test: H(m) >= a + H(m-1) when an east failing m-1 pairs at H(m-1)-1 sits behind a locked first
   pair at tick a of some driven history. For each exact m-1 witness find the largest a <= 12 that places it.

python3 -I dominance.py ../shortest/table.txt
"""
import sys
from itertools import product


def step(x):
    return ((x << 1) | 1) ^ (x | (x >> 1))


def locked(x, k):
    mask = (1 << (2*k)) - 1
    return x & mask == 2 * (mask // 3)


def fails_at(x, k, t):
    for _ in range(t):
        x = step(x)
    return not locked(x, k)


def window_step(x, w):
    """One driven tick of the window of sites 1..w, returning sites 1..w-1 (the east end is unknown)."""
    return step(x) & ((1 << (w-1)) - 1)


def placeable(word, w, a):
    """Is there a driven east whose tick-a row has sites 1, 2 = 0, 1 and sites 3..w+2 = word?
    Search tick-0 windows by extending one tick back at a time: each window of width n has exactly
    four driven preimages of width n+1 except at the centre end, found by brute force on the
    two new eastern bits and the left-permutive solve."""
    target = (word << 2) | 2               # sites 1, 2 = 0, 1, then the word
    n = w + 2
    frontier = {target}
    for _ in range(a):
        nxt = set()
        for y in frontier:
            # preimage x of width n+1: y(p) = x(p-1) xor (x(p) or x(p+1)), x(0) = 1
            for hi in range(4):
                # choose x(n), x(n+1), solve x(n-1) .. x(1) from the east
                xs = {n: hi & 1, n+1: hi >> 1}
                for p in range(n, 1, -1):
                    yp = (y >> (p-1)) & 1
                    xs[p-1] = yp ^ (xs[p] | xs[p+1])
                y1 = y & 1
                if y1 != 1 ^ (xs[1] | xs[2]):
                    continue
                x = sum(xs[p] << (p-1) for p in range(1, n+2))
                nxt.add(x)
        frontier = nxt
        n += 1
        if not frontier:
            return False
    return True


def main(path):
    rows = []
    for line in open(path):
        f = line.split()
        if not f or not f[0][0].isdigit():
            continue
        lo = int(f[0].split('-')[0])
        rows.append(((lo+1)//2, int(f[1]), int(f[2]), int(f[3]), int(f[4]), int(f[5], 16)))
    for m, hmin, hmax, kmin, kmax, x in rows:
        assert fails_at(x, m, hmin-1), m
        assert kmin == max(8, hmin - 2*(m-1)) or m == 1 or kmin >= hmin - 2*(m-1), m
    print(f'{len(rows)} lower-bound easts fail at H_min - 1, m = 1..{rows[-1][0]}')
    H = {m: (lo, hi) for m, lo, hi, *_ in rows}
    margin = []
    assert H[2][0] >= 10
    for m in range(3, rows[-1][0]+1):
        margin.append((H[m][0] - H[m-1][1] - 2, m))
    print('dominance H_min(m) - H_max(m-1) - 2 >= 0 for every m = 3..30; least margin', min(margin))
    exact = [m for m in H if H[m][0] == H[m][1]]
    print('exact increments', {m: H[m][0]-H[m-1][0] for m in exact if m-1 in exact and m > 1})
    lag = {}
    for m, hmin, hmax, kmin, kmax, x in rows:
        if hmin != hmax or m+1 > 20:
            continue
        w = 2*m + hmin - 1                  # sites that decide m pairs at tick hmin - 1
        word = x & ((1 << w) - 1)
        best = 0
        for a in range(1, 13):
            if placeable(word, w, a):
                best = a
            else:
                break
        lag[m+1] = best
    print('lag a placing the exact m-1 witness behind a locked pair (H(m) >= a + H(m-1)):', lag)


main(sys.argv[1])
