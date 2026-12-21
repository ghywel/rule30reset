"""Least black prefix for forcing words. See README.md for the proof.

python3 prefix.py 60             # report certified bounds, exact where equal
python3 prefix.py 60 --exact     # resolve remaining gaps for this radius by finite search
python3 prefix.py 60 --table     # list every pair of radii through 60
"""
import argparse
from functools import lru_cache
from partition import EAST, upper, step


def locked(x, k):
    mask = (1 << (2*k)) - 1
    return x & mask == 2 * (mask // 3)


def wait(x, k):
    for t in range(9*k+1):
        if locked(x, k):
            return t
        x = step(x)
    raise AssertionError('nine-tick bound violated')


def counterexample(k, t, bounds):
    """Return an actual east failing by t, or None if every east succeeds.

    A partial tick may forget dependencies between unseen bits. A universal
    success after forgetting them is safe. A failure must be lifted to the
    original eastern word, or we branch on its next bit and retry.
    """
    @lru_cache(maxsize=300000)
    def fail(q, n, x, width):
        if n >= bounds[q]:
            return None
        if width >= 2 and x & 3 == 2:
            z = fail(q-1, n, x >> 2, width-2)
            return None if z is None else (z << 2) | 2
        if n == 0:
            if not locked(x, q):
                return x
            return x | (1 << width) if width < 2*q else None
        if width >= 2:
            w = width - 1 + (x >> (width-1))
            if fail(q, n-1, step(x) & ((1 << w)-1), w) is None:
                return None
            if wait(x, q) > n:
                return x
        # No further bits can matter once the full backwards cone is known.
        if width >= n+2*q:
            return x if wait(x, q) > n else None
        y = fail(q, n, x, width+1)
        return y if y is not None else fail(q, n, x | (1 << width), width+1)

    z = fail(k, t, 0, 0)
    fail.cache_clear()
    if z is not None:
        assert wait(z, k) > t
    return z


def costs(pairs, exact=False, table=False):
    """Return certified intervals, using #774 Refined.builds and the local tree."""
    if not pairs:
        return [(0, 0, 0, 0, 0, 0)]
    bounds = [0] + [min(u, (108*k+61)//13) for k, u in enumerate(upper(pairs), 1)]
    samples = [(0, 0)] + [max((wait(x, k), x) for x in EAST) for k in range(1, pairs+1)]
    if exact:
        # A known lower bound on the final maximum may dominate earlier deadlines.
        floor = max([8]+[samples[k][0]-2*k+2 for k in range(2, pairs+1)])
        for k in range(pairs, 1, -1):
            while bounds[k] > samples[k][0] and (table or bounds[k]-2*k+2 > floor):
                x = counterexample(k, bounds[k]-1, bounds)
                if x is None:
                    bounds[k] -= 1
                else:
                    samples[k] = (bounds[k], x)
                    floor = max(floor, bounds[k]-2*k+2)
    result = []
    lo = hi = 8
    witness = 0b10011
    for k in range(1, pairs+1):
        h, x = samples[k]
        assert h <= bounds[k]
        if k > 1:
            if h-2*k+2 > lo:
                lo, witness = h-2*k+2, x
            hi = max(hi, bounds[k]-2*k+2)
        result.append((k, h, bounds[k], lo, hi, witness))
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('radius', type=int)
    ap.add_argument('--exact', action='store_true', help='close gaps by potentially exponential search')
    ap.add_argument('--table', action='store_true', help='report each pair through this radius')
    a = ap.parse_args()
    if a.radius < 0:
        ap.error('radius must be nonnegative')
    if not __debug__:
        ap.error('run without -O')
    rows = costs((a.radius+1)//2, a.exact, a.table)
    print('radii   H_min H_max   K_min K_max   initial east for lower bound (+1 is low bit)')
    for k, h, u, low, high, x in rows if a.table else rows[-1:]:
        radii = f'{2*k-1}-{2*k}' if k else '0'
        print(f'{radii:7} {h:5} {u:5}   {low:5} {high:5}   {x:#x}')


if __name__ == '__main__':
    main()
