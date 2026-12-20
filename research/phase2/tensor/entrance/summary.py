"""Summarize the one-row false passes and the stretches that force them.

Usage: python3 -I summary.py DIR
DIR holds seed.quad, ctrl1.quad, ctrl2.quad and the matching .fp files.
"""
import sys
from pathlib import Path


def cyclic_triple(u):
    return '111' in (u * 3)[:len(u) + 2]


def fp_summary(path):
    rows = [l.split() for l in path.read_text().splitlines() if l.split()[1] == 'false']
    free = [r for r in rows if not cyclic_triple(r[0])]
    trip = [r for r in rows if cyclic_triple(r[0])]
    key = lambda r: (int(r[2]), r[0])
    mf, mt = max(free, key=key), max(trip, key=key)
    ma = max(rows, key=lambda r: (int(r[8]), r[0]))
    return (f'words {len(rows)}; without 111: {len(free)}, longest false run {mf[2]} '
            f'({mf[0]} from {mf[4]}); with 111: {len(trip)}, longest false run {mt[2]} '
            f'({mt[0]} from {mt[4]}); longest agreement {ma[8]} ({ma[0]})')


def stretches(path):
    q = path.read_bytes()
    n = len(q)
    C = [(x >> 1) & 1 for x in q]
    E = [x & 1 for x in q]
    best = at = cur = 0
    for t in range(n - 2):
        good = E[t] and E[t + 1] and not C[t + 1] and not C[t + 2]
        cur = cur + 1 if good else 0
        if cur > best:
            best, at = cur, t - cur + 1
    white = cur = 0
    for t in range(n):
        cur = cur + 1 if not C[t] else 0
        white = max(white, cur)
    return (f'longest stretch with E(t)=E(t+1)=1 and C(t+1)=C(t+2)=0: {best} ticks '
            f'from {at}; longest white centre run {white}')


def main():
    d = Path(sys.argv[1])
    for name in ('seed', 'ctrl1', 'ctrl2'):
        print(f'== {name}')
        print(fp_summary(d / f'{name}.fp'))
        print(stretches(d / f'{name}.quad'))


if __name__ == '__main__':
    main()
