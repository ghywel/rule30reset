#!/usr/bin/env python3
"""claudeCloud_toy_verify.py

Exhaustive checks behind the toy theorems of the toy-model hunt.

A. Mirror rules, three colours (S3: f = a_c*(l+r) + k_c mod 3, k_0 = 0; 72 rules).
   For every rule: the local facts the proof uses, and for n = 1..NS3 the claim that the map from
   mirror-symmetric rows of radius n to the first n+1 centre cells is one-to-one and onto.
B. Mirror rules, five colours (Q5: f = l*r for a commutative Latin square with 0*0 = 0; 144 rules),
   centre read at even ticks: the same claim for n = 1..NQ5.
C. Rule 30 on the half-line west of a white wall, wall at distance d east of site 0, d = 0..DMAX:
   for every nonzero start on sites -2..d, no column from -2 to d is eventually periodic in the run
   (period up to N/8 with a transient up to N/2, the census's test).
D. The same walled system from the single black cell: the first tick at which its centre column
   differs from the centre column of Rule 30 on the whole line.

usage: toy_verify.py [A|B|C|D ...]      (no argument: all four)
"""
import sys, itertools, json

def evper(s):
    n = len(s)
    for lam in range(1, n // 8 + 1):
        t = n - lam - 1
        while t >= 0 and s[t] == s[t + lam]:
            t -= 1
        if t + 1 <= n // 2:
            return lam, t + 1
    return 0, -1

def s3_rules():
    for a0 in (1, 2):
        for a1 in (1, 2):
            for a2 in (1, 2):
                for k1 in range(3):
                    for k2 in range(3):
                        a, k = (a0, a1, a2), (0, k1, k2)
                        yield '%d%d%d%d%d' % (a0, a1, a2, k1, k2), (lambda l, c, r, a=a, k=k: (a[c] * (l + r) + k[c]) % 3)

def q5_squares():
    pos = [(a, b) for a in range(5) for b in range(a, 5)]
    L = [[-1] * 5 for _ in range(5)]
    out = []
    def rec(d):
        if d == len(pos):
            out.append([row[:] for row in L]); return
        a, b = pos[d]
        for v in range(5):
            if d == 0 and v != 0: break
            if any(L[a][j] == v or L[j][b] == v or L[b][j] == v or L[j][a] == v for j in range(5)): continue
            L[a][b] = L[b][a] = v
            rec(d + 1)
            L[a][b] = L[b][a] = -1
    rec(0)
    return out

def centre_trace(f, K, half, n, step=1):
    """half = (x0, x1, ..., xm): a mirror-symmetric row; returns the centre cell at ticks 0, step, ..., n*step."""
    m = len(half) - 1
    W = m + n * step + 2
    row = [0] * (2 * W + 1)
    for i, v in enumerate(half):
        row[W + i] = v; row[W - i] = v
    out = [row[W]]
    for t in range(1, n * step + 1):
        new = [0] * (2 * W + 1)
        for i in range(1, 2 * W):
            new[i] = f(row[i - 1], row[i], row[i + 1])
        row = new
        if t % step == 0: out.append(row[W])
    return tuple(out)

def part_A(NS3=6):
    res = {'rules': 0, 'local_ok': 0, 'bijective': {}}
    for n in range(1, NS3 + 1): res['bijective'][n] = 0
    for code, f in s3_rules():
        res['rules'] += 1
        ok = f(0, 0, 0) == 0
        for c in range(3):
            for x in range(3):
                ok &= sorted(f(l, c, x) for l in range(3)) == [0, 1, 2]      # permutes its west input
                ok &= sorted(f(x, c, r) for r in range(3)) == [0, 1, 2]      # permutes its east input
                for y in range(3): ok &= f(x, c, y) == f(y, c, x)            # mirror-symmetric
            ok &= sorted(f(a, c, a) for a in range(3)) == [0, 1, 2]          # equal wings: one-to-one
        res['local_ok'] += bool(ok)
        for n in range(1, NS3 + 1):
            seen = set(centre_trace(f, 3, half, n) for half in itertools.product(range(3), repeat=n + 1))
            if len(seen) == 3 ** (n + 1): res['bijective'][n] += 1
    return res

def part_B(NQ5=4):
    sq = q5_squares()
    res = {'rules': len(sq), 'local_ok': 0, 'bijective': {}}
    for n in range(1, NQ5 + 1): res['bijective'][n] = 0
    for L in sq:
        f = lambda l, c, r, L=L: L[l][r]
        ok = L[0][0] == 0 and all(sorted(L[a]) == list(range(5)) for a in range(5))
        ok &= all(L[a][b] == L[b][a] for a in range(5) for b in range(5))
        ok &= sorted(L[a][a] for a in range(5)) == list(range(5))
        res['local_ok'] += bool(ok)
        for n in range(1, NQ5 + 1):
            seen = set()
            for vals in itertools.product(range(5), repeat=n + 1):
                half = [0] * (2 * n + 1)
                for i, v in enumerate(vals): half[2 * i] = v          # the lattice of even sites
                seen.add(centre_trace(f, 5, half, n, step=2))
            if len(seen) == 5 ** (n + 1): res['bijective'][n] += 1
    return res

def walled_rows(seed_bits, d, T):
    """Rule 30 on sites <= d, white beyond.  Bit b of the integer is site d - b.  Yields rows 0..T-1."""
    x = seed_bits
    for t in range(T):
        yield x
        x = (x >> 1) ^ (x | (x << 1))

def part_C(DMAX=5, T=1024):
    res = {}
    for d in range(DMAX + 1):
        sites = list(range(-2, d + 1))
        starts = bad = 0; worst = None
        for m in range(1, 1 << len(sites)):
            seed = 0
            for j, i in enumerate(sites):
                if m >> j & 1: seed |= 1 << (d - i)
            cols = {i: [] for i in sites}
            for x in walled_rows(seed, d, T):
                for i in sites: cols[i].append(x >> (d - i) & 1)
            starts += 1
            for i in sites:
                lam, mu = evper(cols[i])
                if lam: bad += 1; worst = (m, i, lam, mu)
        res[d] = {'starts': starts, 'columns_each': len(sites), 'periodic_found': bad, 'example': worst}
    return res

def part_D(ds=(8, 16, 32, 64, 128, 256, 512, 1024), mult=12):
    res = {}
    for d in ds:
        T = mult * d + 64
        OFF = T + 4
        free = 1 << OFF                       # bit b is site OFF - b: the east edge never reaches bit 0
        wall = 1 << d
        first = None
        for t in range(T):
            cf = free >> OFF & 1; cw = wall >> d & 1
            if cf != cw: first = t; break
            free = (free >> 1) ^ (free | (free << 1))
            wall = (wall >> 1) ^ (wall | (wall << 1))
        res[d] = {'first_difference': first, 'ratio': None if first is None else round(first / d, 3), 'ticks_run': T}
    return res

if __name__ == '__main__':
    parts = sys.argv[1:] or ['A', 'B', 'C', 'D']
    out = {}
    if 'A' in parts: out['A_mirror_three_colours'] = part_A()
    if 'B' in parts: out['B_mirror_five_colours'] = part_B()
    if 'C' in parts: out['C_rule30_walled'] = part_C()
    if 'D' in parts: out['D_wall_return'] = part_D()
    print(json.dumps(out, indent=1))
