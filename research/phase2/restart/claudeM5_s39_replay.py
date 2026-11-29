"""claudeM5, S39 carrying read: an independent replay, written apart from doublet_tables.py and replay_doublets.py.

1. Exclusions. For each of the six forbidden-colour words (bit 0 west; '?' a free evolved cell), build the strip graph
   with both exterior cells free, drop the steps where a constrained site repeats its banned colour, and require every
   nontrivial strongly connected component to carry SOME adjacent pair, anywhere in the strip, that is constant on
   each cyclic class (so that pair is eventually periodic on every path, which Jen's theorem forbids). This is weaker
   than the Lean certificate's demand (the western pair), so agreement is a real check of the exclusion, not a copy.
2. Cover. Every 6-site assignment of banned colours contains one of the six words at some offset inside the band;
   of the 32 five-site assignments only 01001 escapes.
3. Control. 01001 with e extra evolved cells, split west/east in every way with e = 8, keeps a component with no
   rigid adjacent pair.
4. Deadlines. Direct evolution of the single seed and of random rows with a leftmost black cell: the first window
   [T, E] in which one band site starts both repeats, and the first in which one site starts all four words, against
   the Lean bounds (tightDeadline and the four-word deadline of SixColumnWords).
Usage: python3 -I claudeM5_s39_replay.py
"""
import random, sys
from math import gcd

sys.setrecursionlimit(1 << 20)
WORDS = ("101", "111", "000?", "0011", "1100", "0010??")

def succ_rows(W, r):
    out = []
    for a in (0, 1):
        for z in (0, 1):
            d = 0
            for i in range(W):
                left = a if i == 0 else (r >> (i - 1)) & 1
                self_ = (r >> i) & 1
                right = z if i == W - 1 else (r >> (i + 1)) & 1
                if left ^ (self_ | right): d |= 1 << i
            out.append(d)
    return out

def rigid_graph(W, banned):
    """banned: dict site -> banned repeat colour. True if every nontrivial SCC has a rigid adjacent pair."""
    N = 1 << W
    succ = []
    for r in range(N):
        keep = []
        for s in succ_rows(W, r):
            if any(((r >> j) & 1) == c and ((s >> j) & 1) == c for j, c in banned.items()): continue
            keep.append(s)
        succ.append(sorted(set(keep)))
    idx, low, on, st, comps, n = {}, {}, set(), [], [], [0]
    def go(v):
        idx[v] = low[v] = n[0]; n[0] += 1; st.append(v); on.add(v)
        for x in succ[v]:
            if x not in idx: go(x); low[v] = min(low[v], low[x])
            elif x in on: low[v] = min(low[v], idx[x])
        if low[v] == idx[v]:
            c = []
            while True:
                y = st.pop(); on.discard(y); c.append(y)
                if y == v: break
            comps.append(c)
    for v in range(N):
        if v not in idx: go(v)
    bad = []
    for c in comps:
        cs = set(c)
        if len(c) == 1 and c[0] not in succ[c[0]]: continue
        lev = {c[0]: 0}; q = [c[0]]; g = 0
        for v in q:
            for x in succ[v]:
                if x not in cs: continue
                if x not in lev: lev[x] = lev[v] + 1; q.append(x)
                else: g = gcd(g, abs(lev[v] + 1 - lev[x]))
        ok = False
        for j in range(W - 1):
            cls = {}
            if all(cls.setdefault(lev[v] % g, (v >> j) & 3) == (v >> j) & 3 for v in c): ok = True; break
        if not ok: bad.append(len(c))
    return bad

def word_bans(word, offset=0):
    return {offset + j: int(ch) for j, ch in enumerate(word) if ch in '01'}

print('1. exclusions (any rigid adjacent pair, any period):')
for w in WORDS:
    bad = rigid_graph(len(w), word_bans(w))
    print(f'   {w}: {"excluded" if not bad else "NOT excluded " + str(bad)}')

def covered(width, mask):
    for w in WORDS:
        core = w.rstrip('?')
        for k in range(width - len(core) + 1):
            if all(((mask >> (k + j)) & 1) == int(ch) for j, ch in enumerate(core)): return True
    return False
six = [m for m in range(64) if not covered(6, m)]
five = [m for m in range(32) if not covered(5, m)]
print(f'2. six-site assignments not covered: {six}; five-site: {[format(m, "05b")[::-1] for m in five]} (west first)')

print('3. control 01001 with 8 evolved cells (west, east): components without a rigid pair')
ctl = '01001'
for west in range(9):
    east = 8 - west
    bad = rigid_graph(5 + 8, {west + j: int(ch) for j, ch in enumerate(ctl)})
    print(f'   ({west},{east}): {bad}')

# 4. deadlines by direct evolution; a row is an int, bit k = site lo + k... use an offset frame
def tight(i, T): return 2 * max(T + 5, abs(i) + 3) + abs(i) + 3 + 18
def white_end(i, T): return 2 * max(max(T, 1), max(1 - i, 0)) + max(i + 5, 0)
def four_deadline(i, T): return white_end(i, tight(i, white_end(i, T)))

def evolve(bits, lo, steps):
    """bits: dict site -> 1 for the finite black set; returns list of rows as (int, base) with base the site of bit 0."""
    base = lo - steps - 2
    row = 0
    for s in bits: row |= 1 << (s - base)
    rows = [row]
    for _ in range(steps):
        row = (row << 1) ^ (row | (row >> 1))   # bit k: left (k-1) xor (self or right (k+1)); bit k-1 is west
        rows.append(row)
    return rows, base

def cellf(rows, base):
    return lambda t, s: (rows[t] >> (s - base)) & 1 if s >= base else 0

def check_band(cell, i, T, horizon):
    rep = {}
    best_rep = None; best_all = None
    for E in range(T, horizon):
        for j in range(6):
            s = i + j
            a, b = cell(E, s), cell(E + 1, s)
            rep.setdefault(j, set()).add((a, b))
        if best_rep is None and any({(0, 0), (1, 1)} <= rep[j] for j in rep): best_rep = E
        if any(len(rep[j]) == 4 for j in rep): best_all = E + 1; break
    return best_rep, best_all

worst = []
print('4. deadlines on the single seed, band at the initial left edge (site 0):')
Tmax = 400
rows, base = evolve({0: 1}, 0, 8 * Tmax + 100)
cell = cellf(rows, base)
mr = ma = 0
for T in range(0, Tmax + 1):
    r, a = check_band(cell, 0, T, 8 * T + 100)
    assert r is not None and r <= 2 * T + 30, (T, r)
    if T >= 1: assert a is not None and a <= four_deadline(0, T) and four_deadline(0, T) == 8 * T + 87, (T, a)
    mr = max(mr, r - T); ma = max(ma, (a or T) - T)
print(f'   T = 0..{Tmax}: both repeats start by T + {mr} (bound 2T + 30); all four finish by T + {ma} (bound 8T + 87)')

random.seed(39)
print('   random rows with a leftmost black, bands at displacements -12..+12 from it:')
cases = 0; mr = ma = 0
for trial in range(60):
    lo = random.randint(-20, 20)
    width = random.randint(1, 40)
    bits = {lo: 1}
    for k in range(1, width):
        if random.random() < 0.5: bits[lo + k] = 1
    T = random.randint(0, 120)
    d = random.randint(-12, 12)
    i = lo + d
    H = four_deadline(d, T) + 5
    rows, base = evolve(bits, lo, H + 2)
    cell = cellf(rows, base)
    r, a = check_band(cell, i, T, H)
    assert r is not None and r < tight(d, T), ('repeat', trial, d, T, r, tight(d, T))
    assert a is not None and a <= four_deadline(d, T), ('four', trial, d, T, a, four_deadline(d, T))
    cases += 1; mr = max(mr, r - T); ma = max(ma, a - T)
print(f'   {cases} cases: both repeats by T + {mr}, all four by T + {ma}, every one inside the Lean bound')
print('ALL CHECKS PASSED')
