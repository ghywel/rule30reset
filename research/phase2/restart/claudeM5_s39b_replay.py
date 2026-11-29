"""claudeM5, S39 revision read: independent replays of PairCore's interior set and FourColumnForks' game.

(a) PairCore. In the 17-cell strip under the bans of 01001 (sites 0..4, bit 0 west; a 1 bans a black repeat, a 0 a
    white one), with both exterior inputs free, the rows that some admitted path visits with at least 32 admitted steps
    before and after. Computed from forward and backward path depths, not by the source's layered trimming. They should
    lie in the source's rows17 (29 rows), and inside them the western pair should keep one clock of period 5 or 9.
(b) FourColumnForks. In the 13-cell strip under the bans 1001 on sites 0..3, with the western input chosen and the
    eastern input adversarial: the greatest set W of rows from which, for either eastern input, some western choice keeps
    the bans and stays in W; then the least number of ticks to a row where, for either eastern input, both western
    choices are safe and stay in W (a free choice), restricted to the rows that can force such choices again and again.
    The source reports 2,019 rows, a largest rank of 28, and every row whose western five bits read 01110 inside.
Usage: python3 -I claudeM5_s39b_replay.py
"""

def step(W, a, z, r):
    left = ((r << 1) | a) & ((1 << W) - 1)
    right = (r >> 1) | (z << (W - 1))
    return left ^ (r | right)

def safe(r, s, mask, k):
    return all(not (((r >> j) & 1) == ((mask >> j) & 1) and ((s >> j) & 1) == ((mask >> j) & 1)) for j in range(k))

# (a)
W = 17; N = 1 << W
succ = [[s for s in {step(W, a, z, r) for a in (0, 1) for z in (0, 1)} if safe(r, s, 18, 5)] for r in range(N)]
pred = [[] for _ in range(N)]
for r in range(N):
    for s in succ[r]: pred[s].append(r)
def depth(nbrs):
    d = [0] * N
    for _ in range(32):
        d = [min(32, 1 + max((d[s] for s in nbrs[r]), default=-1)) for r in range(N)]
    return d
fwd, back = depth(succ), depth(pred)
interior = sorted(r for r in range(N) if fwd[r] >= 32 and back[r] >= 32)
rows17 = [3885, 4581, 14908, 16892, 19271, 23100, 23269, 31080, 31557, 35181, 36653, 51773, 52039, 53733, 57125,
          57863, 63848, 79624, 80444, 82428, 90631, 100717, 102189, 117309, 117575, 119197, 119269, 122661, 129384]
print(f'(a) rows with 32 admitted steps on each side: {len(interior)}; equal to the source rows17: {interior == rows17}')
inside = set(interior)
# clock: follow the western pair (bits 0, 1) along the interior graph; every cycle through a row has length 5 or 9
edges = {r: [s for s in succ[r] if s in inside] for r in interior}
from math import gcd
seen, comps = set(), []
for r in interior:
    if r in seen: continue
    comp, stack = set(), [r]
    while stack:
        v = stack.pop()
        if v in comp: continue
        comp.add(v); stack += edges[v] + [u for u in interior if v in edges[u]]
    seen |= comp; comps.append(comp)
for comp in comps:
    start = min(comp); lev = {start: 0}; q = [start]; g = 0
    for v in q:
        for s in edges[v]:
            if s not in lev: lev[s] = lev[v] + 1; q.append(s)
            else: g = gcd(g, abs(lev[v] + 1 - lev[s]))
    words = {}
    ok = all(words.setdefault(lev[v] % g, v & 3) == v & 3 for v in comp if v in lev)
    print(f'    connected part of {len(comp)} rows: cycle gcd {g}, western pair a function of the phase: {ok}')

# (b)
W = 13; N = 1 << W
nxt = lambda r, a, z: step(W, a, z, r)
win = set(range(N))
while True:
    keep = {r for r in win if all(any(safe(r, nxt(r, a, z), 9, 4) and nxt(r, a, z) in win for a in (0, 1)) for z in (0, 1))}
    if keep == win: break
    win = keep
print(f'(b) rows from which the bans can be kept for ever (safety region): {len(win)}')
def attractor(region):
    good = lambda r, s: safe(r, s, 9, 4) and s in region
    rank, level = {}, 0
    while True:
        level += 1
        new = {r: level for r in region if r not in rank and all(
            (good(r, nxt(r, 0, z)) and good(r, nxt(r, 1, z))) or
            any(good(r, nxt(r, a, z)) and rank.get(nxt(r, a, z), 99) < level for a in (0, 1)) for z in (0, 1))}
        if not new: return rank
        rank.update(new)
# Buchi region: keep only rows that can force a free choice again and again, inside the current region
region = set(win)
while True:
    rank = attractor(region)
    if set(rank) == region: break
    region = set(rank)
print(f'    rows that force a free choice again and again (the controller): {len(region)}; largest rank: {max(rank.values())}')
win = region
starts = [r for r in range(N) if r & 31 == 14]
print(f'    rows reading 01110 at sites 0..4 inside the winning set: {sum(r in win for r in starts)} of {len(starts)}')
