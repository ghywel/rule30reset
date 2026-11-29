"""claudeM5, S39 research block (COMPUTED on the single seed).

(a) Slack in the finite deadlines. For every start T < N and every six-site band at positions i..i+5 with
    i in [-B, B], the least E such that one site of the band starts each of 00, 01, 10, 11 in [T, E) (so the words
    end by E), against the Lean bound 8T + 87 for i = 0. Reported as the largest E - T over all T.
(b) The width-five boundary. For every five-site band in [-B, B + 5) and every window [T, T + L), whether each of
    its five sites avoids one repeat colour throughout the window (a "missing-colour assignment" for the window);
    the longest such window for each assignment that occurs, and in particular for 01001 (west first).
Usage: python3 -I claudeM5_s39_windows.py N B [SITES]
"""
import sys
N, B = int(sys.argv[1]), int(sys.argv[2])
SITES = int(sys.argv[3]) if len(sys.argv) > 3 else 6   # band width for (a)
START = 4 * B + 50   # well inside the light cone of every band examined; windows end 200 ticks before N
steps = N + 2
base = -steps - 2
row = 1 << (0 - base)
cols = {s: bytearray(steps + 1) for s in range(-B - 1, B + 12)}
for t in range(steps + 1):
    for s in cols:
        cols[s][t] = (row >> (s - base)) & 1
    row = (row << 1) ^ (row | (row >> 1))

INF = 10**9
def next_occ(col):
    """nxt[w][t]: least u >= t with (col[u], col[u+1]) = w, for w = 0..3 (2*a+b)."""
    n = len(col) - 1
    nxt = [[INF] * (n + 1) for _ in range(4)]
    for t in range(n - 1, -1, -1):
        for w in range(4): nxt[w][t] = nxt[w][t + 1]
        nxt[2 * col[t] + col[t + 1]][t] = t
    return nxt
NX = {s: next_occ(cols[s]) for s in cols}

worst = {}
for i in range(-B, B + 1):
    m = 0
    for T in range(START, N - 200):
        best = min(max(NX[i + j][w][T] for w in range(4)) + 2 for j in range(SITES))  # words end at u + 1, so E = u + 2
        m = max(m, best - T)
    worst[i] = m
print(f'(a) N = {N}, bands of {SITES} sites: over all {START} <= T < N - 200, the four words finish at one band site by T + c, with c by band start:')
print('    ', ' '.join(f'{i}:{worst[i]}' for i in range(-B, B + 1)))
print(f'    largest c = {max(worst.values())} (the Lean bound at band 0 is 8T + 87)')

# (b): bitsets over t: bit t set when the site does NOT start a b-repeat at t
def bits_avoid(s, b):
    v = 0
    col = cols[s]
    for t in range(N):
        if t >= START and not (col[t] == b and col[t + 1] == b): v |= 1 << t
    return v
AV = {(s, b): bits_avoid(s, b) for s in range(-B, B + 5) for b in (0, 1)}
def longest_run(x):
    L = 0
    while x:
        x &= x >> 1; L += 1
    return L
longest = {}
for i in range(-B, B + 1):
    for mask in range(32):
        x = (1 << N) - 1
        for j in range(5): x &= AV[(i + j, (mask >> j) & 1)]
        L = longest_run(x)
        if L > longest.get(mask, (0, None))[0]: longest[mask] = (L, i)
print('(b) the longest window in which a five-site band keeps a missing-colour assignment (west first):')
for mask, (L, i) in sorted(longest.items(), key=lambda kv: -kv[1][0])[:8]:
    print(f'    {format(mask, "05b")[::-1]}: {L} ticks (band at {i})')
print(f'    01001: {longest.get(18, (0, None))[0]} ticks')
