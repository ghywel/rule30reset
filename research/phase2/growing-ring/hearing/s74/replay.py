#!/usr/bin/env python3
"""Independent check of the S74 statements from the rule alone. Standard library only; about 20 seconds.

Cells are 0 and 1. Nothing is taken from the Lean files except the word of 28 letters, which is checked first."""
import random, itertools
random.seed(74)
W = "1001111110000011000101101100"                    # east to west
Q = lambda i: int(W[i % 28])
rule = lambda a, b, c: a ^ (b | c)
tile = lambda z, t, i: Q(z - i + 6 * t)
bad = 0
def check(name, ok):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + name)

check("the tile obeys the rule", all(tile(0, 1, i) == rule(tile(0, 0, i-1), tile(0, 0, i), tile(0, 0, i+1)) for i in range(28)))
per = lambda w: next(p for p in range(1, len(w) + 1) if len(w) % p == 0 and w == w[:p] * (len(w) // p))
check("each column of the tile has least period 14", all(per([tile(0, t, i) for t in range(28)]) == 14 for i in range(28)))
check("every seventh letter is 1, so of the diagonals that move west one cell a tick every seventh is black", all(Q(7 * m) for m in range(4)))

# The three motions, found by search: rows whose first wrong cell has the motion for N ticks.
def back(child, lo, free):
    """One row before `child`, whose cells lo.. are given as a list, from two free cells at the east end."""
    n = len(child)                                    # the parent has the cells lo-1 .. lo+n
    out = {lo + n - 1: free[0], lo + n: free[1]}
    for k in range(n - 1, -1, -1):
        i = lo + k
        out[i - 1] = child[k] ^ (out[i] | out[i + 1])
    return [out[i] for i in range(lo - 1, lo + n + 1)]
def first_wrong(row, lo, t, z):
    for k, c in enumerate(row):
        if c != tile(z, t, lo + k): return lo + k
    return None
def motion(offset, N, z=14):
    """Start at tick N with the tile up to the wrong place and go back N ticks with random free cells."""
    d = 6 * N + offset
    lo, hi = -40 - N, d + 400
    row = [tile(z, N, i) if i < d else 1 - tile(z, N, d) if i == d else random.randrange(2) for i in range(lo, hi)]
    seen = {N: first_wrong(row, lo, N, z)}
    for t in range(N - 1, -1, -1):
        row = back(row, lo, (random.randrange(2), random.randrange(2)))
        lo -= 1
        seen[t] = first_wrong(row, lo, t, z)
    return seen, row, lo
# with phase 14 at the cut, which offsets of the last wrong cell survive 12 ticks back, and how do they move?
N = 60
kinds = {}
for off in range(0, 28):
    for _ in range(6):
        s, row, lo = motion(off, N)
        steps = tuple(s[t + 1] - s[t] for t in range(0, N - 14))
        kinds.setdefault(tuple(sorted(set(steps))), set()).add(steps[0])
check("far from the last row the first wrong cell moves 6 a tick, or 3 and 9 in turn", set(kinds) <= {(6,), (3, 9)} and (3, 9) in kinds and (6,) in kinds)
check("both orders of 3 and 9 occur", kinds.get((3, 9)) == {3, 9})

# Forward check of one row of each kind, with the onset of every pair of columns.
def forward(row, lo, T):
    rows = [(row, lo)]
    for _ in range(T):
        r, l = rows[-1]
        rows.append(([rule(r[k-1], r[k], r[k+1]) for k in range(1, len(r) - 1)], l + 1))
    return rows
ok = True
for off in (0, 19, 22):
    s, row, lo = motion(off, 60)
    rows = forward(row, lo, 60)
    at = lambda t, i: rows[t][0][i - rows[t][1]]
    D = {t: first_wrong(rows[t][0], rows[t][1], t, 14) for t in range(0, 40)}
    ok &= all(D[t] == s[t] for t in D)
    for c in range(D[0] - 3, D[20]):
        onset = next(S for S in range(0, 45) if all(at(t + 14, c) == at(t, c) and at(t + 14, c - 1) == at(t, c - 1) for t in range(S, 45)))
        want = next(S for S in range(0, 45) if all(at(S, i) == tile(14, S, i) for i in range(rows[S][1], c + 1)))
        ok &= onset == want
check("a pair repeats from the first tick at which the row is right up to it", ok)

# The two rows beside a wall: columns as words of 36 ticks.
M = 1 << 36
def columns(w, n):
    a, b = (M - 1, 58508992780) if w else (0, 32592866161)
    out = [a, b]
    while len(out) < n:
        a, b = b, (b // 2 + b % 2 * (M // 2)) ^ (a | b)
        out.append(b)
    return out
for w, n in ((1, 9), (0, 18)):
    C = columns(w, 80)
    s = lambda t, j: C[j] >> (t % 36) & 1
    check(f"wall {w}: the rule holds between the wall and the black diagonal, which starts at place {n}",
          all(s(t+1, j+1) == s(t, j+2) ^ (s(t, j+1) | s(t, j)) for t in range(36) for j in range(70)) and all(s(t, n+t) for t in range(60)))
    check(f"wall {w}: no column after the wall is constant, each has least period 36",
          all(per([s(t, j) for t in range(36)]) == 36 for j in range(1, 80)))

# Short periods beside a wall by brute force: column 1 is any word of p ticks. Is some diagonal far out always black?
def black_diagonals(w, p):
    full, hits = (1 << p) - 1, 0
    for word in range(full + 1):
        a, b = full * w, word
        for _ in range(60): a, b = b, (b >> 1 | (b & 1) << (p - 1)) ^ (a | b)
        alive, k = full, 0
        while alive and k < 200:
            r = k % p
            alive &= (a >> r | a << (p - r)) & full
            a, b = b, (b >> 1 | (b & 1) << (p - 1)) ^ (a | b)
            k += 1
        hits += alive != 0
    return hits
check("no word of up to 14 ticks beside a wall leaves a black diagonal", all(black_diagonals(w, p) == 0 for w in (0, 1) for p in range(1, 15)))
print("failures:", bad)
