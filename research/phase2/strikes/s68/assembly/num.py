"""claudeM5 (S68 assembly): numeric tests of Rule30StrikePeriods, independent of the Lean. usage: python3 -I num.py  (about 20 s)

Rows are Python integers in moving coordinates: bit j of row t is the cell on left diagonal j, column lo - t + j."""
import random
def rows(x0, n):
    r = [x0]
    for _ in range(n): a = r[-1]; r.append((a << 2) ^ (a << 1 | a))
    return r
def step(R, t, j):                        # the onward cell in moving coordinates
    return (t, j - 1) if j and R[t] >> (j - 1) & 1 else (t + 1, j + 1)
def path(R, t, j, T):                     # the strike down to row T
    out = [(t, j)]
    while out[-1][0] < T: out.append(step(R, *out[-1]))
    return out
def ret(R, t, j, P): return ((R[t] ^ R[t + P]) & ((1 << j + 1) - 1)) == 0
def copy(R, t, j, P):                     # return_iff_black_copy: the first j cells after the tip, j the diagonal
    a, b = t, j
    for k in range(j + 1):
        if not R[a + P] >> b & 1: return False
        a, b = step(R, a, b)
    return True
random.seed(68); T = 2600; Q = 40
count = dict(copy=0, follows=0, true=0, dyadic=0, age=0, west=0, next=0); least = {}
for case in range(14):
    R = rows(1 if case == 0 else random.getrandbits(14) | 1, T + 700)
    period = {}                           # least period (0: none up to Q seen) of the strike from (t, j)
    def per(t, j):
        if (t, j) not in period:
            p = path(R, t, j, T); tail = p[-700:]
            period[t, j] = {P for P in range(1, Q + 1) if len(tail) == 700 and all(
                tail[i + 2 * P] == (tail[i][0] + P, tail[i][1]) for i in range(700 - 2 * P))}
        return period[t, j]
    starts = [(t, j) for t in random.sample(range(0, 60), 12) for j in range(2 * t + 14) if R[t] >> j & 1]
    for t, j in random.sample(starts, min(60, len(starts))):
        p = path(R, t, j, T); S = per(t, j)
        for P in random.sample(range(1, Q + 1), 8) + [1, 2, 4, 8]:
            hit = any(ret(R, a, b, P) for a, b in p[::7] + p[-40:])
            assert hit == (P in S), (case, t, j, P); count['follows'] += 1; count['true'] += hit
            a, b = random.choice(p[:400]); a, b = (a, b) if a < T else p[0]
            assert ret(R, a, b, P) == copy(R, a, b, P); count['copy'] += 1
        if S:                              # the periods are the multiples of a power of two
            m = min(S); assert m & m - 1 == 0 and S == {P for P in range(1, Q + 1) if P % m == 0}
            count['dyadic'] += 1; least[m] = least.get(m, 0) + 1
            assert any(a >= 2 ** b - 1 for a, b in p if b < 12) or max(b for a, b in p[-40:]) >= 11; count['age'] += 1
    for t in random.sample(range(1, 60), 6):   # follows_west and follows_iff_next_row
        for P in (1, 2, 4, 8, 16):
            B = [j for j in range(2 * t + 14) if R[t] >> j & 1]; ok = [P in per(t, j) for j in B]
            assert ok == sorted(ok, reverse=True); count['west'] += 1
            C = [(j - 1, P in per(t + 1, j)) for j in range(2 * t + 16) if R[t + 1] >> j & 1]   # j - 1: the column in row t
            for j, o in zip(B, ok): assert o == all(f for i, f in C if i <= j); count['next'] += 1
print('tests', count, 'strikes by least period', dict(sorted(least.items())))
R = rows(1, T + 700)                       # edge_cut and period_cut on the seed: right edge = diagonal 2t
def good(t, j, P):
    p = path(R, t, j, T)[-900:]
    return all(p[i + 2 * P] == (p[i][0] + P, p[i][1]) for i in range(900 - 2 * P))
for P, E in ((1, 2), (2, 4), (3, 2), (4, 16), (6, 4), (8, 196), (12, 16)):
    got = [good(t, 2 * t, P) for t in range(0, 260)]
    assert got == [t < E for t in range(260)], P
print('right edge of the seed: E(1), E(2), E(4), E(8) = 2, 4, 16, 196, and E(3) = E(1), E(6) = E(2), E(12) = E(4)')
for P, J in ((1, 2), (2, 7), (4, 28), (8, 399)):
    t = 1700; B = [j for j in range(0, 460) if R[t] >> j & 1]
    assert all(good(t, j, P) == (j < J) for j in B) and not R[t] >> J & 1
print('row 1700: the strikes with period 1, 2, 4, 8 are those west of diagonals 2, 7, 28, 399')
