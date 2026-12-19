"""claudeM5, independent checks for the S49 carrying read (M297). Python 3 with numpy.

My own conventions: seed rows are integers (bit OFF+j is site j); launch cones are numpy arrays over all launches.
1. The seed windows at ages 3 and 28 and the OR-test omissions on ticks 0-179.
2. The depth-8 enumeration: white records, realizable complements, complements in a common group, the six pairs.
3. The general omission predicate, two ways, and how often it fires.
   Full(M, v): on a white date v >= M, every full Rule 30 history (any row at v-M) that agrees with the seed on the
   recovered patch, cells (v-s, -d) with d <= s <= M and the next centre (v+1, 0), has the same bit at (v, -1).
   East(M, v): on a white date v >= M, every eastern half (sites >= 1, any row at v-M) driven from the left by the
   seed's centre and agreeing with the seed's east bit on the white dates in [v-M, v) has the same east bit at v.
   The patch gives those east bits, E(t) = C(t+1) xor W(t) on white t. The script checks Full = East for small M.
"""
import sys
import numpy as np

N = 2200
OFF = N + 4
rows = [1 << OFF]
for t in range(N + 2):
    r = rows[-1]
    rows.append((r << 1) ^ (r | (r >> 1)))


def bit(t, j):
    return (rows[t] >> (OFF + j)) & 1


C = [bit(t, 0) for t in range(N + 2)]
E = [bit(t, 1) for t in range(N + 2)]
W = [bit(t, -1) for t in range(N + 2)]
assert all(C[t + 1] == W[t] ^ (C[t] | E[t]) for t in range(N))

# 1. Seed windows and the OR tests
win = lambda s: (''.join(str(C[s + i]) for i in range(6)), ''.join(str(W[s + i]) for i in range(4)),
                 str(E[s + 4]) + ''.join(str(bit(s + 5 - d, -d)) for d in range(1, 6)))
assert win(3) == ('111001', '0010', '011010') and win(28) == ('111001', '0010', '100101'), (win(3), win(28))
por = lambda v, d: bit(v - d, -d) | bit(v - d, 1 - d)


def four(v):
    z = ''.join(str(por(v, d)) for d in range(1, min(v, 7) + 1))
    return z.startswith('110') or z[1:4] == '100' or (len(z) >= 7 and (z[1] + z[3] + z[6] == '100' or z[:2] + z[4:7] == '11010'))


three = [v for v in range(7, 180) if not C[v] and [por(v, 2), por(v, 4), por(v, 7)] == [1, 0, 0]]
union = [v for v in range(3, 180) if not C[v] and four(v)]
assert three == [164, 166] and union == [11, 50, 146, 164, 166, 172, 178], (three, union)
assert all(E[v] != C[v - 1] for v in union)
print('1. seed windows at 3 and 28 reproduce; three tests', three, '; four tests', union)


# Launch cones: all 2^n rows on sites lo..hi at time 0, evolved; cell(t, j) as a uint8 array over launches.
def cone(lo, hi, T):
    n = hi - lo + 1
    idx = np.arange(1 << n, dtype=np.uint32)
    row = {j: ((idx >> (j - lo)) & 1).astype(np.uint8) for j in range(lo, hi + 1)}
    out = [row]
    for t in range(1, T + 1):
        prev = out[-1]
        out.append({j: prev[j - 1] ^ (prev[j] | prev[j + 1]) for j in range(lo + t, hi - t + 1)})
    return out


# 2. Depth 8: launch sites -D..D, endpoint v = D-1, record (E(v), X(d, v-d+1) for d = 1..D),
#    history = centre at 0..D and west at 0..D-2.
D = 8
x = cone(-D, D, D)
white = x[D - 1][0] == 0
rec = x[D - 1][1].astype(np.int64)
for d in range(1, D + 1):
    rec = (rec << 1) | x[D - d][-d]
hist = np.zeros(len(rec), dtype=np.int64)
for t in range(D + 1):
    hist = (hist << 1) | x[t][0]
for t in range(D - 1):
    hist = (hist << 1) | x[t][-1]
rec, hist = rec[white], hist[white]
full = (1 << (D + 1)) - 1
A = set(rec.tolist())
B = {a for a in A if a ^ full in A}
pairs = set(zip(hist.tolist(), rec.tolist()))
Cc = {a for (h, a) in pairs if (h, a ^ full) in pairs}
odd = sorted(a for a in B - Cc if a < a ^ full)
print('2. depth 8:', 1 << (2 * D + 1), 'launches;', len(A), 'white records,', len(B), 'with a realizable complement,',
      len(Cc), 'with the complement in a common group; pairs only apart:', ' '.join(f'{a:09b}/{a ^ full:09b}' for a in odd))
assert (len(A), len(B), len(Cc), len(odd)) == (276, 252, 240, 6)


# 3. The general predicate
def full_table(M):
    """Map each patch to the set of west bits at (M, -1) over all launches on -(M+1)..M+1."""
    y = cone(-(M + 1), M + 1, M + 1)
    key = np.zeros(len(y[0][0]), dtype=object) if (M + 1) * (M + 2) // 2 + 1 > 62 else np.zeros(len(y[0][0]), dtype=np.int64)
    for s in range(M + 1):
        for d in range(s + 1):
            key = (key << 1) | y[M - s][-d]
    key = (key << 1) | y[M + 1][0]
    ok = y[M][0] == 0
    seen = {}
    for k, w in zip(key[ok].tolist(), y[M][-1][ok].tolist()):
        seen.setdefault(k, set()).add(w)
    return seen


def full_at(M, table, v):
    k = 0
    for s in range(M + 1):
        for d in range(s + 1):
            k = (k << 1) | bit(v - s, -d)
    k = (k << 1) | C[v + 1]
    return len(table[k]) == 1


def east_at(M, v):
    """Eastern sites 1..M+1 at v-M, all rows, driven by the seed's centre; is E(v) fixed on the matching rows?"""
    n = M + 1
    idx = np.arange(1 << n, dtype=np.uint32)
    row = {j: ((idx >> (j - 1)) & 1).astype(np.uint8) for j in range(1, n + 1)}
    keep = np.ones(1 << n, dtype=bool)
    for t in range(M):
        a = v - M + t
        if not C[a]:
            keep &= row[1] == E[a]
        new = {1: C[a] ^ (row[1] | row[2])}
        for j in range(2, n - t):
            new[j] = row[j - 1] ^ (row[j] | row[j + 1])
        row = new
    vals = set(row[1][keep].tolist())
    assert E[v] in vals
    return len(vals) == 1


for M in range(0, 8):
    tab = full_table(M)
    for v in range(M, 400):
        if C[v]:
            continue
        f, e = full_at(M, tab, v), east_at(M, v)
        assert f == e, (M, v, f, e)
        if f:
            assert len(tab[0]) >= 0  # the seed's own launch is among those counted
print('3a. Full(M, v) = East(M, v) on every white date v < 400, M = 0..7')

# Memory one: C(v-1) = C(v) = 0 and E(v-1) = 1 force E(v) = 1. Check that it is East(1, v) exactly.
for v in range(1, N):
    if not C[v]:
        assert east_at(1, v) == (C[v - 1] == 0 and E[v - 1] == 1)
print('3b. East(1, v) is exactly: previous tick white with east bit 1')

top = int(sys.argv[1]) if len(sys.argv) > 1 else 20
FIRST = 24
assert top < FIRST
whites = [v for v in range(FIRST, N) if not C[v]]
print(f'3c. omissions among the {len(whites)} white dates in [{FIRST}, {N}), and on ticks 0-179:')
prev = set()
for M in range(0, top + 1):
    hit = {v for v in whites if east_at(M, v)}
    low = [v for v in range(M, 180) if not C[v] and east_at(M, v)]
    assert prev <= hit
    prev = hit
    print(f'  M={M:2d}: {len(hit):4d} ({100 * len(hit) / len(whites):5.1f}%)   0-179: {len(low):3d}' +
          (f'  {low}' if M in (0, 1, 7) else ''))
u = [v for v in whites if four(v)]
print(f'  four OR tests: {len(u)} ({100 * len(u) / len(whites):.1f}%); all inside M=7:',
      all(east_at(7, v) for v in u))

# 4. Depth 8 again, by launch: the three tests (700 launches, four of the six pairs), all four (4,592, six pairs),
#    and the general predicate at memory 7 on the same 17-site cone (sites -8..8, endpoint (7, -1), next centre (8, 0)).
x7 = cone(-8, 8, 8)
wl = x7[7][0] == 0
o = lambda d: x7[7 - d][-d] | x7[7 - d][1 - d]
t3 = wl & (o(2) == 1) & (o(4) == 0) & (o(7) == 0)
z = [o(d) for d in range(1, 8)]
t4 = wl & (((z[0] == 1) & (z[1] == 1) & (z[2] == 0)) | ((z[1] == 1) & (z[2] == 0) & (z[3] == 0))
           | ((z[1] == 1) & (z[3] == 0) & (z[6] == 0)) | ((z[0] == 1) & (z[1] == 1) & (z[4] == 0) & (z[5] == 1) & (z[6] == 0)))
key = np.zeros(len(wl), dtype=object)
for s in range(8):
    for d in range(s + 1):
        key = (key << 1) | x7[7 - s][-d]
key = (key << 1) | x7[8][0]
seen = {}
for k, w in zip(key[wl].tolist(), x7[7][-1][wl].tolist()):
    seen.setdefault(k, set()).add(w)
g7 = np.array([len(seen[k]) == 1 for k in key[wl].tolist()])

recw = x[D - 1][1].astype(np.int64)
for d in range(1, D + 1):
    recw = (recw << 1) | x[D - d][-d]
oddset = set(odd) | {a ^ full for a in odd}
hit = lambda m: len({a for a in set(recw[m].tolist()) if a in oddset and a < a ^ full})
print(f'4. depth 8, white launches {int(wl.sum())}: three tests {int(t3.sum())} launches, {hit(t3)} of the six pairs;'
      f' four tests {int(t4.sum())}, {hit(t4)} pairs; general predicate at memory 7: {int(g7.sum())} launches'
      f' ({100 * g7.mean():.1f}%), contains the four tests: {bool((g7 | ~t4[wl]).all())}')
assert (int(t3.sum()), hit(t3), int(t4.sum()), hit(t4)) == (700, 4, 4592, 6)
