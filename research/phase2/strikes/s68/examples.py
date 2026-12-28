"""Replays every number the essay draft gives, on the single seed. usage: python3 examples.py  (1 s)

Parts 1 to 4 are the four computations of the essay, in the same order."""
import itertools, random
T = 6000
# rows as Python integers, bit j = the cell on left diagonal j, that is column j - t
row = [1]
for t in range(T):
    r = row[-1]                              # left neighbour of column z sits on diagonal j-1
    row.append((r << 2) ^ ((r << 1) | r))    # new diagonal j reads old diagonals j-2, j-1, j
def cell(t, z): j = z + t; return 0 if j < 0 else row[t] >> j & 1
def nxt(t, z): return (t, z - 1) if cell(t, z - 1) else (t + 1, z)
print('centre 0..15', [cell(t, 0) for t in range(16)])

print('\n1. clusters above row T, by flood fill, and black runs in row T')
for S in (50, 100, 200, 400):
    seen = {}; k = 0; outlets = []
    for t in range(S + 1):
        for z in range(-t, t + 1):
            if not cell(t, z) or (t, z) in seen: continue
            seen[t, z] = k; todo = [(t, z)]; out = 0
            while todo:
                a, b = todo.pop()
                out += a == S and not cell(a, b - 1)
                for q in ((a + 1, b), (a - 1, b), (a, b + 1), (a, b - 1)):
                    if 0 <= q[0] <= S and q not in seen and cell(*q): seen[q] = k; todo.append(q)
            outlets.append(out); k += 1
    runs = sum(cell(S, z) and not cell(S, z - 1) for z in range(-S, S + 1))
    col = [seen[t, 0] for t in range(S + 1) if cell(t, 0)]
    blocks = 1 + sum(a != b for a, b in zip(col, col[1:]))
    print(f'T={S}: {k} clusters, {runs} runs, runs in each cluster {set(outlets)}; centre: {len(col)} black, '
          f'{len(set(col))} clusters, {blocks} blocks')

print('\n2. the turns of a strike over all 2^8 left halves, for the right half of the essay and four random ones')
random.seed(1)
for right in [[1, 0, 0, 1, 0, 1, 1, 1, 1]] + [[1] + [random.randint(0, 1) for _ in range(8)] for _ in range(4)]:
    words = set()
    for w in itertools.product((0, 1), repeat=8):
        rows = [[0] * 9 + list(w) + right + [0]]
        for _ in range(9):
            r = rows[-1]; rows.append([(r[i - 1] if i else 0) ^ (r[i] | (r[i + 1] if i + 1 < len(r) else 0)) for i in range(len(r))])
        t, z, out = 0, 17, ''
        for _ in range(8):
            if rows[t][z - 1]: z -= 1; out += 'L'
            else: t += 1; out += 'D'
        words.add(out)
    print(right, len(words), 'different words')

print('\n3. white diagonals of the seed to 420, and the strikes held between them')
T = 2400
white = [j for j in range(420) if not any(row[t] >> j & 1 for t in range(1420, T + 1))]
print('white from row 1420 to', T, ':', white)
for t0, z in ((1500, 9 - 1500), (1500, 30 - 1500)):
    p = (t0, z); assert cell(*p); path = [p]
    for _ in range(1600): path.append(nxt(*path[-1]))
    d = [a + b for a, b in path]
    for q in range(1, 400):
        if all(path[i + 2 * q] == (path[i][0] + q, path[i][1] - q) for i in range(0, 1600 - 2 * q)): break
    else: q = None
    print(f'from diagonal {z + t0}: diagonals {min(d)}..{max(d)}, repeats after q = {q} rows')

print('\n4. strikes from the black centre cells of the first rows: the walls that hold them at row', T)
got = {}
for t in range(0, 65):
    if not cell(t, 0): continue
    p = (t, 0); lo = hi = t; end = 0
    while p[0] < T:
        p = nxt(*p); d = p[0] + p[1]
        if p[0] >= 1420: lo2 = min(lo2, d); hi2 = max(hi2, d)
        else: lo2 = hi2 = d
    slot = sum(w < lo2 for w in white)
    got.setdefault((slot, p), []).append(t)
for (s, p), ts in sorted(got.items()): print(f'between white diagonals no. {s} and {s + 1} {([-1] + white + ["next"])[s:s + 2]}: rows {ts}')
