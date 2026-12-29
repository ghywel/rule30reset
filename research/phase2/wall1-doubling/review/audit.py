"""Brute-force checks, written from the rule and not from the C++ or Lean code.
usage: python3 audit.py ./one_diagonal     (under a second)"""
import itertools, random, re, subprocess, sys
random.seed(30)

def columns(f):
    """col[k][t] = zrow (Theta f) t k: white wall, column 1 alternates black / free bit, then solve west."""
    n = len(f); c1 = [1 if t % 2 == 0 else f[t // 2] for t in range(2 * n + 1)]
    col = [[0] * (2 * n + 2), c1]
    while len(col[-1]) > 1:
        a, b = col[-2], col[-1]
        col.append([b[t + 1] ^ (b[t] | a[t]) for t in range(len(b) - 1)])
    return col

# the solved cells obey the rule forward in time
for _ in range(50):
    c = columns([random.randint(0, 1) for _ in range(12)])
    for k in range(1, 20):
        for t in range(len(c[k + 1])):
            if t + 1 < len(c[k]): assert c[k][t + 1] == c[k + 1][t] ^ (c[k][t] | c[k - 1][t])

# 1. one cell on every antidiagonal t + depth = 2r + 2 (these carry the free bits): the map from free words
#    to the chosen colours is a bijection
for n in range(1, 11):
    for _ in range(6):
        ks = [random.randint(0, 2 * r + 1) for r in range(n)]
        seen = {tuple(c[ks[r] + 1][2 * r + 1 - ks[r]] for r in range(n))
                for f in itertools.product((0, 1), repeat=n) for c in [columns(f)]}
        assert len(seen) == 2 ** n
# control: read on the antidiagonals t + depth = 2r + 3, between them, the map is not one
n = 8
sizes = [len({tuple(c[2 * q + 1 + t][t] for t in range(n - q + 1)) + f[:q] for f in itertools.product((0, 1), repeat=n) for c in [columns(f)]})
         for q in range(1, 5)]
print("distinct (first q bits, diagonal at distance 2q+1), of", 2 ** n, "words:", sizes); assert all(x < 2 ** n for x in sizes)

# 2. the flip law on the next antidiagonal
for _ in range(400):
    r = random.randint(0, 14); f = [random.randint(0, 1) for _ in range(r + 1)]; g = f[:]; g[r] ^= 1
    a, b = columns(f), columns(g)
    for j in range(2 * r + 2):
        whites = sum(1 - a[i][2 * r + 1 - i] for i in range(j))
        assert a[j + 1][2 * r + 2 - j] ^ b[j + 1][2 * r + 2 - j] == whites % 2

# 3. two black diagonals 2m apart: a run of m equal colours on the first diagonal west of the eastern one forbids the second
for m in range(1, 9):
    for tail in itertools.product((0, 1), repeat=4):
        for colour in (0, 1):
            lanes = [[1] * (m + 5), [colour] * m + list(tail)]
            for r in range(2, 2 * m + 1):
                a, b = lanes[-2], lanes[-1]
                lanes.append([a[t + 1] ^ (a[t] | b[t]) for t in range(min(len(a) - 1, len(b)))])
            assert lanes[2 * m][0] == 0
# 4. the step used for the probability-zero statement. Lane 0 reads w, lane 1 is free (v). For m >= 2 lane 2m depends
#    on v at tick t or at t + 1, whatever w is. For m = 1 it does not exactly when w is black at both ticks.
def lane(w, v, r):
    a, b = list(w), list(v)
    for _ in range(r - 1):
        a, b = b, [a[t + 1] ^ (a[t] | b[t]) for t in range(min(len(a) - 1, len(b)))]
    return b
for m in range(1, 7):
    fixed = [w for w in itertools.product((0, 1), repeat=m + 2)
             if all(len({lane(w, v, 2 * m)[t] for v in itertools.product((0, 1), repeat=m + 1)}) == 1 for t in (0, 1))]
    assert fixed == ([(1, 1, 0), (1, 1, 1)] if m == 1 else [])
# 5. gaps 3 or 5: the two cuts, at depths 4 and 8. A cut leads back into the class when the next column is black at
#    every even tick and its odd ticks have gaps 3 or 5 again. Neither does.
random.seed(5)
after = {4: [True, set()], 8: [True, set()]}
for _ in range(200):
    f, p = [1] * 120, random.randint(0, 4)
    while p < 120:
        f[p] = 0
        p += random.choice((3, 5))
    col = [[0] * 240, [1 if t % 2 == 0 else f[t // 2] for t in range(240)]]
    for _ in range(9):
        a, b = col[-2], col[-1]
        col.append([b[t + 1] ^ (b[t] | a[t]) for t in range(len(b) - 1)])
    for d, seen in after.items():
        a, b = col[d], col[d + 1]
        assert not any(a[t] and not b[t] for t in range(len(b)))
        seen[0] &= all(b[0::2])
        zeros = [i for i, x in enumerate(b[1::2]) if not x]
        seen[1] |= {y - x for x, y in zip(zeros, zeros[1:])}
print("after the cut at 4, black at every even tick:", after[4][0])
print("after the cut at 8, black at every even tick:", after[8][0], "with gaps", sorted(after[8][1]))
assert not after[4][0] and after[8][0] and after[8][1] == {1, 2, 3}
print("statements: ok")

# 6. node counts of the C++ search, by breadth-first search over words
def lang_ok(w, lang):
    if lang == 0: return True
    s = ''.join(map(str, w))
    if lang == 1: return '00' not in s
    z = [i for i, x in enumerate(w) if x == 0]
    if any(b - a not in (3, 5) for a, b in zip(z, z[1:])): return False
    return len(w) - 1 - z[-1] <= 4 if z else len(w) <= 4
def count(d, colour, lang):
    q = (d - 1) // 2; level = [w for w in itertools.product((0, 1), repeat=q) if lang_ok(w, lang)] if lang == 0 else [()]
    if lang:
        for _ in range(q): level = [w + (b,) for w in level for b in (0, 1) if lang_ok(w + (b,), lang)]
    level = [w for w in level if columns(w)[d][0] == colour]; roots = len(level); nodes = 0; s = 0
    while level:
        nodes += len(level); last = s; s += 1
        level = [w + (b,) for w in level for b in (0, 1) if lang_ok(w + (b,), lang) and columns(w + (b,))[d + s][s] == colour]
    return roots, nodes, last
for d, c, lang in [(3, 'w', 0), (5, 'w', 0), (7, 'w', 0), (9, 'w', 0), (11, 'w', 0), (7, 'b', 0), (11, 'b', 0), (21, 'w', 1), (25, 'b', 1), (43, 'w', 2), (63, 'b', 2)]:
    out = subprocess.run([sys.argv[1], str(d), c, str(lang), '20000', '20', '4'], capture_output=True, text=True).stdout
    got = tuple(int(re.search(p, out).group(1)) for p in (r'roots (\d+)', r'nodes (\d+)', r'last step (\d+)'))
    want = count(d, int(c == 'b'), lang); print(d, c, lang, got, want); assert got == want
print("counts: ok")
