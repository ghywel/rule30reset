"""Independent pure-Python scalar audit of TwoDiagonals.lean and all C++20 probes
in research/phase2/wall1-doubling/two-diagonals/. Written strictly from the raw
Rule 30 local update rule, sharing no code with C++ or Lean."""
import itertools

def zrow_cols(f):
    """col[d][t] = zrow (Theta f) t d, for d = 0..2*len(f)."""
    n = len(f)
    c1 = [1 if t % 2 == 0 else f[t // 2] for t in range(2 * n + 1)]
    col = [[0] * (2 * n + 2), c1]
    while len(col[-1]) > 1:
        a, b = col[-2], col[-1]
        col.append([b[t + 1] ^ (b[t] | a[t]) for t in range(len(b) - 1)])
    return col

def lane_eval(w, v, r, t):
    """Westward lane recurrence L(r+2, t) = L(r, t+1) ^ (L(r, t) | L(r+1, t))."""
    a, b = list(w), list(v)
    if r == 0: return a[t]
    if r == 1: return b[t]
    for _ in range(r - 1):
        c = [a[s + 1] ^ (a[s] | b[s]) for s in range(min(len(a) - 1, len(b)))]
        a, b = b, c
    return b[t]

def binom_odd(n, k):
    if k < 0 or k > n: return 0
    return 1 if (n & k) == k else 0

# 1. Audit Section 4 binomial-flip law & worst-case pair failure counts (m = 1..5)
for m in range(1, 6):
    for w in itertools.product((0, 1), repeat=m + 1):
        vals = {v: lane_eval(w, v, 2 * m, 0) for v in itertools.product((0, 1), repeat=m)}
        cur = dict(vals)
        for k in range(1, m + 1):
            bit = m - k
            nxt = {}
            for v, x in cur.items():
                vf = list(v); vf[bit] ^= 1
                nxt[v] = x ^ cur[tuple(vf)]
            cur = nxt
            for v, got in cur.items():
                want = 0
                for r in range(m - k + 1):
                    if binom_odd(m - 1 - r, k - 1):
                        want ^= (1 ^ lane_eval(w, v, 2 * r, m - k - r))
                assert got == want, f"Mismatch m={m}, k={k}"
expected_min_fail = {1: 0, 2: 4, 3: 6, 4: 12, 5: 27}
for m, want_fail in expected_min_fail.items():
    V = 1 << (m + 1)
    best = V
    for w in itertools.product((0, 1), repeat=m + 2):
        cnt = [0, 0, 0, 0]
        for v in itertools.product((0, 1), repeat=m + 1):
            o0 = lane_eval(w, v, 2 * m, 0)
            o1 = lane_eval(w, v, 2 * m, 1)
            cnt[(o0 << 1) | o1] += 1
        best = min(best, V - max(cnt))
    assert best == want_fail, f"min_fail m={m}: got {best}, want {want_fail}"
print("1. Section 4 binomial-flip law & min_fail (m=1..5): EXACT MATCH")

# 2. Audit gap-5 white-tail collapse (lanes 8 & 9 white for all 4 period-2 words)
for a0, a1 in itertools.product((0, 1), repeat=2):
    w = [0] * 40
    v = [a0 if t % 2 == 0 else a1 for t in range(40)]
    for t in range(10):
        assert lane_eval(w, v, 5, t) == 0
        assert lane_eval(w, v, 8, t) == 0
        assert lane_eval(w, v, 9, t) == 0
print("2. Gap-5 period-2 & lane 8..9 white-tail collapse: EXACT MATCH")

# 3. Audit gap-26 (m=13) 4 recurrent orbits -> lane 29 & 30 white tail
for orb in ([0], [1], [0, 1], [1, 1, 1, 0]):
    w = [0] * 80
    v = [orb[t % len(orb)] for t in range(80)]
    for t in range(8):
        assert lane_eval(w, v, 26, t) == 0
        assert lane_eval(w, v, 29, t) == 0
        assert lane_eval(w, v, 30, t) == 0
print("3. Gap-26 (m=13) all 4 orbits collapse to white tail at lane 29: EXACT MATCH")

# 4. Audit separation-14 (m=7) {0011, 10011}^* black-wall channel (lane 12 = 1, lane 14 = 0)
c4, c5 = [0, 0, 1, 1], [1, 0, 0, 1, 1]
pref6 = [(51 >> j) & 1 for j in range(6)]
for seq in itertools.product((c4, c5), repeat=5):
    word = [b for blk in seq for b in blk]
    v = pref6 + word + c4 * 6
    w = [0] * len(v)
    for t in range(len(word) + 6):
        assert lane_eval(w, v, 14, t) == 0
        assert lane_eval(w, v, 12, t) == 1
print("4. Separation-14 {0011, 10011}^* black-wall-at-12 channel (32 words): EXACT MATCH")

# 5. Audit two_diag_inx exact root/node/last counts against scalar BFS
def two_diag_bfs(d1, g, lang):
    d2 = d1 + g
    q2 = d2 // 2
    def lang_ok(word):
        if lang == 0: return True
        s = ''.join(map(str, word))
        return '00' not in s
    def diag_ok(col, D, m_cur):
        if D % 2 == 0:
            q = D // 2
            if m_cur >= q:
                t = m_cur - q
                return col[D + t][t] == 0
        else:
            q = D // 2
            if m_cur >= q:
                t = m_cur - q
                return col[D + t][t] == 0
        return True
    level = [()]
    for m in range(1, q2 + 1):
        nxt = []
        for f in level:
            for b in (0, 1):
                f2 = f + (b,)
                if not lang_ok(f2): continue
                col = zrow_cols(f2)
                if diag_ok(col, d1, m) and diag_ok(col, d2, m):
                    nxt.append(f2)
        level = nxt
    roots = len(level)
    nodes = 0
    last = -1
    step = 0
    while level:
        nodes += len(level)
        last = step
        step += 1
        m = q2 + step
        nxt = []
        for f in level:
            for b in (0, 1):
                f2 = f + (b,)
                if not lang_ok(f2): continue
                col = zrow_cols(f2)
                if diag_ok(col, d1, m) and diag_ok(col, d2, m):
                    nxt.append(f2)
        level = nxt
    return roots, nodes, last

# Verify exact match against two_diag_inx.txt!
checks = [
    (21, 5, 0, (271, 584, 6)),
    (21, 8, 0, (380, 1209, 10)),
    (20, 5, 0, (255, 626, 7)),
    (20, 8, 0, (334, 1171, 11)),
]
for d1, g, lang, want in checks:
    got = two_diag_bfs(d1, g, lang)
    print(f"   two_diag_bfs({d1}, {g}, {lang}) = {got} (want {want})")
    assert got == want, f"Mismatch for ({d1}, {g}, {lang}): {got} vs {want}"
print("5. Two-diagonal InX BFS counts: EXACT MATCH")
print("ALL SCALAR AUDITS PASSED!")
