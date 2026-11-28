# claudeM5, S36 research block: which single depths D (one omitted falling phase there) already force the golden
# white-tick sequence s to be eventually periodic, without a second site? Windows of n symbols cover depths up to
# 2n-3 at offsets 0..2. A depth certifies when every nontrivial component of the overlap graph reads s0 constantly
# on each cyclic class, for BOTH choices of the omitted phase.
import itertools, sys
from math import gcd
sys.setrecursionlimit(100000)
n = int(sys.argv[1]); Dmax = 2 * n - 3
words = [w for w in itertools.product((0, 1), repeat=n) if all(w[i] or w[i + 1] for i in range(n - 1))]
def rows(s):
    U = 2 * n
    R = [[u % 2 == 0 for u in range(U)], [True if u % 2 == 0 else bool(s[u // 2]) for u in range(U)]]
    for d in range(2, Dmax + 1):
        a, b = R[d - 1], R[d - 2]
        R.append([a[u + 1] ^ (a[u] or b[u]) for u in range(len(a) - 1)])
    return R
F = {}
for w in words:
    r = rows(w)
    F[w] = [(r[d][0] and not r[d][1], r[d][1] and not r[d][2]) for d in range(Dmax + 1)]
def rigid_graph(keep):
    succ = {}
    for w in words:
        if keep(w): succ.setdefault(w[:-1], []).append(w[1:])
    idx, low, on, st, comps, cnt = {}, {}, set(), [], [], [0]
    def go(v):
        idx[v] = low[v] = cnt[0]; cnt[0] += 1; st.append(v); on.add(v)
        for x in succ.get(v, ()):
            if x not in idx: go(x); low[v] = min(low[v], low[x])
            elif x in on: low[v] = min(low[v], idx[x])
        if low[v] == idx[v]:
            c = []
            while True:
                y = st.pop(); on.discard(y); c.append(y)
                if y == v: break
            comps.append(c)
    for v in list(succ):
        if v not in idx: go(v)
    for c in comps:
        cs = set(c)
        if len(c) == 1 and c[0] not in succ.get(c[0], []): continue
        lev = {c[0]: 0}; q = [c[0]]; g = 0
        for v in q:
            for x in succ.get(v, []):
                if x not in cs: continue
                if x not in lev: lev[x] = lev[v] + 1; q.append(x)
                else: g = gcd(g, abs(lev[v] + 1 - lev[x]))
        cls = {}
        for v in c:
            if cls.setdefault(lev[v] % g, v[0]) != v[0]: return False
    return True
print('n', n, 'golden words', len(words), 'depths up to', Dmax)
single = []
for D in range(1, Dmax + 1):
    ok = [rigid_graph(lambda w, D=D, p=p: not F[w][D][p]) for p in (0, 1)]
    single.append((D, ok))
    print('depth', D, 'omit phase 0:', ok[0], ' omit phase 1:', ok[1])

if len(sys.argv) > 2 and sys.argv[2] == 'pairs':
    good = []
    for D1 in range(9, Dmax + 1):
        for D2 in range(D1 + 1, Dmax + 1):
            if all(rigid_graph(lambda w, a=D1, b=D2, p=p, q=q: not F[w][a][p] and not F[w][b][q])
                   for p in (0, 1) for q in (0, 1)):
                good.append((D1, D2))
    print('pairs (D1 < D2 <= %d) with "D1 mixed or D2 mixed" under period two:' % Dmax)
    for D1 in range(9, Dmax + 1):
        row = [D2 for (a, D2) in good if a == D1]
        if row: print('  ', D1, ':', row)
    print('count', len(good))
