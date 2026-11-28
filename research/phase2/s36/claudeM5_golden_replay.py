# Independent replay (claudeM5): under a normalized alternating centre, the white-tick sequence s of column -1 is
# golden (no two consecutive whites). Rows: column 0 black at even offsets; column -1 black at even offsets and s at
# odd ones; column -(d+2) at offset u = col(d+1)[u+1] xor (col(d+1)[u] or col(d)[u]). For each depth d in 9..16 and
# omitted phases pd, ps, drop the ten-symbol words with a fall at (d, pd) or (17, ps); in the overlap graph of
# nine-symbol words, every nontrivial component must read s0 constantly on each cyclic class (s eventually periodic).
from math import gcd
import itertools, sys
sys.setrecursionlimit(10000)
def rows(s, dmax=17, U=20):
    R = [[u % 2 == 0 for u in range(U)], [True if u % 2 == 0 else bool(s[u // 2]) for u in range(U)]]
    for d in range(2, dmax + 1):
        a, b = R[d - 1], R[d - 2]
        R.append([a[u + 1] ^ (a[u] or b[u]) if u + 1 < len(a) else None for u in range(len(a) - 1)])
    return R
words = [w for w in itertools.product((0, 1), repeat=10) if all(w[i] or w[i + 1] for i in range(9))]
nine = {w[:9] for w in words} | {w[1:] for w in words}
print('ten-symbol golden words', len(words), 'nine-symbol vertices', len({w for w in itertools.product((0,1),repeat=9) if all(w[i] or w[i+1] for i in range(8))}))
R = {w: rows(w) for w in words}
def fall(r, d, p): return r[d][p] and not r[d][p + 1]
def scc(nodes, succ):
    idx, low, on, st, comp, out, n = {}, {}, set(), [], {}, [], [0]
    def go(v):
        idx[v] = low[v] = n[0]; n[0] += 1; st.append(v); on.add(v)
        for w in succ.get(v, ()):
            if w not in idx: go(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            c = []
            while True:
                x = st.pop(); on.discard(x); comp[x] = len(out); c.append(x)
                if x == v: break
            out.append(c)
    for v in nodes:
        if v not in idx: go(v)
    return out, comp
allok = True
for d in range(9, 17):
    for pd in (0, 1):
        for ps in (0, 1):
            succ = {}
            kept = 0
            for w in words:
                r = R[w]
                if fall(r, d, pd) or fall(r, 17, ps): continue
                kept += 1
                succ.setdefault(w[:9], []).append(w[1:])
            nodes = set(succ) | {x for l in succ.values() for x in l}
            comps, comp = scc(nodes, succ)
            rigid = True; ncyc = 0
            for ci, c in enumerate(comps):
                cs = set(c)
                if len(c) == 1 and c[0] not in succ.get(c[0], []): continue
                ncyc += 1
                lev = {c[0]: 0}; q = [c[0]]; g = 0
                for v in q:
                    for w2 in succ.get(v, []):
                        if w2 not in cs: continue
                        if w2 not in lev: lev[w2] = lev[v] + 1; q.append(w2)
                        else: g = gcd(g, abs(lev[v] + 1 - lev[w2]))
                cls = {}
                for v in c:
                    k = lev[v] % g
                    if cls.setdefault(k, v[0]) != v[0]: rigid = False
            allok &= rigid
            print(f'd={d} pd={pd} ps={ps}: kept {kept} of {len(words)} words, cyclic components {ncyc}, s periodic on all: {rigid}')
print('ALL RIGID' if allok else 'SOME COMPONENT NOT RIGID')
