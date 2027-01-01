"""definite.py ROW LIMIT_SECONDS [ALPHA_NUM ALPHA_DEN]: fronts on the background of the spatially periodic ROW (read west to east).
States are (place of the first disagreement, the next few cells to its east). Refine until every strongly connected part of
the graph has all cycles moving east (mean above ALPHA, default 0) or all cycles moving west. Cells not yet read are free."""
import sys, time, json
sys.setrecursionlimit(100000)
row = tuple(map(int, sys.argv[1])); lim = float(sys.argv[2])
an, ad = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
n = len(row)
step = lambda r: tuple(r[i-1] ^ (r[i] | r[(i+1) % n]) for i in range(n))
# places: cells of the history up to its own translations
rows = [row]
while step(rows[-1]) != row: rows.append(step(rows[-1]))
P = len(rows); canon = {}; place = {}
def cid(t, i):
    t %= P; i %= n
    if (t, i) in place: return place[t, i]
    k = tuple(rows[t][(i + j) % n] for j in range(n))
    place[t, i] = canon.setdefault(k, len(canon)); return place[t, i]
N = len({cid(t, i) for t in range(P) for i in range(n)})
E = [None]*N; W = [None]*N; U = [None]*N; bit = [None]*N
for t in range(P):
    for i in range(n):
        k = cid(t, i); E[k] = cid(t, i+1); W[k] = cid(t, i-1); U[k] = cid(t+1, i); bit[k] = rows[t][i]
T = {k: {()} for k in range(N)}
def leaf_of(k, s):
    for m in range(len(s)+1):
        if s[:m] in T[k]: return s[:m]
    return None
def after(k, s):
    w = W[k]; x = [bit[W[w]], bit[w], 1-bit[k]] + list(s); q = U[w]
    for j in range(len(x)-2):
        if x[j] ^ (x[j+1] | x[j+2]) != bit[q]: return j-1, q, tuple(x[i] ^ (x[i+1] | x[i+2]) for i in range(j+1, len(x)-2))
        q = E[q]
    return None
memo = {}
def trans(k, p):
    out = set(); st = [p]; deep = 0
    while st:
        s = st.pop(); deep = max(deep, len(s)-len(p))
        if deep > 60: raise OverflowError
        key = (k, s); r = memo.get(key, 0)
        if r == 0: r = memo[key] = after(k, s)
        if r:
            j, k2, z = r; l = leaf_of(k2, z)
            if l is not None: out.add((j, k2, l)); continue
        st.append(s+(0,)); st.append(s+(1,))
    return out, deep
def sccs(G):
    idx = {}; low = {}; on = set(); st = []; res = []; c = [0]
    for root in G:
        if root in idx: continue
        work = [(root, iter(G[root]))]; idx[root] = low[root] = c[0]; c[0] += 1; st.append(root); on.add(root)
        while work:
            v, it = work[-1]; adv = False
            for _, u in it:
                if u not in idx:
                    idx[u] = low[u] = c[0]; c[0] += 1; st.append(u); on.add(u); work.append((u, iter(G[u]))); adv = True; break
                if u in on: low[v] = min(low[v], idx[u])
            if adv: continue
            work.pop()
            if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == idx[v]:
                comp = []
                while True:
                    u = st.pop(); on.discard(u); comp.append(u)
                    if u == v: break
                res.append(comp)
    return res
def negcycle(comp, G, f):
    """a cycle with negative total of f(weight), or None; else potentials"""
    S = set(comp); d = {v: 0 for v in comp}; par = {}
    for it in range(len(comp)+1):
        ch = None
        for v in comp:
            for w, u in G[v]:
                if u in S and d[v]+f(w) < d[u]: d[u] = d[v]+f(w); par[u] = v; ch = u
        if ch is None: return None, d
    v = ch
    for _ in range(len(comp)): v = par[v]
    cyc = [v]; u = par[v]
    while u != v: cyc.append(u); u = par[u]
    return cyc, None
t0 = time.time(); rounds = 0
while True:
    nodes = [(k, p) for k in T for p in T[k]]
    try: G = {v: [(j, (k2, l)) for j, k2, l in trans(*v)[0]] for v in nodes}
    except OverflowError: print(sys.argv[1], 'places', N, 'a window of 60 cells does not find the next front', len(nodes), 'leaves'); break
    bad = set(); parts = []
    for comp in sccs(G):
        S = set(comp)
        if not any(u in S for v in comp for _, u in G[v]): continue
        M = len(comp)+1
        low, d1 = negcycle(comp, G, lambda w: (w*ad-an)*M-1)           # a cycle with mean <= alpha
        up, d2 = negcycle(comp, G, lambda w: -w*M-1)                   # a cycle with mean >= 0
        if low and up: bad |= set(low) | set(up)
        parts.append((len(comp), 'EAST' if low is None else 'WEST' if up is None else '?'))
    if not bad:
        print(sys.argv[1], 'places', N, 'DEFINITE with', len(nodes), 'leaves, deepest', max(len(p) for k, p in nodes), 'rounds', rounds, 'parts', sorted(parts, reverse=True)[:6], '%.1fs' % (time.time()-t0))
        json.dump({'row': sys.argv[1], 'leaves': [[k, ''.join(map(str, p))] for k, p in nodes]}, open('def_%s.json' % sys.argv[1], 'w')); break
    if time.time()-t0 > lim or len(nodes) > 60000:
        print(sys.argv[1], 'places', N, 'not settled:', len(nodes), 'leaves, deepest', max(len(p) for k, p in nodes), 'rounds', rounds, 'open parts', sorted([p for p in parts if p[1] == '?'], reverse=True)[:4], '%.1fs' % (time.time()-t0)); break
    rounds += 1
    for k, p in bad: T[k].remove((p)); T[k] |= {p+(0,), p+(1,)}
