"""speeds.py ROW...: smallest and largest mean step of each strongly connected part, and whether a westward part can lead east."""
import sys, subprocess, json, io, contextlib
from fractions import Fraction as F
src = open('definite.py').read().split("t0 = time.time(); rounds = 0")[0]
def howard(comp, G, sign):
    """extreme cycle mean by Karp on one strongly connected part"""
    S = {v: i for i, v in enumerate(comp)}; n = len(comp); INF = None
    ed = [(S[v], S[u], sign*w) for v in comp for w, u in G[v] if u in S]
    D = [[None]*n for _ in range(n+1)]; D[0][0] = 0
    for k in range(1, n+1):
        for a, b, w in ed:
            if D[k-1][a] is not None and (D[k][b] is None or D[k-1][a]+w < D[k][b]): D[k][b] = D[k-1][a]+w
    best = None
    for v in range(n):
        if D[n][v] is None: continue
        m = max(F(D[n][v]-D[k][v], n-k) for k in range(n) if D[k][v] is not None)
        best = m if best is None else min(best, m)
    return sign*best
for row in sys.argv[1:]:
    g = {}; sys_argv = sys.argv; sys.argv = ['definite.py', row, '30', '1', '1']; exec(src, g); sys.argv = sys_argv
    d = json.load(open('def_%s.json' % row)); T = {k: set() for k in range(g['N'])}
    for k, p in d['leaves']: T[k].add(tuple(map(int, p)))
    g['T'].clear(); g['T'].update(T); g['leaf_of'].__globals__['T'] = g['T']
    nodes = [(k, p) for k in T for p in T[k]]; G = {v: [(j, (k2, l)) for j, k2, l in g['trans'](*v)[0]] for v in nodes}
    parts = []; kind = {}
    for c in g['sccs'](G):
        S = set(c)
        if any(u in S for v in c for _, u in G[v]):
            lo, hi = howard(c, G, 1), howard(c, G, -1); parts.append((lo, hi, len(c)))
            for v in c: kind[v] = 'E' if lo > 0 else 'W'
    # can a westward part lead to an eastward one?
    st = [v for v in kind if kind[v] == 'W']; seen = set(st)
    while st:
        v = st.pop()
        for _, u in G[v]:
            if u not in seen: seen.add(u); st.append(u)
    back = any(kind.get(v) == 'E' for v in seen)
    print('%-28s ticks %3d places %3d leaves %3d | parts (slowest..fastest step a tick, windows):' % (row, g['P'], g['N'], len(nodes)), ', '.join('%s..%s (%d)' % p if p[0] != p[1] else '%s (%d)' % (p[0], p[2]) for p in sorted(parts)), '| a westward front can turn east:', back)
