"""tables.py ROW UNIT LEAD OUT.json: the smallest table found for the background of the periodic ROW (read west to east).
Leaves: east n (moves east for now, with credit n) or west n (moves west from here on). For a tick that moves the first disagreement
j-1 cells east:  east n -> east n' needs UNIT*j+n >= UNIT+LEAD+n';  east -> west is free;  west n -> west n' needs UNIT*j+n'+1 <= UNIT+n."""
import sys, json
row = tuple(map(int, sys.argv[1])); u, lead = int(sys.argv[2]), int(sys.argv[3]); n = len(row)
step = lambda r: tuple(r[i-1] ^ (r[i] | r[(i+1) % n]) for i in range(n))
rows = [row]
while step(rows[-1]) != row: rows.append(step(rows[-1]))
P = len(rows)
shape = {tuple(rows[t][(i+j) % n] for j in range(n)) for t in range(P) for i in range(n)}
N = len(shape); west = N//n if N > 1 else 1
def word(tick):
    w = [None]*N
    for t in range(P):
        for i in range(n):
            k = (tick*t-west*i) % N
            if w[k] is None: w[k] = rows[t][i]
            elif w[k] != rows[t][i]: return None
    return w if None not in w else None
tick, w = next((c, word(c)) for c in range(N) if word(c))
bit = lambda k: w[k % N]
assert all(bit(k+tick) == bit(k+west) ^ (bit(k) | bit(k-west)) for k in range(N))
T = {k: {()} for k in range(N)}
def leaf_of(k, s):
    for m in range(len(s)+1):
        if s[:m] in T[k]: return s[:m]
    return None
memo = {}
def after(k, s):
    if (k, s) in memo: return memo[k, s]
    x = [bit(k+2*west), bit(k+west), 1-bit(k)]+list(s); q = k+west+tick; r = None
    for j in range(len(x)-2):
        if x[j] ^ (x[j+1] | x[j+2]) != bit(q): r = (j, q % N, tuple(x[i] ^ (x[i+1] | x[i+2]) for i in range(j+1, len(x)-2))); break
        q -= west
    memo[k, s] = r; return r
def trans(k, p):
    out = set(); st = [p]; deep = 0
    while st:
        s = st.pop(); deep = max(deep, len(s)-len(p)); assert deep < 50
        r = after(k, s)
        if r:
            l = leaf_of(r[1], r[2])
            if l is not None: out.add((r[0], (r[1], l))); continue
        st += [s+(0,), s+(1,)]
    return out, deep
def sccs(G):
    idx = {}; low = {}; on = set(); st = []; res = []; c = [0]
    for root in G:
        if root in idx: continue
        work = [(root, iter(G[root]))]; idx[root] = low[root] = c[0]; c[0] += 1; st.append(root); on.add(root)
        while work:
            v, it = work[-1]; adv = False
            for _, x in it:
                if x not in idx: idx[x] = low[x] = c[0]; c[0] += 1; st.append(x); on.add(x); work.append((x, iter(G[x]))); adv = True; break
                if x in on: low[v] = min(low[v], idx[x])
            if adv: continue
            work.pop()
            if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == idx[v]:
                comp = []
                while True:
                    x = st.pop(); on.discard(x); comp.append(x)
                    if x == v: break
                res.append(comp)
    return res
def longest(S, G, f):
    """largest total of f over walks inside S: values, or a cycle with a positive total"""
    d = {v: 0 for v in S}; par = {}
    for _ in range(len(S)+1):
        ch = None
        for v in S:
            for j, x in G[v]:
                if x in d and f(j)+d[x] > d[v]: d[v] = f(j)+d[x]; par[v] = x; ch = v
        if ch is None: return d, None
    v = ch
    for _ in range(len(S)): v = par[v]
    cyc = [v]; x = par[v]
    while x != v: cyc.append(x); x = par[x]
    return None, cyc
fe = lambda j: u+lead-u*j; fw = lambda j: u*j+1-u
def solve():
    nodes = [(k, p) for k in T for p in T[k]]; G = {v: list(trans(*v)[0]) for v in nodes}; comps = sccs(G); kind = {}; bad = set()
    for c in comps:                          # successors first
        S = set(c); loop = any(x in S for v in c for _, x in G[v]); succ = {kind[x] for v in c for _, x in G[v] if x not in S}
        if not loop: kind[c[0]] = 'E' if 'E' in succ else 'W'; continue
        e = longest(c, G, fe)[1]; o = longest(c, G, fw)[1]
        if e and o: bad |= set(e) | set(o)
        k = 'E' if o else 'W'
        if k == 'W' and 'E' in succ: k = 'E' if not e else '?'
        for v in c: kind[v] = k
    if bad: return None, bad
    if '?' in kind.values(): return None, {v for v in kind if kind[v] == '?'}
    val = {}
    for k, f in (('E', fe), ('W', fw)):
        d, c = longest([v for v in nodes if kind[v] == k], G, f)
        if c: return None, set(c)
        val.update({v: (k, x) for v, x in d.items()})
    return val, None
while True:
    val, bad = solve()
    if val: break
    for k, p in bad: T[k].remove(p); T[k] |= {p+(0,), p+(1,)}
    assert sum(map(len, T.values())) < 3000
n0 = len(val); ch = True
while ch:
    ch = False
    for k in T:
        for p in sorted({q[:-1] for q in T[k] if q}, key=len, reverse=True):
            a, b = p+(0,), p+(1,)
            if a in T[k] and b in T[k]:
                T[k] -= {a, b}; T[k].add(p); v2 = solve()[0]
                if v2: ch = True; val = v2
                else: T[k].remove(p); T[k] |= {a, b}
val = solve()[0]; deep = max(trans(*v)[1] for v in val)
big = {c: max([x for k, x in val.values() if k == c], default=0) for c in 'EW'}
print('%-28s ticks %3d size %3d west %2d tick %3d unit %2d lead %2d leaves %3d -> %3d, slack %3d drop %3d, deepest %d, cells read beyond %d' % (sys.argv[1], P, N, west, tick, u, lead, n0, len(val), big['E'], big['W'], max(len(p) for k, p in val), deep), flush=True)
json.dump({'row': sys.argv[1], 'N': N, 'west': west, 'tick': tick, 'word': sum(b << k for k, b in enumerate(w)), 'unit': u, 'lead': lead, 'deep': deep,
  'T': {k: [(''.join(map(str, p)),)+val[k, p] for p in sorted(T[k])] for k in T}}, open(sys.argv[4], 'w'))
