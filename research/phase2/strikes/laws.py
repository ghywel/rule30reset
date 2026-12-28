"""Exact laws of the strikes (4-connected black clusters), tested.
1. In a black cell's left neighbour and the cell below it, exactly one is black.
2. So each cluster of the first T rows is a tree, and there are as many clusters as black runs in row T.
3. Seal: replace every cell to the right of a black cell by random ones. Everything on or to the left of the
   strike that leaves that cell is unchanged for ever. Also compares the sharper healing front of
   Rule30HealingBound (stay on black, one step left on white)."""
import random
random.seed(5)
def step(r): return [ (r[i-1] if i else 0) ^ (r[i] | (r[i+1] if i+1 < len(r) else 0)) for i in range(len(r)) ]
def seed(T):
    W = 2*T+3; r = [0]*W; r[T+1] = 1; g = [r]
    for _ in range(T): r = step(r); g.append(r)
    return g
g = seed(600); W = len(g[0]); bad = 0
for t in range(600):
    for x in range(1, W):
        if g[t][x]: bad += (g[t][x-1] + g[t+1][x]) != 1
print("law 1, exceptions in 600 rows:", bad)
runs = lambda r: sum(r[i] and not r[i-1] for i in range(1, len(r)))
def clusters(T):
    cells = {(t, x) for t in range(T+1) for x in range(W) if g[t][x]}; edges = 0; n = 0; left = set(cells)
    for t, x in cells: edges += ((t, x-1) in cells) + ((t+1, x) in cells)
    while left:
        n += 1; st = [left.pop()]
        while st:
            t, x = st.pop()
            for q in ((t, x-1), (t, x+1), (t-1, x), (t+1, x)):
                if q in left: left.remove(q); st.append(q)
    return len(cells), edges, n
for T in (50, 100, 200, 400):
    c, e, n = clusters(T); print(f"T={T}: cells {c}, joins {e}, clusters {n}, cells-joins {c-e}, black runs in row T {runs(g[T])}")
# 3. seal on random rows
N = 1200; steps = 500; fails = 0; strike_v = []; heal_v = []; dmg_v = []
for trial in range(60):
    a = [random.getrandbits(1) for _ in range(N)]; p = N-200
    while not a[p]: p -= 1
    b = a[:p+1] + [random.getrandbits(1) for _ in range(N-p-1)]
    s = h = p; first = None
    for t in range(steps):
        while a[s-1]: s -= 1          # slide to the left end of the black run
        if a[:s+1] != b[:s+1] or a[:h+1] != b[:h+1]: fails += 1
        h -= not a[h]
        a, b = step(a), step(b)       # the strike's next cell is directly below
        a[-1] = b[-1] = 0
        assert a[s]
    d = next((i for i in range(N) if a[i] != b[i]), None)
    strike_v.append((p-s)/steps); heal_v.append((p-h)/steps)
    if d is not None: dmg_v.append((p-d)/steps)
m = lambda v: sum(v)/len(v)
print("seal failures:", fails, "| mean speed west: strike %.3f, healing front %.3f, actual first difference %.3f" % (m(strike_v), m(heal_v), m(dmg_v)))
