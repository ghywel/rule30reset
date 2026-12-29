"""claudeM5: explicit false three-tick histories for chosen weights, checked cell by cell (independent of the Lean).
Blocks of 16 cells; a block is white, 1101 (c = 0) or 1111 (c = 1) at offsets 5..8, and offset 8 gets the wrong child.
Two sets of blocks with equal sums are found by sorting all 2^n subsets, then every condition is tested on whole rows."""
import random, numpy as np
def size(k):
    global n, m
    n = k; m = 16 * n
size(20)
def F(r): return [(r[i-1] if i else 0) ^ (r[i] | (r[i+1] if i + 1 < m else 0)) for i in range(m)]
def legal(x, u):
    y = F(x)
    return all(x[i] or u[i] == y[i] for i in range(m)) and not any(x[i] and x[i+1] and u[i] and u[i+1] for i in range(m-1))
def find(W):
    G = [[w(16*b + 7 + q) for b in range(n)] for w in W for q in range(4)]
    idx = np.arange(1 << n, dtype=np.uint32); key = np.zeros(1 << n, dtype=np.uint64)
    for k, g in enumerate(G):
        s = np.zeros(1 << n, dtype=np.uint64)
        for b in range(n): s += ((idx >> np.uint32(b)) & np.uint32(1)).astype(np.uint64) * np.uint64(g[b])
        key = key * np.uint64(0x9E3779B97F4A7C15) + s
    o = np.argsort(key, kind='stable'); same = np.nonzero(key[o][1:] == key[o][:-1])[0]
    for t in same[:50]:
        a, b = int(o[t]), int(o[t+1])
        if all(sum(g[j] for j in range(n) if a >> j & 1) == sum(g[j] for j in range(n) if b >> j & 1) for g in G): return a, b, len(same)
def test(name, W):
    r = find(W)
    if r is None: print(f'{name}: no pair among 2^{n} subsets'); return
    a, b, pairs = r; x = [0]*m; ed = []
    for j in range(n):
        s = (a >> j & 1) - (b >> j & 1)
        if s: x[16*j+5] = x[16*j+6] = x[16*j+8] = 1; x[16*j+7] = int(s < 0); ed.append(16*j+8)
    y1, y2 = F(x), F(F(x)); y3 = F(y2); u = y1[:]
    for e in ed: u[e] ^= 1
    v = F(u); S = lambda w, r: sum(w(i) for i in range(m) if r[i])
    ok = dict(legal=legal(x, u) and legal(u, v) and legal(v, y3), wrong=u != y1 and v != y2,
              sums=all(S(w, u) == S(w, y1) and S(w, v) == S(w, y2) and S(w, y3) == S(w, F(v)) for w in W))
    print(f'{name}: {len(ed)} edited blocks of {n}, {ok}'); assert all(ok.values())
rng = random.Random(30); t = [[rng.randrange(h) for _ in range(16*26)] for h in (100, 10, 4, 4)]
test('count and first moment', [lambda i: 1, lambda i: i])
test('count and first moment in each class mod 3', [lambda i, c=c, d=d: (i % 3 == c) * i**d for c in range(3) for d in (0, 1)])
test('degrees 0, 1, 2', [lambda i, d=d: i**d for d in range(3)])
test('one random weight in 0..9', [lambda i: t[1][i]])
test('two random weights in 0..3', [lambda i: t[2][i], lambda i: t[3][i]])
test('one random weight in 0..99', [lambda i: t[0][i]])
test('control, weight 2^b on the edited cell of block b', [lambda i: 1 << (i // 16) if i % 16 == 8 else 0])
size(26)   # about 0.02 solutions expected at 20 blocks, about 10 at 26
test('one random weight in 0..99', [lambda i: t[0][i]])
