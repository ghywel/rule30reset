# claudeM5: numerical checks of gptM5's mahler-wheels.md sections 2, 4 and 5 on the pure orbit 3^t.
import random
from collections import defaultdict
def nega(x, n):  # lowest n base -2 digits of x
    d = []
    for _ in range(n):
        r = x % 2; d.append(r); x = (x - r) // -2
    return d
# Section 2: one step of tripling versus Rule 30 on the same base -2 row.
def compare(a):  # a: digits, lowest first; returns mismatch list for pure triple vs rule 30
    n = len(a); d = 0; out = []
    for j in range(n):
        u = 3 * a[j] - d; b = u % 2; d = u // 2
        r = a[j] ^ ((a[j-1] if j >= 1 else 0) | (a[j-2] if j >= 2 else 0))
        out.append(b != r)
    return out
random.seed(30); L = 4000; tot = mis = 0
for _ in range(200):
    a = [random.getrandbits(1) for _ in range(L)] + [0] * 8
    o = compare(a); seg = o[40:L-40]; tot += len(seg); mis += sum(seg)
print(f'S2 fair rows: mismatch rate {mis/tot:.5f} (7/36 = {7/36:.5f}) over {tot} digits')
# Section 2, deterministic version: depth j over a full cycle 2^(j-2) of 3^t.
for j in (8, 10, 12, 14):
    cyc = 2 ** (j - 2); m = 0
    for t in range(j + 5, j + 5 + cyc):
        a = nega(pow(3, t, 2 ** (j + 3)), j + 1)
        m += compare(a)[j]
    print(f'S2 powers of 3: depth {j}, full cycle {cyc}: mismatch rate {m/cyc:.5f}')
# Section 4: at most two K histories per adjacent pair word, both readings, centre pair (t, t+1).
T = 3000
def signed_N(x, t):  # sum_{k>=t} d_k (-2)^(k-t) for x = 3^t
    n = x.bit_length() + 4; d = nega(x, n)
    return sum(d[k] * (-2) ** (k - t) for k in range(t, n)), d
ordN = [3 ** t >> t for t in range(T + 2)]
sg = [signed_N(3 ** t, t) for t in range(T + 2)]
sgN = [s[0] for s in sg]
for name, N, sig in (('ordinary', ordN, 1), ('signed', sgN, -1)):
    pair = [N[t] % 4 for t in range(T + 2)]
    K = [2 * N[t + 1] - 3 * sig * N[t] for t in range(T + 1)]
    worst = 0
    for k in (4, 8, 12, 16):
        hist = defaultdict(set)
        for s in range(10, T - k):
            hist[tuple(pair[s:s + k + 1])].add(tuple(K[s:s + k]))
        worst = max(worst, max(len(v) for v in hist.values()))
    print(f'S4 {name}: most K histories per pair word (k = 4..16, t < {T}): {worst}')
# Section 5: at most 2k+2 nearest-integer T words per joint (m, d) word and start parity.
Lr = [(3 ** t * 2 + 2 ** t) // (2 ** (t + 1)) for t in range(T + 2)]   # floor(x + 1/2)
Tw = [2 * Lr[t + 1] - 3 * Lr[t] for t in range(T + 1)]
m = [ordN[t] % 2 for t in range(T + 2)]
dd = [sg[t][1][t] for t in range(T + 2)]
ok = True
for k in (4, 8, 12, 16, 20):
    words = defaultdict(set)
    for s in range(10, T - k - 1):
        words[(s % 2, tuple(zip(m[s:s + k], dd[s:s + k])))].add(tuple(Tw[s:s + k]))
    w = max(len(v) for v in words.values()); ok &= w <= 2 * k + 2
    print(f'S5 k = {k}: most T words per joint word and parity {w} (bound {2*k+2})')
print('S5 bound holds' if ok else 'S5 bound FAILS')
