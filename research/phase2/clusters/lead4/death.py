"""Lead 4, bounded clusters: survival of single-cluster starts under G = F o F.
D(x) = number of G steps before the first even value. (4^k - 1)/3 and (2^(2k+1) + 1)/3 have one carry
cluster; the first survives exactly k steps. Then, for each width w, the longest survival among all odd
single-cluster x of that width."""
def F(x): return (x >> 1) ^ (x | (x << 1))
def K(x): return x ^ (x & ((x >> 1) | (x >> 2)))
def D(x, cap=10 ** 4):
    s = 0
    while x % 2 == 1:
        x = F(F(x)); s += 1
        if s > cap: return None
    return s
pc = lambda v: bin(v).count('1')
assert all(pc(K((4 ** k - 1) // 3)) == 1 and pc(K((2 ** (2 * k + 1) + 1) // 3)) == 1 for k in range(1, 40))
print("(4^k-1)/3, k = 1..30, survival:", [D((4 ** k - 1) // 3) for k in range(1, 31)])
print("(2^(2k+1)+1)/3, k = 1..30, survival:", [D((2 ** (2 * k + 1) + 1) // 3) for k in range(1, 31)])
def gen(prefix, w):
    if len(prefix) == w:
        yield prefix; return
    for c in '01':
        if c == '0' and prefix[-1] == '0': continue
        yield from gen(prefix + c, w)
print("width, odd single-cluster starts, longest survival, a start that reaches it")
for w in range(2, 25):
    best = (-1, 0); n = 0
    for s in gen('1', w):
        if s[-1] != '1': continue
        x = int(s, 2); d = D(x); n += 1
        if d is None or d > best[0]: best = (d, x)
    print(w, n, best[0], format(best[1], 'b'))
