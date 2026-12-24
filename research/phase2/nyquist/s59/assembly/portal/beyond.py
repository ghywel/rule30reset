"""claudeM5 (S59 packet b): test strip_window, rest_period and period_beyond by direct simulation, on the seed and random rows.
The count is summed along the rays, not taken from the identity."""
import random
T = 900
def run(cells):
    off = T+4; m = (1 << (len(cells)+2*T+8))-1; x = sum(b << (off+i) for i, b in enumerate(cells)); R = [x]
    for _ in range(T): x = ((x << 1) ^ (x | (x >> 1))) & m; R.append(x)
    return lambda t, p: (R[t] >> (off+p)) & 1
def check(cells, label):
    b = run(cells); wheel = lambda j, t: b(t, j-t)
    d = lambda t, p: (2*b(t, p-1)-1)*(1 if not b(t, p) and not b(t, p+1) else 0)
    q = lambda J, c, t: sum((-1)**k*d(t-1-k, c-k) for k in range(max(0, (t+c-J)//2)))
    out = []
    for c in (-3, 0, 4):
        # strip between the doublings at 7 (p = 2) and 28 (p = 4): |sum over any window| <= (2+4+2)/2 = 4
        tot = [0]
        for t in range(150, 500): tot.append(tot[-1]+q(7, c, t)-q(28, c, t))
        strip = max(tot)-min(tot); assert strip <= 4, (label, c, strip)
        for J in range(12):                                        # every cut, doubling or not
            P = next(P for P in (2, 4, 8, 16) if all(wheel(j, t+P) == wheel(j, t) for j in (J, J+1) for t in range(60, 300)))
            rest = [2*b(t, c)-1-2*q(J, c, t) for t in range(150, 330)]
            assert all(rest[i+2*P] == rest[i] for i in range(len(rest)-2*P)), (label, c, J)
            for h in (2*P, 4*P, 6*P):                              # same mismatch ticks for the column and the count
                assert all((b(t+h, c) == b(t, c)) == (q(J, c, t+h) == q(J, c, t)) for t in range(150, 250)), (label, c, J, h)
        out.append(strip)
    print(label, 'largest strip sums over windows in columns -3, 0, 4:', out, 'bound 4; rests repeat and mismatches agree at cuts 0 to 11')
check([1], 'seed')
random.seed(59)
for k in range(5): check([1]+[random.getrandbits(1) for _ in range(random.randint(3, 40))], 'row %d' % k)
