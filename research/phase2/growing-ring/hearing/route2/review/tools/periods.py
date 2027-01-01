"""periods.py N...: every row of spatial period N, disturbed from column 0 on, run from the rule alone.
(1) any right side: twelve random ones a row; where is the first disagreement after T ticks?
(2) finite changes: random ones of at most 24 cells. Nothing here uses the tables of the proof."""
import random, sys
def low(x): return (x & -x).bit_length()-1
def run(n, T=240, sides=4, seed=1, rows=None):
    rnd = random.Random(seed*1000+n); east = 14*T; L = 2*T+40+east; o = 2*T+20; M = (1 << L)-1
    def spread(r): return sum(((r >> ((i-o) % n)) & 1) << i for i in range(L))
    step = lambda x: ((x << 1) ^ (x | (x >> 1))) & M
    A = {'west': 0, 'gone': 0, 'east': 0, 'near': 0}; F = {'west': 0, 'constant': 0, 'other': 0}; worst = -10**9
    all_rows = range(1 << n) if rows is None else [rnd.randrange(1 << n) for _ in range(rows)]
    unit = [1 << k for k in range(0)]
    base = [sum(1 << i for i in range(k, L, n)) for k in range(n)]
    for r in all_rows:
        e0 = 0
        for k in range(n):
            if (r >> ((k-o) % n)) & 1: e0 |= base[k]
        E = [e0]
        for _ in range(T): E.append(step(E[-1]))
        checker = any(((x ^ (x >> 1)) >> (o-T)) & ((1 << T)-1) == (1 << T)-1 for x in E[:60])
        for _ in range(sides):
            x = (e0 & ((1 << o)-1)) | (rnd.getrandbits(L-o) << o)
            for t in range(T): x = step(x)
            d = x ^ E[T]; d &= (1 << (L-T))-1
            if d == 0: A['gone'] += 1; continue
            p = low(d)-o
            A['west' if p < -T//4 else 'east' if p > T//6 else 'near'] += 1
        for _ in range(sides):
            w = rnd.randint(1, 24); ch = rnd.getrandbits(w) | 1; x = e0 ^ (ch << o); hist = []
            for t in range(T):
                x = step(x)
                if t >= T-9: hist.append(x)
            d = x ^ E[T]; p = low(d)-o if d else 10**9
            if checker:
                # columns -20 to 20 must be the constant columns of the checkerboard by now
                c = [(h >> (o-20)) & ((1 << 41)-1) for h in hist]
                F['constant' if len(set(c)) == 1 and p > 20 else 'other'] += 1
            else:
                F['west' if p <= 24-T//4 else 'other'] += 1; worst = max(worst, p)
    return n, len(all_rows), A, F, worst
if __name__ == '__main__':
    for a in sys.argv[1:]:
        n = int(a); k = None if n <= 10 else 700
        n, m, A, F, w = run(n, sides=12 if n < 7 else 4, rows=k)
        print('period %2d, %4d rows | any right side: first disagreement far west %d, far east %d, out of sight %d, near %d | finite: west %d, constant columns %d, neither %d (last place %d)' % (n, m, A['west'], A['east'], A['gone'], A['near'], F['west'], F['constant'], F['other'], w), flush=True)
