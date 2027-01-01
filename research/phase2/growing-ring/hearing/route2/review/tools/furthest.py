"""furthest.py ROW T [SECONDS]: how far east can the first disagreement with the background of ROW be after T ticks, over
all right sides and all places? One solver per place, the bound raised by assumptions. Only the cells that matter are used."""
import sys, time
from multiprocessing import Pool
from pysat.solvers import Cadical153
row = tuple(map(int, sys.argv[1])); T = int(sys.argv[2]); LIM = float(sys.argv[3]) if len(sys.argv) > 3 else 50
n = len(row); step = lambda r: tuple(r[i-1] ^ (r[i] | r[(i+1) % n]) for i in range(n))
R = [row]
while step(R[-1]) != row: R.append(step(R[-1]))
P = len(R); bg = lambda t, i: R[t % P][i % n]
places = {}
for a in range(P):
    for b in range(n): places.setdefault(tuple(R[a][(b+j) % n] for j in range(n)), (a, b))
t0 = time.time()
def ask(pl):
    """the largest c in [-T, HI] with a right side whose first disagreement at tick T is at c or further east"""
    a, b = pl; HI = 12; s = Cadical153(); nv = 0; V = {}
    def new():
        nonlocal nv; nv += 1; return nv
    one = new(); s.add_clause([one])
    for i in range(0, HI+T+1): V[0, i] = new()
    s.add_clause([-V[0, 0] if bg(a, b) else V[0, 0]])
    lit = lambda t, i: V[t, i] if i >= -t else (one if bg(a+t, b+i) else -one)
    for t in range(T):
        for i in range(-t-1, HI+T-t):
            l, m, r = lit(t, i-1), lit(t, i), lit(t, i+1); y = V[t+1, i] = new()
            # y = l xor (m or r)
            for L in (0, 1):
                q = -l if L else l
                s.add_clause([q, -m, -y if L else y]); s.add_clause([q, -r, -y if L else y]); s.add_clause([q, m, r, y if L else -y])
    # same(c): cells -T..c-1 agree at tick T
    best = None; prev = None; agree = {}
    for c in range(-T+1, HI+1):
        w = new(); i = c-1; x = V[T, i]; s.add_clause([-w, x if bg(a+T, b+i) else -x])
        if prev: s.add_clause([-w, prev])
        prev = w; agree[c] = w
    lo, hi = -T, HI+1                       # lo reachable, hi not known reachable
    while hi-lo > 1:
        if time.time()-t0 > LIM: return pl, lo, hi
        m = lo+1 if hi-lo < 4 else (lo+hi)//2
        if s.solve(assumptions=[agree[m]]):
            X = set(v for v in s.get_model() if v > 0); c = m
            while c < HI and (V[T, c] in X) == bool(bg(a+T, b+c)): c += 1
            lo = max(m, c)
        else: hi = m
    return pl, lo, hi
if __name__ == '__main__':
    with Pool(8) as p: out = p.map(ask, list(places.values()), chunksize=1)
    open_ = sum(1 for _, l, h in out if h-l > 1)
    print('%s ticks %d places %d: furthest %d, nearest of the maxima %d, undecided %d, places that can be at 0 or further: %d  (%.0f s)' %
      (sys.argv[1], T, len(out), max(l for _, l, _ in out), min(l for _, l, _ in out), open_, sum(l >= 0 for _, l, _ in out), time.time()-t0))
