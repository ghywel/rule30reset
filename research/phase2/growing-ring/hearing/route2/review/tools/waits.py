"""python3 waits.py ADDITIONS T [COLUMNS PER TICK]: can any right side keep the front off a swept lane for T ticks?
One solver query for every starting place. A front that leaves the window on the right counts as waiting,
so an empty answer needs no bound on its speed. Every refutation is written down and checked by drat-trim."""
import subprocess, sys, tempfile, os, time
from multiprocessing import Pool

u, T, R = sys.argv[1], int(sys.argv[2]), 0
per = int(sys.argv[3]) if len(sys.argv) > 3 else 4
R = per * T + 30
m = len(u)
a, b = (1,) * m, tuple(map(int, u))          # lane 0 is black, lane 1 the additions
L, first = [], (a, b)
while True:
    L.append(a)
    a, b = b, tuple(a[(t + 1) % m] ^ (b[t] | a[t]) for t in range(m))
    if (a, b) == first:
        break
n = len(L)
white = {k for k in range(n) if not any(L[k])}


def clauses(k, tau):
    """The first disagreement stands at column 0 at tick 0, on lane k at phase tau."""
    cell = lambda t, i: L[(k - t - i) % n][(tau + t) % m]
    name, out = {}, []
    x = lambda t, i: bool(cell(t, i)) if i < -t else name.setdefault((0, t, i), len(name) + 1)
    p = lambda t, i: True if i < -t or (t == 0 and i < 0) else name.setdefault((1, t, i), len(name) + 1)
    no = lambda l: (not l) if isinstance(l, bool) else -l

    def add(*ls):
        if True not in [l for l in ls if isinstance(l, bool)]:
            out.append([l for l in ls if not isinstance(l, bool)])
    add(no(x(0, 0)) if cell(0, 0) else x(0, 0))
    for t in range(T):                       # the rule, for both values of the western cell
        for i in range(-t - 1, R - t):
            l, c, r, y = x(t, i - 1), x(t, i), x(t, i + 1), x(t + 1, i)
            add(no(l), no(c), no(y)); add(no(l), no(r), no(y)); add(no(l), c, r, y)
            add(l, no(c), y); add(l, no(r), y); add(l, c, r, no(y))
    for t in range(T + 1):                   # p(t,i): agreement through column i
        for i in range(-t, R - t + 1):
            q = x(t, i) if cell(t, i) else no(x(t, i))
            w, z = p(t, i - 1), p(t, i)
            add(no(z), w); add(no(z), q); add(no(w), no(q), z)
            if (k - t - i + 1) % n in white:
                add(no(w), q)                # the front is not on a lane that is swept
    return len(name), out


def solve(view):
    k, tau = view
    nv, cl = clauses(k, tau)
    with tempfile.TemporaryDirectory() as d:
        cnf, proof = os.path.join(d, "a.cnf"), os.path.join(d, "a.drat")
        with open(cnf, "w") as f:
            f.write("p cnf %d %d\n" % (nv, len(cl)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cl))
        r = subprocess.run(["cadical", "-q", cnf, proof], capture_output=True, text=True).stdout
        if "s SATISFIABLE" in r:
            return view, "waits"
        assert "s UNSATISFIABLE" in r
        v = subprocess.run(["drat-trim", cnf, proof, "-t", "100000"], capture_output=True, text=True).stdout
        return view, "none, checked" if "s VERIFIED" in v else "none, NOT CHECKED"


if __name__ == "__main__":
    start = time.time()
    views = [(k, tau) for k in range(n) for tau in range(m) if (k + 1) % n not in white]
    with Pool(8) as pool:
        res = pool.map(solve, views, chunksize=1)
    for s in sorted({r for _, r in res}):
        print("additions", u, "ticks", T, "columns", R, "|", s + ":", sum(r == s for _, r in res), "of", len(views), "places", flush=True)
    print("%.0f s" % (time.time() - start))
