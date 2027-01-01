# Rows that heal: they agree with a periodic row e far to the west, and the first wrong cell runs east for ever.
# This goes beside S75 and is not part of it. Rule 30 alone, no kit code. About 20 seconds.  python3 healing.py
#
# 1. An exact upper bound for the mean speed of the first wrong cell on e, whatever stands to the east. A state is the phase
#    of e at the first wrong cell and the N cells from that cell on. Going back by one tick, the next state and two cells at the
#    eastern end fix the state before. So every history is a path in a finite graph, and its mean speed is at most the largest
#    mean of a cycle. We find a cycle with that mean and a potential that shows that no cycle does better.
# 2. Can a row heal for ever on e? By `fast_iff` its first wrong cell then has a mean speed of 5/4 or more. So after some tick its
#    states stay in one component of the graph that has a cycle of mean 5/4 or more. We keep only these components, make the
#    windows one cell longer, and repeat. If nothing is left, no row heals for ever.
# 3. Could a late row become exactly e in one tick? If not, a row that heals and is not yet e never becomes e.
# 4. Going back in time with random cells in the east: how many rows stay right far to the west?
import itertools, random
from fractions import Fraction

def tick(r):
    n = len(r); return tuple(r[i - 1] ^ (r[i] | r[(i + 1) % n]) for i in range(n))

def phases(word):
    """All rows of the history of e, each read from every cell, and the row before each of them."""
    e = tuple(map(int, word))
    while True:                                                            # first run until the row comes back
        seen = {e}; r = tick(e)
        while r not in seen and len(seen) < 5000: seen.add(r); r = tick(r)
        if r == e: break
        e = tick(e)
    before = {}
    for r in seen:
        for i in range(len(e)): s = r[i:] + r[:i]; before[tick(s)] = s
    return before

def back(before, r, w, a, b):
    """One tick back. r is the true row read from the first wrong cell on, w are the cells from there on. (a, b) are the two cells
    at the eastern end of the row before. Returns its first wrong cell q, its true row and its cells, or None if the row before
    is not right far to the west."""
    L = len(r); n = len(w); s = before[r]; y = {n - 1: a, n: b}; i = n - 1
    while True:
        y[i - 1] = (w[i] if i >= 0 else r[i % L]) ^ (y[i] | y[i + 1]); i -= 1
        if i < -1 and y[i] == s[i % L] and y[i + 1] == s[(i + 1) % L]: break      # two right cells: all cells farther west are right
        if i < -60 * L: return None
    q = next(j for j in range(i, n + 1) if y[j] != s[j % L])
    return q, s[q % L:] + s[:q % L], tuple(y[j] for j in range(q, n + 1))

def graph(word, n):
    before = phases(word); E = {}
    for r in before:
        for w in itertools.product((0, 1), repeat=n):
            if w[0] == r[0]: continue
            out = set()
            for a, b in itertools.product((0, 1), repeat=2):
                z = back(before, r, w, a, b)
                if z: assert z[0] <= 1; out.add(((z[1], z[2][:n]), -z[0]))   # the first wrong cell moved by -q in this tick
            E[r, w] = out
    return E

def exact(E):
    """The largest mean step of a cycle, with a proof of both directions."""
    V = dict.fromkeys(E, 0); arg = []
    for _ in range(200):
        W, A = {}, {}
        for s, out in E.items():
            W[s], A[s] = max(((d + V[u], (u, d)) for u, d in out if V[u] is not None), default=(None, None), key=lambda x: x[0])
        V = W; arg.append(A)
    s = max((k for k in V if V[k] is not None), key=V.get); path, steps = [s], []
    for A in reversed(arg): s, d = A[s]; path.append(s); steps.append(d)
    seen = {}
    for t in range(40, len(path)):
        if path[t] in seen: c = steps[seen[path[t]]:t]; break
        seen[path[t]] = t
    m = Fraction(sum(c), len(c)); P = dict.fromkeys(E, Fraction(0))       # P[s] >= d - m + P[u] on every edge: no cycle beats m
    for k in range(len(E) + 1):
        Q = {s: max([Fraction(0)] + [d - m + P[u] for u, d in out]) for s, out in E.items()}
        if Q == P: return m, c[::-1]
        P = Q
    return None, c

def components(E):
    """Strongly connected components with at least one edge inside, by two searches."""
    order, seen = [], set()
    for s0 in E:
        if s0 in seen: continue
        seen.add(s0); stack = [(s0, iter(E[s0]))]
        while stack:
            s, it = stack[-1]
            for u, d in it:
                if u not in seen: seen.add(u); stack.append((u, iter(E[u]))); break
            else: order.append(s); stack.pop()
    R = {s: [] for s in E}
    for s, out in E.items():
        for u, d in out: R[u].append(s)
    done = set()
    for s0 in reversed(order):
        if s0 in done: continue
        done.add(s0); comp = {s0}; todo = [s0]
        while todo:
            for u in R[todo.pop()]:
                if u not in done: done.add(u); comp.add(u); todo.append(u)
        if any(u in comp for s in comp for u, d in E[s]): yield comp

def karp(E, comp):
    """The largest mean of a cycle inside a component (Karp 1978)."""
    V = list(comp); n = len(V); D = [{V[0]: 0}]
    for _ in range(n):
        new = {}
        for s, x in D[-1].items():
            for u, d in E[s]:
                if u in comp and new.get(u, -10**9) < x + d: new[u] = x + d
        D.append(new)
    return max(min(Fraction(D[n][v] - D[k][v], n - k) for k in range(n) if v in D[k]) for v in D[n])

def deepen(word, n0, n1, least=Fraction(5, 4)):
    """Windows of n0, n0 + 1, ... cells. Returns the length at which nothing is left (or None), the speeds on the way and the sizes."""
    before = phases(word); keep = None; speeds = []; sizes = []
    for n in range(n0, n1 + 1):
        if keep is None: keep = {(r, w) for r in before for w in itertools.product((0, 1), repeat=n) if w[0] != r[0]}
        else: keep = {(r, w + (c,)) for r, w in keep for c in (0, 1)}
        E = {}
        for r, w in keep:
            out = set()
            for a, b in itertools.product((0, 1), repeat=2):
                z = back(before, r, w, a, b)
                if z and (z[1], z[2][:n]) in keep: out.add(((z[1], z[2][:n]), -z[0]))
            E[r, w] = out
        good = [(karp(E, c), c) for c in components(E)]; good = [(m, c) for m, c in good if m >= least]
        sizes.append(len(keep)); keep = set().union(*(c for m, c in good))
        if not keep: return n, speeds, sizes
        m = max(m for m, c in good)
        if not speeds or speeds[-1][1] != m: speeds.append((n, m))
    return None, speeds, sizes

def merging(word):
    """Cells at which a row y that is a late row of e farther west can first differ from it and still have the same next row."""
    before = phases(word); out = []
    for e in before:                                                       # does y differ first at cell 0 of e?
        L = len(e); S = {(e[-1], 1 - e[0])} if e[-1] else set()            # a white cell -1 would pass the difference on
        for i in range(5 * L):                                             # only 4 L states, so a tail of this length goes on for ever
            S = {(v, w) for u, v in S for w in (0, 1) if (v | w) == (e[i % L] | e[(i + 1) % L]) ^ e[(i - 1) % L] ^ u}
        if S: out.append(e)
    return out

ok = True
def check(name, good, more=""):
    global ok; ok &= bool(good); print("ok  " if good else "FAIL", name + (f": {more}" if more != "" else ""), flush=True)

WANT = {("1000", 6): Fraction(-1, 2), ("11100", 6): Fraction(-1, 3), ("11100000", 8): Fraction(19, 5), ("1011100000", 7): Fraction(6)}
for (word, n), want in WANT.items():
    m, c = exact(graph(word, n))
    check(f"{word}: mean speed of the first wrong cell at most {want} to the east, whatever stands farther east", m == want, f"attained by windows of {n} cells with steps {c}")

for word, n0, n1 in (("1000", 5, 8), ("11100", 5, 8), ("11100000", 6, 62), ("1011100000", 6, 40)):
    n, speeds, sizes = deepen(word, n0, n1)
    text = ", ".join(f"{m} from {k} cells on" for k, m in speeds)
    if word == "1011100000": check(f"{word}: rows can heal for ever as far as windows of {n1} cells can tell", n is None and speeds[-1][1] == 6, f"largest mean speed {text}")
    else: check(f"{word}: no row heals for ever", n is not None, f"nothing is left at windows of {n} cells" + (f"; largest mean speed {text}; at most {max(sizes[1:])} states after the first round" if speeds else ""))
check("no late row of these backgrounds has a second row before its next row that is the same farther west", not any(merging(w) for w in ("0", "1000", "11100", "11100000", "1011100000")))

def survivors(word, pick, go, crowd, runs, W=60):
    """Go back `pick` ticks and keep a crowd of rows that are right far to the west. Then go on for `go` ticks with random cells in
    the east and no selection. Returns after how many ticks each of the single runs stops (go = it never did)."""
    before = phases(word); rows = list(before); pop = []
    for _ in range(crowd):
        r = random.choice(rows); pop.append((r, (1 - r[0],) + tuple(random.randrange(2) for _ in range(W - 1))))
    for _ in range(pick):
        new = [(z[1], z[2][:W]) for r, w in pop for a in (0, 1) for b in (0, 1) for z in [back(before, r, w, a, b)] if z]
        random.shuffle(new); pop = new[:crowd]
        if not pop: return None
    ends = []
    for _ in range(runs):
        r, w = random.choice(pop); k = 0
        while k < go:
            z = back(before, r, w, random.randrange(2), random.randrange(2))
            if not z: break
            r, w = z[1], z[2][:W]; k += 1
        ends.append(k)
    return ends

random.seed(3)
e10 = survivors("1011100000", 40, 100, 60, 300)
check("1011100000: every run goes on without any selection", e10 is not None and min(e10) == 100, f"{len(e10)} runs of 100 ticks")
check("11100000: a crowd of 1,000 rows dies within 60 ticks, even with selection", survivors("11100000", 60, 1, 1000, 1) is None)
print("all checks passed" if ok else "A CHECK FAILED")
