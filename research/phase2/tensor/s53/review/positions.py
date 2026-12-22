"""claudeM5: independent read of edge_by_age, locations_iff and first_edge_count (R357), from the statements only.
usage: python3 -I positions.py TICKS (6 takes 1 s, 8 takes 18 s)
Dying rows are built one predecessor at a time and then confirmed by forward rings. Everything about edges is
found by the forward rule on finite windows, trying every filling."""
import itertools, sys
R = lambda a, b, c: a ^ (b | c)
step = lambda r: tuple(R(r[i-1], r[i], r[i+1]) for i in range(1, len(r)-1))
ring = lambda w: tuple(R(w[i-1], w[i], w[(i+1) % len(w)]) for i in range(len(w)))
reach = lambda t: 0 if t == 0 else 1 if t == 1 else 6*2**(t-2)-5
def least(w): return next(w[:p] for p in range(1, len(w)+1) if len(w) % p == 0 and w[:p]*(len(w)//p) == w)
def rows(t):
    if t == 0: return {(0,)}
    level = {(1,)}                                        # the row before the first white one is black
    for _ in range(t-1):
        new = set()
        for w in level:
            for m in (1, 2, 3):
                v = w*m; n = len(v)
                for a, b in itertools.product((0, 1), repeat=2):   # cells n-1 and 0; fill westwards by trying both
                    u = {n-1: a, 0: b}
                    for i in range(n-1, 0, -1):            # output at i fixes cell i-1
                        c = next(q for q in (0, 1) if R(q, u[i], u[(i+1) % n]) == v[i])
                        if i-1 in u and u[i-1] != c: break
                        u[i-1] = c
                    else:
                        z = tuple(u[i] for i in range(n))
                        if ring(z) == v: new.add(least(z))
        level = {x for x in new}
    for x in level:                                         # forward confirmation of the first white date
        r = x
        for s in range(t): assert any(r); r = ring(r)
        assert not any(r)
    return level
def places(x, t, d):
    p = len(x); found = {}; live = [(1 - x[d % p],)]
    pre = tuple(x[i % p] for i in range(d-2*t, d))
    # cells of the row at t west of d-t are white, by locality and the date; test each new cell as its cone closes
    while live:
        nxt = []
        for tail in live:
            r = (pre + tail)[-(2*t+1):]
            for _ in range(t): r = step(r)
            e = d + len(tail) - 1 - t
            if r[0]: found.setdefault(e, set()).add(tail)
            else: nxt += [tail+(0,), tail+(1,)]
        live = nxt
    return found
def locations(t, w, b):                                    # the Lean definition, transcribed
    def output(w, b):
        r = tuple(reversed(w)) + (b,)
        for _ in range(t): r = step(r)
        return r[0]
    push = lambda w, b: ((b,) + w)[:2*t]
    layer, out = {(w, 1-b)}, []                            # accept h: a white path of length h, then black
    for h in range(t + reach(t) + 1):
        if any(output(*q) for q in layer): out.append(h - t)
        layer = {(push(w, b), c) for w, b in layer if not output(w, b) for c in (0, 1)}
    return out

for t in range(int(sys.argv[1]) + 1):
    halves, top, phases = set(), None, 0
    X = rows(t)
    for x in X:
        p = len(x)
        for d in range(p):
            f = places(x, t, d); es = sorted(e - d for e in f); phases += 1
            assert -t <= min(es) and max(es) <= reach(t), (t, x, d, es)
            assert t == 0 or max(es) <= 2*p*t
            top = max(es) if top is None else max(top, max(es))
            for u in range(t, t+3):                         # the first date and two later ones
                w = tuple(x[(d-1-i) % p] for i in range(2*u))
                assert locations(u, w, x[d % p]) == [q-(u-t) for q in es], (t, u, x, d)
            for e, tails in f.items():
                for g in tails:                             # g ends exactly at e+t
                    assert d + len(g) - 1 == e + t
                    halves.add(tuple(g[e+t-k-d] if e+t-k >= d else x[(e+t-k) % p] for k in range(160)))
    want = 1 if t == 0 else 3*4**(t-1)
    print(f'tick {t}: {len(X)} rows, {phases} phases, offsets up to {top} (bound {reach(t)}), '
          f'{len(halves)} half-lines, expected {want}', 'ok' if len(halves) == want else 'MISMATCH')
    assert len(halves) == want
print('positions agree with the Lean definition at the first date and the next two')
