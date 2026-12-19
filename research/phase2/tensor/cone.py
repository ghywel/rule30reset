"""Exact small-window search for staggered copies. No infinite-tail inference.
Each satisfiable model is replayed from its finite initial row with rule table 30.
A time-out remains a candidate, so even incomplete scans give upper bounds.
"""
from itertools import product
import json
from pysat.solvers import Solver

H = 48


def lit(t, x):
    assert abs(x)+t <= H
    return 1+t*(2*H+1)+x+H


def replay(w, lock, row):
    a = set(row)
    obs = {}
    for t in range(H+1):
        assert int(w[t % len(w)]) == (0 in a)
        if lock and t < H and not t % 4:
            assert 1 not in a
        for x in range(t-H, H-t+1):
            obs[lit(t, x)] = x in a
        a = {x for x in range(t-H+1, H-t)
             if (30 >> (4*(x-1 in a)+2*(x in a)+(x+1 in a))) & 1}
    return obs


def scan(w, lock):
    rows, obs, windows = [], [], {}
    calls = unknown = 0
    with Solver(name='cadical195') as s:
        for t in range(H+1):
            s.add_clause([lit(t, 0)*(1 if int(w[t % len(w)]) else -1)])
            if lock and t < H and not t % 4:
                s.add_clause([-lit(t, 1)])
            for i in range(t-H+1, H-t):
                xs = [lit(t, i-1), lit(t, i), lit(t, i+1), lit(t+1, i)]
                for a, b, c in product([0, 1], repeat=3):
                    s.add_clause([v if not b0 else -v for v, b0 in
                                  zip(xs, [a, b, c, 1^(a^(b|c))])])

        def possible(assumptions):
            nonlocal calls, unknown
            if any(all(h[abs(a)] == (a > 0) for a in assumptions) for h in obs):
                return True
            calls += 1
            s.conf_budget(20000)
            res = s.solve_limited(assumptions=assumptions)
            if res is None:
                unknown += 1
            if res:
                on = set(s.get_model())
                row = [x for x in range(-H, H+1) if lit(0, x) in on]
                r = replay(w, lock, row)
                assert all(r[abs(a)] == (a > 0) for a in assumptions)
                rows.append(row)
                obs.append(r)
            return res

        for t in range(20, 20+len(w)):
            b = lit(t, -1)
            if any(possible([z]) is False for z in (b, -b)):
                windows[t] = 'constant'
                continue
            # Check every possible polarity against witnesses from all SAT queries.
            for x in range(-12, 13):
                if not x:
                    continue
                for d in range(-12, 13):
                    y = lit(t+d, x)
                    for r in (y, -y):
                        if not possible([b, r]):
                            possible([-b, -r])
            windows[t] = True
        for t in windows:
            if windows[t] is not True:
                continue
            box = {}
            for x in range(-12, 13):
                if not x:
                    continue
                for d in range(-12, 13):
                    seen = {int(z[lit(t, -1)] ^ z[lit(t+d, x)]) for z in obs}
                    if len(seen) == 1:
                        box.setdefault(x, []).append([d, min(seen)])
            windows[t] = box
    return dict(calls=calls, unknown=unknown, rows=rows, windows=windows)


if __name__ == '__main__':
    print(json.dumps({w+('+' if lock else ''): scan(w, lock)
                      for w, lock in [('0001', False), ('0001', True), ('001', False),
                                      ('01', False)]}, separators=(',', ':')))
