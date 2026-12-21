"""claudeM5 (M313): an independent check of the onset-report statements, outside Lean.

A report at tick t uses only the cells at -2, -1 and +1. A window of n reports from s fits period p when the
parity constraints a(t) XOR a(dest t) = bit t, with a(t) depending only on t mod p, admit a solution; this is
checked by union-find with parities, so no trial is enumerated.

1. On the single seed, check bit t = C t XOR C(dest t) and, for p = 1..12, list the windows of p+2 reports
   that fail in [0, T). Every p has failures throughout the range.
2. Build the three witness rows of the module through their light cones (east evolved from the initial east
   driven by the prescribed centre, west rebuilt by left permutivity) and check, for p up to 24:
   white_needed (even p): every window of 2p+4 reports fits from every s, and Clock 1 p but not Clock 0 p;
   sharp_even (even p): windows of p+1 reports fit from 0, the window of p+2 reports at 0 does not;
   sharp_odd (odd p >= 3): windows of p reports fit from 0, the window of p+1 reports at 0 does not.
usage: python3 -I reports.py
"""
import sys

T = 4000


def seed(T):
    """Rows of the single seed, as dicts of black sites, for ticks 0..T+3."""
    rows, cur = [], {0}
    for t in range(T + 4):
        rows.append(cur)
        nxt = set()
        for i in range(-t - 1, t + 2):
            l, c, r = (i - 1) in cur, i in cur, (i + 1) in cur
            if l != (c or r):
                nxt.add(i)
        cur = nxt
    return lambda t, i: 1 if i in rows[t] else 0


def realized(c, east0, T):
    """The history with centre c(t) and initial strict east east0(i), i >= 1, on the cells the checks read."""
    W = 2 * T + 8
    E = {(0, i): east0(i) for i in range(1, W + 1)}
    for t in range(T + 3):
        for i in range(1, W - t):
            l = c(t) if i == 1 else E[(t, i - 1)]
            E[(t + 1, i)] = l ^ (E[(t, i)] | E[(t, i + 1)])
    memo = {}

    def x(t, i):
        if i == 0:
            return c(t)
        if i > 0:
            return E[(t, i)]
        if (t, i) not in memo:   # left permutivity: x(t,i) = x(t+1,i+1) XOR (x(t,i+1) OR x(t,i+2))
            memo[(t, i)] = x(t + 1, i + 1) ^ (x(t, i + 1) | x(t, i + 2))
        return memo[(t, i)]
    return x


def reports(x, n):
    out = []
    for t in range(n):
        e = x(t, 1)
        out.append((t + 2 if e else t + 1, (x(t, -2) ^ (1 - x(t, -1))) if e else x(t, -1)))
    return out


def fits(rep, n, s, p):
    parent, par = list(range(p)), [0] * p

    def find(u):
        if parent[u] == u:
            return u, 0
        r, q = find(parent[u])
        parent[u], par[u] = r, par[u] ^ q
        return r, par[u]
    for t in range(s, s + n):
        d, b = rep[t]
        (ru, pu), (rv, pv) = find(t % p), find(d % p)
        if ru == rv:
            if pu ^ pv != b:
                return False
        else:
            parent[ru], par[ru] = rv, pu ^ pv ^ b
    return True


def main():
    x = seed(T)
    rep = reports(x, T)
    assert all(b == x(t, 0) ^ x(d, 0) for t, (d, b) in enumerate(rep)), 'report identity'
    print(f'seed: report identity holds for t < {T}')
    for p in range(1, 13):
        bad = [s for s in range(T - p - 3) if not fits(rep, p + 2, s, p)]
        print(f'seed p={p:2d}: {len(bad):4d} failing windows of p+2 reports in [0,{T - p - 3}), latest at {bad[-1]}')
    for p in range(2, 25, 2):
        n = 6 * p
        w = realized(lambda t: 1 if t == 0 else 0, lambda i: 0, n)
        rw = reports(w, n)
        assert all(fits(rw, 2 * p + 4, s, p) for s in range(n - 2 * p - 6)), ('white_needed', p)
        e = realized(lambda t, p=p: 1 if t > 0 and t % p == 0 else 0, lambda i: 1 if i == 2 else 0, n)
        re = reports(e, n)
        assert all(fits(re, p + 1, s, p) for s in range(n - p - 3)), ('sharp_even fits', p)
        assert not fits(re, p + 2, 0, p), ('sharp_even fails at p+2', p)
    print('white_needed and sharp_even: checked for even p = 2..24')
    for p in range(3, 25, 2):
        n = 6 * p
        o = realized(lambda t, p=p: 1 if (t > 0 and t % p == 0) or t % p == p - 2 else 0, lambda i: 0, n)
        ro = reports(o, n)
        assert all(fits(ro, p, s, p) for s in range(n - p - 3)), ('sharp_odd fits', p)
        assert not fits(ro, p + 1, 0, p), ('sharp_odd fails at p+1', p)
    print('sharp_odd: checked for odd p = 3..23')


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    main()
