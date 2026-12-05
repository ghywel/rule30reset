#!/usr/bin/env python3
"""Toy-model hunt, extra checks written AFTER the registered runs of K129.  Not registered; reported as extras.

Usage: claudeCloud_toy_extra.py [T]      (default T = 8192)

E1  Echo hybrid.  Sites <= 0 follow Rule 30.  Sites >= 1 follow the linear rule
        new(i) = old(i-1) XOR old(i+3).
    Start: one black cell at site 0.  Checks that column 1 is the centre column's own past returned after
    1, 5, 21, 85, ... ticks (the delays (4^j - 1)/3), and reads the centre column the way the census does.
E2  The same with Rule 90 on the east: delays 1, 3, 7, 15, ... (2^j - 1).
E3  Rule 30 with a white wall that recedes slowly: at tick t the wall stands just east of site d(t),
    d(t) = 1 + floor(log4(t)) for t >= 1 (d(0) = 1).  Reads the centre column and the first tick at which it
    differs from free Rule 30.
E4  The window lemma on free Rule 30.  For every period p <= 64 and every start a <= A it finds the first
    tick t >= a at which the pair (centre, centre OR east neighbour) breaks period p, and checks the
    lemma's bound t <= 2a + p.  Reports the longest wait t - a actually seen.
E5  Rule 30 with a fixed white wall just east of site d, for several d: how busy the centre column is
    (census reading), to say plainly which walled centre columns look like Rule 30's and which do not.
E6  Left diagonals (cells at a fixed distance east of the moving west edge) that stay white through the last
    half of the run, and whether the diagonal two further in stays black, to depth 64: free Rule 30 and the
    two hybrids.  These white/black pairs are the "walls" used by the kit's Rule30EffectiveCyclicStrips.
E7  The same hybrid with Rule 150 on the east (new(i) = old(i-1) XOR old(i) XOR old(i+1) on sites >= 1).
    Checks that column 1 is the centre's past returned after every delay k with v2(k) + v2(k+1) odd
    (v2 = the number of times 2 divides): 1, 2, 5, 6, 7, 8, 9, 10, 13, ...  Two delays in three.
"""
import json
import sys

import numpy as np


def census_read(c):
    """Period test and word count as in claudeCloud_toy_census.c (two colours, word length 10)."""
    c = np.asarray(c, dtype=np.uint8)
    n = len(c)
    per = 0
    for lam in range(1, n // 8 + 1):
        if np.array_equal(c[n // 2:n - lam], c[n // 2 + lam:n]):
            per = lam
            break
    half = c[n // 2:]
    k = 10
    codes = np.zeros(len(half) - k + 1, dtype=np.int64)
    for j in range(k):
        codes = codes * 2 + half[j:len(half) - k + 1 + j]
    words = len(np.unique(codes))
    return {"ticks": int(n), "period_found": int(per), "density": round(float(c.mean()), 4),
            "words10": int(words), "words10_possible": int(min(1024, len(codes)))}


def hybrid(east, T, depth=0):
    """Rule 30 on sites <= 0; on sites >= 1 a linear rule ("r90", "r150", "e13") or Rule 30 again ("r30", free).
    Returns centre column, column 1 and, when depth > 0, the left diagonals 0..depth-1 over the last half of
    the run (diag[d][j] = cell at site -t + d, tick t = T/2 + j)."""
    W = T + 8
    x = np.zeros(2 * W + 9, dtype=np.uint8)      # index = site + W
    x[W] = 1
    c = np.zeros(T, dtype=np.uint8)
    e = np.zeros(T, dtype=np.uint8)
    diag = np.zeros((depth, T - T // 2), dtype=np.uint8)
    L = len(x)
    for t in range(T):
        c[t] = x[W]
        e[t] = x[W + 1]
        if depth and t >= T // 2:
            diag[:, t - T // 2] = x[W - t:W - t + depth]
        n = np.zeros_like(x)
        n[1:W + 1] = x[0:W] ^ (x[1:W + 1] | x[2:W + 2])
        if east == "r90":
            n[W + 1:L - 3] = x[W:L - 4] ^ x[W + 2:L - 2]
        elif east == "r30":
            n[W + 1:L - 3] = x[W:L - 4] ^ (x[W + 1:L - 3] | x[W + 2:L - 2])
        elif east == "r150":
            n[W + 1:L - 3] = x[W:L - 4] ^ x[W + 1:L - 3] ^ x[W + 2:L - 2]
        else:                                    # "e13": old(i-1) XOR old(i+3)
            n[W + 1:L - 3] = x[W:L - 4] ^ x[W + 4:L]
        x = n
    return (c, e, diag) if depth else (c, e)


def walls(diag):
    white = [d for d in range(diag.shape[0]) if not diag[d].any()]
    paired = [d for d in white if d + 2 < diag.shape[0] and diag[d + 2].all()]
    return {"white_diagonals": white, "with_black_partner_two_in": paired}


def echo_check(c, e, delays):
    T = len(c)
    pred = np.zeros(T, dtype=np.uint8)
    for d in delays:
        if d < T:
            pred[d:] ^= c[:T - d]
    bad = int(np.count_nonzero(pred != e))
    return {"delays_used": [int(d) for d in delays if d < T], "mismatches": bad}


def rule30_columns(T, wall=None):
    """Free Rule 30 (wall=None) or Rule 30 with a white wall just east of site wall(t).  Big-integer rows.
    Returns centre column and east-neighbour column."""
    W = T + 4                                    # bit b = site W - b  (site 0 at bit W)
    x = 1 << W
    c = np.zeros(T, dtype=np.uint8)
    e = np.zeros(T, dtype=np.uint8)
    for t in range(T):
        c[t] = (x >> W) & 1
        e[t] = (x >> (W - 1)) & 1
        x = (x >> 1) ^ (x | (x << 1))            # new(i) = old(i-1) XOR (old(i) OR old(i+1)); site i-1 is bit b+1
        if wall is not None:
            d = wall(t + 1)
            x &= ~((1 << (W - d)) - 1)           # sites > d are white
    return c, e


def v2(n):
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def log4_wall(t):
    d = 1
    while t >= 4:
        t //= 4
        d += 1
    return d


def window_lemma(c, e, pmax, amax):
    aux = c | e
    n = len(c)
    worst = {"wait": -1}
    violations = 0
    for p in range(1, pmax + 1):
        brk = (c[:n - p] != c[p:]) | (aux[:n - p] != aux[p:])
        idx = np.flatnonzero(brk)
        pos = np.searchsorted(idx, np.arange(amax + 1))
        for a in range(amax + 1):
            if pos[a] >= len(idx):
                violations += 1
                continue
            t = int(idx[pos[a]])
            if t > 2 * a + p:
                violations += 1
            if t - a > worst["wait"]:
                worst = {"wait": t - a, "p": p, "a": a, "first_break": t, "lemma_allows_until": 2 * a + p}
    return {"periods": pmax, "starts": amax + 1, "violations_of_bound": violations, "longest_wait": worst}


def main():
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 8192
    out = {}
    c, e = hybrid("e13", T)
    out["E1_echo_hybrid_1_3"] = {"echo": echo_check(c, e, [(4 ** j - 1) // 3 for j in range(1, 12)]),
                                 "centre": census_read(c)}
    c, e = hybrid("r90", T)
    out["E2_echo_hybrid_rule90"] = {"echo": echo_check(c, e, [2 ** j - 1 for j in range(1, 24)]),
                                    "centre": census_read(c)}
    cf, ef = rule30_columns(T)
    cw, _ = rule30_columns(T, log4_wall)
    diff = np.flatnonzero(cf != cw)
    out["E3_receding_wall_log4"] = {"centre": census_read(cw),
                                    "first_difference_from_free": int(diff[0]) if len(diff) else None,
                                    "ticks_differing": int(len(diff)), "wall_at_end": log4_wall(T)}
    out["E4_window_lemma_rule30"] = window_lemma(cf, ef, 64, T // 4)
    out["E5_fixed_wall_centres"] = {}
    for d in (0, 1, 2, 4, 8, 12, 16, 24, 32, 64):
        cd, _ = rule30_columns(T, lambda t, d=d: d)
        dd = np.flatnonzero(cf != cd)
        r = census_read(cd)
        r["first_difference_from_free"] = int(dd[0]) if len(dd) else None
        out["E5_fixed_wall_centres"][str(d)] = r
    out["E6_left_edge_walls_depth64"] = {}
    for name, east in (("free_rule30", "r30"), ("hybrid_rule90_east", "r90"), ("hybrid_1_3_east", "e13")):
        cc, _, dg = hybrid(east, T, 64)
        if east == "r30":
            assert np.array_equal(cc, cf)
        out["E6_left_edge_walls_depth64"][name] = walls(dg)
    c, e = hybrid("r150", T)
    delays = [k for k in range(1, T) if (v2(k) + v2(k + 1)) % 2 == 1]
    chk = echo_check(c, e, delays)
    out["E7_echo_hybrid_rule150"] = {"echo": {"first_delays": chk["delays_used"][:12], "delays_below_T": len(delays),
                                              "share_of_all_delays": round(len(delays) / (T - 1), 4),
                                              "mismatches": chk["mismatches"]},
                                     "centre": census_read(c)}
    out["free_rule30_centre"] = census_read(cf)
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
