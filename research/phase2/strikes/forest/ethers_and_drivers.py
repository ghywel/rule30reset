#!/usr/bin/env python3
"""Test 1: Complete periodic-ether strike speeds (incl. ring17, wave38, WAVE25, all L<=14 small P).
Test 2: Driven west-half strike speeds, 11000/01001 counts, and K138 vertical descents under
        periodic column drivers (01, 001, 011, 0011, 0001, 01011) vs random vs single seed.
Test 3: Zero-boundary Q01 (G map) strike trees & 11000 - 01001 on finite left halves.
"""
from __future__ import annotations
import random
from fractions import Fraction
from collections import Counter

def r30(l: int, c: int, r: int) -> int:
    return l ^ (c | r)

def step_ring(bits: tuple[int, ...]) -> tuple[int, ...]:
    L = len(bits)
    return tuple(r30(bits[(i - 1) % L], bits[i], bits[(i + 1) % L]) for i in range(L))

def analyze_orbit(orbit: list[tuple[int, ...]], label: str):
    P = len(orbit)
    L = len(orbit[0])
    ones = sum(sum(r) for r in orbit)
    dens = Fraction(ones, P * L)
    # Count 11000, 01001, 1000, 0100, and horizontal runs per row
    b11000 = m01001 = l1000 = f0100 = runs_sum = 0
    for r in orbit:
        for i in range(L):
            w5 = tuple(r[(i + k) % L] for k in range(5))
            if w5 == (1, 1, 0, 0, 0): b11000 += 1
            if w5 == (0, 1, 0, 0, 1): m01001 += 1
            if w5[:4] == (1, 0, 0, 0): l1000 += 1
            if w5[:4] == (0, 1, 0, 0): f0100 += 1
            if r[i] == 1 and r[(i - 1) % L] == 0: runs_sum += 1
    assert b11000 == m01001 and l1000 == f0100

    # Strike rotation number
    def one_row_shift(t: int, x: int) -> int:
        row = orbit[t]
        assert row[x % L] == 1
        h = 0
        while row[(x - h - 1) % L] == 1:
            h += 1
            assert h < L
        return x - h

    blacks0 = [i for i in range(L) if orbit[0][i] == 1]
    drifts = set()
    F_mod = {}
    F_disp = {}
    for x0 in blacks0:
        x = x0
        for t in range(P):
            x = one_row_shift(t, x)
        F_mod[x0] = x % L
        F_disp[x0] = x - x0
    for x0 in blacks0:
        seen = {}
        cur = x0
        tot_dx = 0
        step = 0
        while cur not in seen:
            seen[cur] = (step, tot_dx)
            tot_dx += F_disp[cur]
            cur = F_mod[cur]
            step += 1
        s0, dx0 = seen[cur]
        drifts.add(Fraction(tot_dx - dx0, (step - s0) * P))
    assert len(drifts) == 1
    dx_dt = next(iter(drifts))
    dj_dt = 1 + dx_dt

    # Count distinct cycles on torus (equivalently number of parallel strike trunks per spatial period L)
    # Wait: if a cycle has length c in F_mod, all c elements are in the SAME torus component,
    # and in the infinite lift Z x Z they are periodic translates unless the cycle winds by multiple of L.
    # Let's count 4-connected black components on the L x P torus!
    parent = {}
    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u
    def union(u, v):
        pu, pv = find(u), find(v)
        if pu != pv: parent[pu] = pv
    for t in range(P):
        for i in range(L):
            if orbit[t][i] == 1:
                parent[(t, i)] = (t, i)
    for t in range(P):
        for i in range(L):
            if orbit[t][i] == 1:
                if orbit[t][(i - 1) % L] == 1:
                    union((t, i), (t, (i - 1) % L))
                if orbit[(t + 1) % P][i] == 1:
                    union((t, i), ((t + 1) % P, i))
    torus_comps = len({find(u) for u in parent})

    # Mean horizontal run length = ones / runs_sum
    mean_run = Fraction(ones, runs_sum)
    print(f"  {label:24s} L={L:2d} P={P:2d} dens={str(dens):7s} meanRun={str(mean_run):7s} "
          f"Δx/Δt={str(dx_dt):7s} Δj/Δt={str(dj_dt):7s} b=m={b11000:2d} l=f={l1000:2d} tComp={torus_comps}")

def test_ethers():
    print("=== 1. Periodic Ethers (exhaustive L<=14, P<=10 + named waves) ===")
    seen_orbits = set()
    found = []
    # For L=1..14, check cycles of length <= 10 (fast: 2^14 = 16384 states)
    for L in range(1, 15):
        visited = bytearray(1 << L)
        for mask in range(1 << L):
            if visited[mask]:
                continue
            path = {}
            cur = mask
            seq = []
            while not visited[cur] and cur not in path:
                path[cur] = len(seq)
                seq.append(cur)
                # bitwise step on ring of length L
                c = cur
                l = ((c << 1) | (c >> (L - 1))) & ((1 << L) - 1)
                r = ((c >> 1) | ((c & 1) << (L - 1)))
                cur = l ^ (c | r)
            for m in seq:
                visited[m] = 1
            if cur in path:
                cyc = seq[path[cur]:]
                P = len(cyc)
                if P > 10:
                    continue
                rows = [tuple((m >> i) & 1 for i in range(L)) for m in cyc]
                if not any(any(r) for r in rows):
                    continue
                prim_L = next(d for d in range(1, L + 1) if L % d == 0 and all(r == r[:d] * (L // d) for r in rows))
                if prim_L != L:
                    continue
                cands = []
                for s in range(P):
                    rot_t = rows[s:] + rows[:s]
                    for sh in range(L):
                        cands.append(tuple(r[sh:] + r[:sh] for r in rot_t))
                canon = min(cands)
                if canon not in seen_orbits:
                    seen_orbits.add(canon)
                    found.append((P, L, rows))
    found.sort(key=lambda x: (x[0], x[1]))
    for P, L, rows in found:
        analyze_orbit(rows, f"prim L={L}, P={P}")

    # Named waves from S65/S67:
    def bits_of(val: int, L: int) -> str:
        return "".join(str((val >> i) & 1) for i in range(L))
    named = [
        ("prim L=15, P=5", "101101001111000"),
        ("WAVE25 (12/25)", "1100000100101000111110110"),
        ("ring17 (9/17)", bits_of(0x174d8, 17)),
        ("wave38 (17/38)", bits_of(0x292608a009, 38)),
    ]
    for name, s in named:
        cur = tuple(int(c) for c in s)
        seen = {}
        seq = []
        while cur not in seen and len(seq) < 500:
            seen[cur] = len(seq)
            seq.append(cur)
            cur = step_ring(cur)
        if cur in seen:
            cyc = seq[seen[cur]:]
            analyze_orbit(cyc, name)

def test_driven_columns():
    print("\n=== 2. Driven West Half: Strike drift, 11000/01001, and K138 vertical descents ===")
    # Drive column 0 with a periodic pattern w (or seed centre or random), starting from row 0 = 1 at col 0 (left-bounded: col < 0 is 0 at t=0!)
    # Wait: on a west half with left-bounded start at col 0, row t lives on cols [-t, 0].
    # At col 0, we force col 0 = driver(t). For cols -t <= x <= -1, evol(t+1, x) = rule(x-1, x, x+1).
    # Wait: in a REAL Rule 30 history, at black (t, 0), evol(t+1, 0) = !evol(t, -1).
    # If we FORCE col 0 = driver(t), it can violate below_eq_not_left at col 0 — just like K153's driven.c!
    # So we start strikes at column -1 (where Rule 30 holds unconditionally to the west of col -1!).
    # Wait: let's ALSO check the REAL west-half evolution forced by (col 0 = driver(t), col -1 determined by below_eq_not_left whenever driver(t)=1)!
    # Better yet: compare (a) single seed exact west half, (b) K153-style forced col 0 on single seed west half,
    # (c) uniform random west half (cols -W..0) with forced col 0!
    T = 4000
    # Compute single seed centre first
    seed_rows = [1] # bit j = cell at col j - t (moving coord j in 0..2t)
    seed_centre = [1]
    row = 1
    for t in range(T):
        row = (row << 2) ^ (row | (row << 1))
        seed_centre.append((row >> (t + 1)) & 1)

    def run_west_driver(name: str, col0_fn):
        # Store west half rows: row[t] is integer where bit j (0 <= j <= t) is cell at moving coord j = t + x (so col 0 is bit t, col -1 is bit t-1)
        rows = [col0_fn(0)]
        r = rows[0]
        # Track statistics on cols [-t, -1] (pure Rule 30 interior west of col 0)
        b11000 = m01001 = l1000 = f0100 = 0
        # Track col -1 black run lengths (K138 vertical descents at col -1)
        cur_run = 0
        run_hist = Counter()
        # Track strike drift for launches at col -1 for t in [500, 2000], followed for dt=1000 ticks
        for t in range(T):
            # next row in moving coords: bit j of next is rule(bit j-2, bit j-1, bit j) of r, for j=0..t
            # wait: for j = t+1 (col 0 of row t+1), we set bit t+1 = col0_fn(t+1)!
            # Let's double check! In moving coords, (t+1, x) has j' = t+1+x.
            # Parents at row t are (t, x-1), (t, x), (t, x+1) -> j = j'-2, j'-1, j'.
            # So for j' <= t (which means x <= -1!), ALL three parents have j <= t (already inside west half [-t, 0]!).
            nr = ((r << 2) ^ (r | (r << 1))) & ((1 << (t + 1)) - 1)
            if col0_fn(t + 1):
                nr |= (1 << (t + 1))
            rows.append(nr)
            # check col -1 = bit t of nr (at time t+1)
            c_m1 = (nr >> t) & 1
            if c_m1:
                cur_run += 1
            else:
                if cur_run > 0:
                    run_hist[cur_run] += 1
                    cur_run = 0
            r = nr

        # Measure strike drift Δj over 1000 ticks for strikes launched at (t, -1) with t in [500, 2500]
        djs = []
        near_edge = 0
        for t0 in range(500, 2500):
            j = t0 - 1  # col -1 at row t0 -> moving coord j = t0 - 1
            if ((rows[t0] >> j) & 1) == 0:
                continue
            j0 = j
            for t in range(t0, t0 + 1000):
                row_t = rows[t]
                # walk left while bit j-1 is 1
                while j > 0 and ((row_t >> (j - 1)) & 1):
                    j -= 1
                # step down: moving coord increases by 1
                j += 1
            djs.append(j - j0)
            if j < 400:
                near_edge += 1

        # Count 11000 vs 01001 in bulk west band j in [t/2, t-5] for t in [1000, 3990]
        for t in range(1000, 3990):
            rt = rows[t]
            lo = t // 2
            hi = t - 5
            for j in range(lo, hi):
                w = (rt >> j) & 31 # bits j..j+4 (MSB is j+4, LSB is j)
                # Pattern 11000 left-to-right means bit j=1, j+1=1, j+2=0, j+3=0, j+4=0 -> w == 0b00011 = 3!
                # Pattern 01001 left-to-right means bit j=0, j+1=1, j+2=0, j+3=0, j+4=1 -> w == 0b10010 = 18!
                if w == 3: b11000 += 1
                elif w == 18: m01001 += 1
        mean_dj = sum(djs) / len(djs) if djs else 0.0
        mean_run_m1 = sum(k * v for k, v in run_hist.items()) / max(1, sum(run_hist.values()))
        max_run_m1 = max(run_hist.keys()) if run_hist else 0
        print(f"  {name:14s} launches={len(djs):4d} mean_Δj(1000)={mean_dj:+7.2f} "
              f"11000/01001={b11000/max(1,m01001):.5f} col-1_meanRun={mean_run_m1:.3f} maxRun={max_run_m1:2d}")

    rng = random.Random(42)
    rand_bits = [1] + [rng.randint(0, 1) for _ in range(T + 5)]
    run_west_driver("seed_centre", lambda t: seed_centre[t])
    run_west_driver("random_0.5", lambda t: rand_bits[t])
    for w in ["01", "001", "011", "0011", "0001", "01011", "11100", "1", "0"]:
        bits = [int(c) for c in w]
        run_west_driver(f"per_{w}", lambda t, b=bits: b[t % len(b)])

if __name__ == "__main__":
    test_ethers()
    test_driven_columns()
