#!/usr/bin/env python3
"""Microscopic strike-forest laws, periodic-ether rotation numbers, and driven-column probes (E13.6)."""
from __future__ import annotations
import random
from fractions import Fraction
from collections import Counter, defaultdict

def r30(l: int, c: int, r: int) -> int:
    return l ^ (c | r)

def step_finite(bits: list[int]) -> list[int]:
    # bits padded with 0 outside; returns row widened by 1 on each side (index shifted by -1)
    n = len(bits)
    out = [0] * (n + 2)
    for i in range(n + 2):
        l = bits[i - 2] if 0 <= i - 2 < n else 0
        c = bits[i - 1] if 0 <= i - 1 < n else 0
        r = bits[i] if 0 <= i < n else 0
        out[i] = r30(l, c, r)
    return out

def count_runs(row: list[int]) -> int:
    return sum(1 for i, b in enumerate(row) if b == 1 and (i == 0 or row[i - 1] == 0))

def count_pat(row: list[int], pat: tuple[int, ...]) -> int:
    # padded with infinitely many 0s on both sides
    m = len(pat)
    pad = [0] * m + row + [0] * m
    return sum(1 for i in range(len(pad) - m + 1) if tuple(pad[i:i + m]) == pat)

def test_microscopic_laws():
    rng = random.Random(20261228)
    checked_rows = 0
    total_leaves = total_forks = total_births = total_mergers = 0

    def check_transition(row: list[int]):
        nonlocal checked_rows, total_leaves, total_forks, total_births, total_mergers
        nxt = step_finite(row)
        # Align coordinates: row[i] is at col i, nxt[j] is at col j - 1
        # So col x in row is row[x] (if 0<=x<n else 0), in nxt is nxt[x+1] (if -1<=x<=n else 0)
        n = len(row)
        def R(x: int) -> int:
            return row[x] if 0 <= x < n else 0
        def N(x: int) -> int:
            return nxt[x + 1] if -1 <= x <= n else 0

        # Check local in-degree in strike forest on row t+1:
        # Incoming edges to black (t+1, x):
        #   from UP (t, x): iff R(x)==1 and R(x-1)==0 (since next(t,x) goes down iff left is white)
        #   from RIGHT (t+1, x+1): iff N(x+1)==1 (since next(t+1,x+1) goes left iff N(x)==1, which is true)
        leaves_graph = 0
        forks_graph = 0
        leaves_pat = 0
        forks_pat = 0
        for x in range(-2, n + 3):
            p1000 = (R(x - 1), R(x), R(x + 1), R(x + 2)) == (1, 0, 0, 0)
            p0100 = (R(x - 1), R(x), R(x + 1), R(x + 2)) == (0, 1, 0, 0)
            if p1000:
                leaves_pat += 1
            if p0100:
                forks_pat += 1
            if N(x) == 1:
                in_up = (R(x) == 1 and R(x - 1) == 0)
                in_right = (N(x + 1) == 1)
                indeg = int(in_up) + int(in_right)
                assert (indeg == 0) == p1000, f"leaf mismatch at x={x}"
                assert (indeg == 2) == p0100, f"fork mismatch at x={x}"
                if indeg == 0:
                    leaves_graph += 1
                elif indeg == 2:
                    forks_graph += 1
            else:
                assert not p1000, f"1000 did not produce black at x={x}"
                assert not p0100, f"0100 did not produce black at x={x}"

        assert leaves_graph == leaves_pat
        assert forks_graph == forks_pat

        # Check newborn clusters & two-cluster mergers by union-find on rows {t, t+1}
        # Runs in row t:
        runs_t = []
        x = -2
        while x <= n + 2:
            if R(x) == 1 and R(x - 1) == 0:
                y = x
                while R(y) == 1:
                    y += 1
                runs_t.append((x, y - 1))
                x = y
            else:
                x += 1
        runs_n = []
        x = -2
        while x <= n + 2:
            if N(x) == 1 and N(x - 1) == 0:
                y = x
                while N(y) == 1:
                    y += 1
                runs_n.append((x, y - 1))
                x = y
            else:
                x += 1

        # Each run of row t exits downward at its left end x0 into (t+1, x0)
        # Find which run of row t+1 contains each run of row t:
        run_of_col = {}
        for idx, (a, b) in enumerate(runs_n):
            for c in range(a, b + 1):
                run_of_col[c] = idx
        parents_of_next = defaultdict(list)
        for idx, (a, b) in enumerate(runs_t):
            assert N(a) == 1
            # verify no OTHER cell of run (a..b) has N(c)==1
            for c in range(a + 1, b + 1):
                assert N(c) == 0
            parents_of_next[run_of_col[a]].append(idx)

        births_graph = 0
        mergers_graph = 0
        for idx, (a, b) in enumerate(runs_n):
            ps = parents_of_next[idx]
            if len(ps) == 0:
                births_graph += 1
                assert a == b, f"newborn cluster not isolated: {a}..{b}"
                assert (R(a - 2), R(a - 1), R(a), R(a + 1), R(a + 2)) == (1, 1, 0, 0, 0)
            else:
                mergers_graph += len(ps) - 1

        b11000 = count_pat(row, (1, 1, 0, 0, 0))
        m01001 = count_pat(row, (0, 1, 0, 0, 1))
        assert births_graph == b11000, f"birth mismatch: {births_graph} vs {b11000}"
        assert mergers_graph == m01001, f"merger mismatch: {mergers_graph} vs {m01001}"
        assert len(runs_n) - len(runs_t) == b11000 - m01001 == leaves_pat - forks_pat

        checked_rows += 1
        total_leaves += leaves_graph
        total_forks += forks_graph
        total_births += births_graph
        total_mergers += mergers_graph
        return nxt

    # 1. 300 random finite rows evolved 5 ticks each = 1500 transitions
    for _ in range(300):
        w = rng.randint(1, 50)
        row = [rng.randint(0, 1) for _ in range(w)]
        for _ in range(5):
            row = check_transition(row)

    # 2. Single seed up to tick 600
    seed_row = [1]
    for _ in range(600):
        seed_row = check_transition(seed_row)

    # 3. Verify K138 vertical descent = BlackSuffix on single seed up to tick 400
    grid = [[1]]
    for _ in range(400):
        grid.append(step_finite(grid[-1]))
    # In grid[t], index i corresponds to col x = i - t
    def cell(t: int, x: int) -> int:
        idx = x + t
        return grid[t][idx] if 0 <= idx < len(grid[t]) else 0

    suffix_checks = 0
    max_vert = 0
    for t in range(350):
        for x in range(-t, t + 1):
            if cell(t, x) == 1:
                # count consecutive downward steps of strike starting at (t, x)
                k = 0
                while t + k < 399 and cell(t + k, x - 1) == 0:
                    assert cell(t + k + 1, x) == 1
                    k += 1
                # count maximal alternating suffix width ending at (t, x)
                m = 0
                while cell(t, x - m - 1) != cell(t, x - m):
                    m += 1
                # when truncated by horizon 399, k == min(m, 399 - t)
                assert k == min(m, 399 - t), f"K138 mismatch at ({t},{x}): k={k}, m={m}"
                suffix_checks += 1
                if k > max_vert:
                    max_vert = k

    print(f"[Microscopic laws] PASS: {checked_rows} row transitions checked (zero exceptions)")
    print(f"  totals: leaves(1000)={total_leaves}, forks(0100)={total_forks}, "
          f"births(11000)={total_births}, mergers(01001)={total_mergers}")
    print(f"[K138 vertical descent] PASS: {suffix_checks} black starts checked, max vertical descent={max_vert}")

def step_ring(bits: tuple[int, ...]) -> tuple[int, ...]:
    L = len(bits)
    return tuple(r30(bits[(i - 1) % L], bits[i], bits[(i + 1) % L]) for i in range(L))

def analyze_periodic_orbit(orbit: list[tuple[int, ...]], label: str):
    P = len(orbit)
    L = len(orbit[0])
    # Black density
    ones = sum(sum(r) for r in orbit)
    dens = Fraction(ones, P * L)
    # Check 11000 vs 01001 and 1000 vs 0100 on torus
    b11000 = m01001 = l1000 = f0100 = 0
    for r in orbit:
        for i in range(L):
            w5 = tuple(r[(i + k) % L] for k in range(5))
            w4 = w5[:4]
            if w5 == (1, 1, 0, 0, 0): b11000 += 1
            if w5 == (0, 1, 0, 0, 1): m01001 += 1
            if w4 == (1, 0, 0, 0): l1000 += 1
            if w4 == (0, 1, 0, 0): f0100 += 1
    assert b11000 == m01001 and l1000 == f0100, f"torus Euler fail on {label}"

    # Compute strike rotation number (Δx/Δt and Δj/Δt = 1 + Δx/Δt)
    # One-row lift f_t(x): start at black x (mod L), walk left until white, step down.
    # For any x in Z with orbit[t][x%L] == 1:
    def one_row_shift(t: int, x: int) -> int:
        row = orbit[t]
        assert row[x % L] == 1
        # check not all-1 row (impossible for periodic Rule 30 except never)
        h = 0
        while row[(x - h - 1) % L] == 1:
            h += 1
            assert h < L, "all-black row?"
        return x - h

    # Compute P-row displacement from every black cell at t=0
    blacks0 = [i for i in range(L) if orbit[0][i] == 1]
    if not blacks0:
        return
    # Follow each black cell until periodic mod L
    drifts = set()
    period_lifts = []
    for x0 in blacks0:
        seen = {}
        x = x0
        step = 0
        while (x % L) not in seen:
            seen[x % L] = (step, x)
            for t in range(P):
                x = one_row_shift(t, x)
            step += 1
        s0, old_x = seen[x % L]
        dt = (step - s0) * P
        dx = x - old_x
        drifts.add(Fraction(dx, dt))
        period_lifts.append((x0, dx, dt))
    assert len(drifts) == 1, f"multiple drifts on {label}: {drifts}"
    dx_dt = next(iter(drifts))
    dj_dt = 1 + dx_dt

    # Count distinct connected black components on the L x P torus (with 4-adjacency)
    # Wait: on infinite strip (x in Z, t in Z) vs torus (x mod L, t mod P)
    # Also compute period of centre column (all cols)
    col_periods = set()
    for c in range(L):
        col = tuple(orbit[t][c] for t in range(P))
        # least period
        lp = next(d for d in range(1, P + 1) if P % d == 0 and col == col[:d] * (P // d))
        col_periods.add(lp)

    print(f"  {label:24s} L={L:2d} P={P:2d} dens={str(dens):6s} "
          f"Δx/Δt={str(dx_dt):6s} Δj/Δt={str(dj_dt):6s} "
          f"births=mergers={b11000:2d} leaves=forks={l1000:2d} colP={sorted(col_periods)}")

def test_periodic_ethers():
    print("\n[Periodic ethers — strike rotation numbers]")
    # Known named ethers and exhaustive small spatial periods L=1..14
    named = {
        "alt (01)": (0, 1),
        "Molina (11100)": (1, 1, 1, 0, 0),
        "ether4 (L=7, 13/28)": (1, 0, 1, 0, 0, 0, 0), # let's discover ALL orbits cleanly!
    }
    seen_orbits = set()
    found = []
    for L in range(1, 15):
        # Find all periodic orbits of length P <= 12 (or small L)
        if L <= 12:
            visited = [False] * (1 << L)
            for mask in range(1 << L):
                if visited[mask]:
                    continue
                path = {}
                cur = mask
                seq = []
                while not visited[cur] and cur not in path:
                    path[cur] = len(seq)
                    seq.append(cur)
                    # step
                    nxt = 0
                    for i in range(L):
                        l = (cur >> ((i - 1) % L)) & 1
                        c = (cur >> i) & 1
                        r = (cur >> ((i + 1) % L)) & 1
                        if l ^ (c | r):
                            nxt |= (1 << i)
                    cur = nxt
                for m in seq:
                    visited[m] = True
                if cur in path:
                    cyc = seq[path[cur]:]
                    P = len(cyc)
                    # canonicalize up to spatial shift and temporal shift
                    rows = [tuple((m >> i) & 1 for i in range(L)) for m in cyc]
                    # check primitive spatial period
                    prim_L = next(d for d in range(1, L + 1) if L % d == 0 and all(r == r[:d] * (L // d) for r in rows))
                    if prim_L != L:
                        continue
                    # canonical representation
                    cands = []
                    for s in range(P):
                        rot_t = rows[s:] + rows[:s]
                        for sh in range(L):
                            cands.append(tuple(r[sh:] + r[:sh] for r in rot_t))
                    canon = min(cands)
                    if canon not in seen_orbits:
                        seen_orbits.add(canon)
                        if P <= 8 or L in (5, 7, 12):
                            found.append((P, L, rows))
    found.sort(key=lambda x: (x[0], x[1]))
    for P, L, rows in found:
        if any(any(r) for r in rows):
            analyze_periodic_orbit(rows, f"prim L={L}, P={P}")

    # Also test specific named larger waves: ring17 (9/17), WAVE25 (12/25), wave38 (17/38)
    for name, s in [
        ("ring17 (9/17)", "11001010100101010"),  # let's check actual ring17 / wave25 from repo!
        ("WAVE25 (12/25)", "1100000100101000111110110"),
    ]:
        bits = tuple(int(c) for c in s)
        # evolve to cycle
        seen = {}
        seq = []
        cur = bits
        while cur not in seen and len(seq) < 500:
            seen[cur] = len(seq)
            seq.append(cur)
            cur = step_ring(cur)
        if cur in seen:
            cyc = seq[seen[cur]:]
            analyze_periodic_orbit(cyc, name)

if __name__ == "__main__":
    test_microscopic_laws()
    test_periodic_ethers()
