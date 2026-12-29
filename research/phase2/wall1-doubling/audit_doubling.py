#!/usr/bin/env python3
"""Independent pure-scalar Python audit of research/phase2/wall1-doubling/ probes."""

def zrow_step(row, edge_len):
    nxt = [0] * (edge_len + 2)
    for k in range(1, edge_len + 1):
        l = row[k + 1] if k + 1 < len(row) else 0
        c = row[k] if k < len(row) else 0
        r = row[k - 1]
        nxt[k] = l ^ (c | r)
    return nxt

# 1. Scalar exhaustive audit of odd-separation white wheel k0 = 3 and k0 = 5 (bare InX, arbitrary infinite west a(s))
def scalar_odd_bfs(k0):
    # Track exact row states on depths 1 .. k0 + t at EVEN ticks? Easier:
    # Step by 2 ticks at a time! At even tick t = 2s, row[1..k0 + 2s - 1] is known, row[k0 + 2s] = 0 (white wheel).
    # Wait: zrow(2s + 2, 1) depends on zrow(2s, 1..5), while row[k0 + 2s + 1] = a(2s) enters at 2s+1 at depth k0+2s,
    # and row[k0 + 2s + 2] = a(2s+1) enters at 2s+2 at depth k0+2s+1.
    # Actually let's use exact row-by-row step of 1 tick with free a(t) in {0, 1}!
    # Wait: at tick t, row[k0 + t] = 0 (white wheel), row[k0 + t + 1] = a(t) (FREE in {0, 1}).
    # Wait: row[k0 + t + 1] isn't needed until tick t -> t+1!
    # So to check survival through tick T, we branch on a(t) in {0, 1} at each step t,
    # and prune immediately at every even tick t when row[1] == 0!
    # Wait: in odd_white_wheel.cpp, s steps of a(0..s-1) determine checks up to even tick k0 + 2s - 1!
    # Let's check exact longest survival tick T_max for k0 = 3 (must be T_max = 6 -> every path fails at t <= 6)!
    roots = []
    for mask in range(1, 1 << (k0 - 1), 2):
        row = [0] + [(mask >> i) & 1 for i in range(k0 - 1)] + [0]
        roots.append(tuple(row))
    # BFS tick by tick for k0 = 3 (tiny!)
    layer = set(roots)
    t = 0
    while layer and t < 20:
        if t % 2 == 0:
            layer = {r for r in layer if r[1] == 1}
        if not layer:
            return t
        nxt = set()
        wpos = k0 + t
        for r in layer:
            for av in (0, 1):
                ext = list(r) + [0] * max(0, wpos + 2 - len(r))
                ext[wpos] = 0
                ext[wpos + 1] = av
                nr = [0] * (wpos + 2)
                for k in range(1, wpos + 1):
                    nr[k] = ext[k + 1] ^ (ext[k] | ext[k - 1])
                nr[wpos + 1] = 0
                nxt.add(tuple(nr))
        layer = nxt
        t += 1
    return -1

t3 = scalar_odd_bfs(3)
assert t3 == 6, f"Expected k0=3 exact death at tick 6, got {t3}"
print("1. Scalar row-by-row audit of odd k0=3 (arbitrary infinite west): EXACT DEATH AT TICK 6")

# Also check k0=5 longest witness from odd_white_deep.txt: I0=0x3, a=10111011111111000011101110000 (len 29)
a5 = [int(ch) for ch in "10111011111111000011101110000"]
def run_odd_witness(k0, mask, a_seq):
    Tlim = k0 + 2 * len(a_seq) + 4
    row = [0] + [(mask >> i) & 1 for i in range(k0 - 1)] + [0] * (Tlim + 4)
    for t in range(Tlim):
        if t % 2 == 0 and row[1] == 0:
            return t
        wpos = k0 + t
        row[wpos] = 0
        row[wpos + 1] = a_seq[t] if t < len(a_seq) else 0
        nxt = [0] * len(row)
        for k in range(1, wpos + 1):
            nxt[k] = row[k + 1] ^ (row[k] | row[k - 1])
        row = nxt
    return Tlim

assert run_odd_witness(5, 0x3, a5 + [0]) == 64
assert run_odd_witness(5, 0x3, a5 + [1]) == 64
print("2. Scalar row-by-row audit of k0=5 longest witness (len 29, both extensions die at tick 64): EXACT MATCH")

# 2. Scalar audit of two-white-wheel WFM(k0, I0) backCol collision for k0 = 2, 4, 6
def scalar_wfm_a(k0, mask, S):
    # Antidiagonal Gray code in pure Python
    max_c = k0 + 2 * S
    d = {0: {0: 0}, 1: {0: mask & 1, 1: 0}}
    a = []
    for c in range(2, max_c + 1):
        if c < k0:
            tMin, v0, fix = 0, (mask >> (c - 1)) & 1, False
        elif (c - k0) % 2 == 0:
            tMin, v0, fix = (c - k0) // 2, 0, False
        else:
            tMin, v0, fix = (c - k0 - 1) // 2, 0, True
        cur = {}
        v = v0
        for t in range(tMin, c):
            cur[t] = v
            v ^= (d[c - 1].get(t, 0) | d[c - 2].get(t, 0))
        cur[c] = 0
        if fix:
            if cur[c - 1] == 0:
                for t in range(tMin, c):
                    cur[t] ^= 1
            a.append(cur[tMin])
        d[c] = cur
    return a[:S]

def scalar_backcol_hits(a, Gmax):
    b0 = [0] * len(a)
    b1 = list(a)
    hits = {1: next((i for i, v in enumerate(b1) if v), -1)}
    for g in range(2, Gmax + 1):
        b2 = [b0[t + 1] ^ (b1[t] | b0[t]) for t in range(len(b1) - 1)]
        hits[g] = next((i for i, v in enumerate(b2) if v), -1)
        b0, b1 = b1, b2
    return hits

h2 = scalar_backcol_hits(scalar_wfm_a(2, 1, 60), 32)
assert h2[5] == 0 and h2[21] == 3 and max(h2.values()) == 6 and h2[8] == 6
h4_3 = scalar_backcol_hits(scalar_wfm_a(4, 3, 60), 32)
h4_5 = scalar_backcol_hits(scalar_wfm_a(4, 5, 60), 32)
assert max(h4_3[5], h4_5[5]) == 4 and max(h4_3[21], h4_5[21]) == 1 and max(max(h4_3.values()), max(h4_5.values())) == 4
print("3. Scalar WFM two-white-wheel backCol audit (k0=2, 4, g=1..32): EXACT MATCH")

# 3. Scalar audit of odd-weight P=2 drivers behind white wheel (k0=4, 5)
def sim_driver(k0, mask, drv, Hcap=100):
    P = len(drv)
    row = [0] + [(mask >> i) & 1 for i in range(k0 - 1)] + [0] * (Hcap + 4)
    for t in range(Hcap):
        if t % 2 == 0 and row[1] == 0:
            return t
        wpos = k0 + t
        row[wpos] = 0
        row[wpos + 1] = drv[t % P]
        nxt = [0] * len(row)
        for k in range(1, wpos + 1):
            nxt[k] = row[k + 1] ^ (row[k] | row[k - 1])
        row = nxt
    return Hcap

m4 = max(sim_driver(4, m, d) for m in (3, 5) for d in ([0, 1], [1, 0]))
m5 = max(sim_driver(5, m, d) for m in range(1, 16, 2) for d in ([0, 1], [1, 0]) if sim_driver(5, m, [0], 5) == 5)
assert m4 == 16 and m5 == 12, f"got m4={m4}, m5={m5}"
print("4. Scalar odd-weight P=2 doubling-driver audit (k0=4 -> 16, k0=5 -> 12): EXACT MATCH")

# 4. Scalar audit of eastern right-edge periods for single seed (j=0..15)
def seed_east_exp(J=15, T=512):
    R = [[0] * T for _ in range(J + 1)]
    for t in range(T):
        R[0][t] = 1
    for j in range(1, J + 1):
        for t in range(T - 1):
            p1 = R[j - 1][t]
            p2 = R[j - 2][t] if j >= 2 else 0
            R[j][t + 1] = R[j][t] ^ (p1 | p2)
    exps = []
    for j in range(J + 1):
        for e in range(9):
            P = 1 << e
            if all(R[j][t + P] == R[j][t] for t in range(T - P)):
                exps.append(e)
                break
    return exps

exps = seed_east_exp(15)
assert exps == [0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 6, 6, 6, 6, 7], f"got {exps}"
print("5. Scalar single-seed eastern ray period audit (j=0..15): EXACT MATCH")
print("ALL INDEPENDENT SCALAR AUDITS PASSED.")