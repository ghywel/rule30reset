#!/usr/bin/env python3
"""Exact 2-adic ruler split sieve for adjacent right-edge strikes (a-1, a-1) and (a, a)
on the single seed of Rule 30, plus power-of-2 and gap-scaling analysis (E15/E16).
"""
from __future__ import annotations
from collections import Counter, defaultdict

def step_edge(bits: int, width: int) -> int:
    """One step of the right-edge map T on bits 0..width-1 (bit k = R_k(t)).
    T(c)_0 = c_0, T(c)_1 = c_1 ^ c_0, T(c)_{k+2} = c_{k+2} ^ (c_{k+1} | c_k).
    """
    b0 = bits & 1
    b1 = ((bits >> 1) & 1) ^ b0
    out = b0 | (b1 << 1)
    # Vectorized: for k >= 2, bit k gets bit k ^ (bit k-1 | bit k-2)
    mask = (1 << width) - 1
    high = (bits ^ ((bits << 1) | (bits << 2))) & mask & ~3
    return out | high

def right_edge_merge_lag(a: int, max_lag: int, rows_edge: list[int], width: int) -> int | None:
    """Compute exact merger lag (row_merge - a) <= max_lag between strikes from (a-1, a-1) and (a, a)
    using ONLY right-edge depths 0..width-1. Returns None if not merged by lag max_lag
    (asserts neither strike exceeds width - 2).
    In right-edge depth d = t - x:
      - physical cell (t, x) has depth d = t - x.
      - left step (t, x) -> (t, x-1) INCREASES depth d by +1!
      - down step (t, x) -> (t+1, x) INCREASES depth d by +1!
      Wait: check! (t+1) - x = (t - x) + 1!
      So in right-edge depth d:
        one_row(t, d): walk left while bit (d+1) is 1 (increasing d by +1 each left step),
        then step down to row t+1 (increasing d by +1)!
    """
    def one_row(t: int, d: int) -> int:
        r = rows_edge[t]
        assert (r >> d) & 1
        while (r >> (d + 1)) & 1:
            d += 1
            assert d + 2 < width, f"width {width} exceeded at t={t}, a={a}"
        return d + 1

    d1 = one_row(a - 1, 0)  # strike from (a-1, a-1) at row a
    d2 = 0                  # strike from (a, a) at row a
    # Wait: could they ALREADY merge on row a? (i.e. (a, a) walks left into d1?!)
    # Check! At row a, d2 = 0 is black; after walking left on row a, its left end is `end2`.
    # Both land on row a+1 at `end + 1`! So they merge at row a (during horizontal walk) iff
    # `one_row(a, d1) == one_row(a, d2)`!
    # Wait: if a is odd, d1 = one_row(a-1, 0) = 1 (since a-1 is even, R_1(a-1)=0, so (a-1,a-1) goes straight down to depth 1!).
    # And at row a (odd), R_1(a)=1, so d2=0 walks left to depth 1 = d1 -> merged ON ROW a (lag 0 in row, lag 1 in next-row arrival)!
    # Let's match rays_census.cpp convention: lag = (row where both first arrive at same cell in next_live) - a!
    # In rays_census.cpp: at row t = a-1, (a-1,a-1) advances to row a; at row t = a, both are in row a and advance to row a+1.
    # If they meet at row a (odd a), they merge during t=a -> next_live at row a+1 -> split_merge_row = a + 1 -> lag = 1!
    # Wait: for even a, R_1(a) = 0, so at row a, d2=0 goes straight down to d2'=1 at row a+1, while d1 >= 2 -> lag >= 2!
    for lag in range(1, max_lag + 1):
        d1 = one_row(a + lag - 1, d1)
        d2 = one_row(a + lag - 1, d2)
        if d1 == d2:
            return lag
    return None

def main():
    # Compute exact right-edge bits up to t = 50000 with width = 128 bits (more than enough for max_lag <= 15!)
    N = 45000
    W = 128
    rows_edge = [0] * (N + 30)
    cur = 1
    for t in range(N + 30):
        rows_edge[t] = cur
        cur = step_edge(cur, W)

    # Verify least periods of right diagonals R_0..R_15
    print("=== 1. Exact periods of right-edge diagonals R_0..R_14 ===")
    periods = []
    for k in range(15):
        # find least period dividing 2^k
        p = 1
        while p < (1 << k):
            if all(((rows_edge[t] >> k) & 1) == ((rows_edge[t + p] >> k) & 1) for t in range(min(4096, N - p))):
                break
            p *= 2
        periods.append(p)
        print(f"  R_{k:2d}: least period p_{k} = {p}")

    # Compute exact lag <= 14 for all a in [1, 43943]
    print("\n=== 2. Exact 2-adic periodicity of finite-lag right-edge mergers (lags 1..12) ===")
    lags = {}
    for a in range(1, 43944):
        lags[a] = right_edge_merge_lag(a, 12, rows_edge, W)

    # For each lag L in 1..12, find the EXACT modulus M = 2^m such that (lags[a] == L) is strictly periodic mod M
    # for all a >= M (check a in [M, 43943], AND check if it holds from a >= 1!)
    surviving_classes = {0}  # mod 1
    mod = 1
    for L in range(1, 13):
        # Find exact period of indicator I_L(a) := (lags[a] == L)
        cnt_L = sum(1 for a in range(1, 43944) if lags[a] == L)
        if cnt_L == 0:
            print(f"  lag {L:2d}: count=    0 (IMPOSSIBLE)")
            continue
        # Test powers of 2 from 2 up to 16384
        found_M = None
        for m in range(1, 15):
            M = 1 << m
            # Check if periodic for all a in [1, 43943 - M] (wait: check both a>=1 and a>=M)
            if all((lags[a] == L) == (lags[a + M] == L) for a in range(1, 43944 - M)):
                found_M = M
                break
        if found_M is not None:
            res = [r for r in range(found_M) if lags[r if r > 0 else found_M] == L]
            v2s = Counter((r & -r).bit_length() - 1 if r > 0 else -1 for r in res)
            print(f"  lag {L:2d}: count={cnt_L:5d}  EXACT PERIOD M={found_M:5d}  #residues={len(res):4d}/{found_M} "
                  f"({len(res)/found_M:.5f})  res_preview={res[:10]}  v2_dist={dict(sorted(v2s.items()))}")
        else:
            print(f"  lag {L:2d}: count={cnt_L:5d}  period > 16384")

    # Compute exact cumulative survival fraction after lags 1..K (for K=1..12) AND check which mod-64 / mod-128
    # classes survive lag <= 9!
    print("\n=== 3. Exact 2-adic ruler sieve survival mod 2^m (eliminating lags 1..9, exact mod 128!) ===")
    # Check if (lags[a] is None or lags[a] > 9) is strictly periodic mod 128!
    for maxK in [1, 2, 4, 5, 6, 9, 10, 11, 12]:
        # find least power of 2 period of "survives > maxK"
        surv_per = None
        for m in range(1, 15):
            M = 1 << m
            if all((lags[a] is None or lags[a] > maxK) == (lags[a + M] is None or lags[a + M] > maxK)
                   for a in range(1, 43944 - M)):
                surv_per = M
                break
        if surv_per:
            surv_res = [r for r in range(surv_per) if lags[r if r > 0 else surv_per] is None or lags[r if r > 0 else surv_per] > maxK]
            print(f"  survives lag > {maxK:2d}: EXACT PERIOD M={surv_per:5d}, surviving={len(surv_res):4d}/{surv_per} "
                  f"({100.0*len(surv_res)/surv_per:.3f}%)")
            if surv_per <= 64:
                print(f"      surviving residues mod {surv_per}: {surv_res}")

    # Check the EXACT v2 survival distribution after lag <= 9 (exact mod 128) and lag <= 12 (mod 4096/8192)
    print("\n=== 4. Why v2=5 dropped! Exact sieve survival by v2(a) for lags <= 9 and <= 12 ===")
    print("v2   W(2^v2)   surv_lag>6   surv_lag>9   surv_lag>12   (obs_perm_246 / total_even_v2)")
    # Read actual 246 splits from rays_census? Better: compute directly for a in [2, 43942]
    for e in range(1, 12):
        step = 1 << (e + 1)
        start = 1 << e
        ts = list(range(start, 43944, step))
        s6 = sum(1 for a in ts if lags[a] is None or lags[a] > 6) / len(ts)
        s9 = sum(1 for a in ts if lags[a] is None or lags[a] > 9) / len(ts)
        s12 = sum(1 for a in ts if lags[a] is None or lags[a] > 12) / len(ts)
        # Check exact white run length W(2^e)
        r = rows_edge[start]
        w = 0
        while not ((r >> (1 + w)) & 1):
            w += 1
        print(f"{e:2d}   {w:7d}   {100*s6:9.2f}%   {100*s9:9.2f}%   {100*s12:10.2f}%")

    # Also check ALL powers of 2: a = 2^1 .. 2^15!
    print("\n=== 5. Right-edge initial separation d1(2^e) at row 2^e (black run of 2^e - 1 vs white run W(2^e)) ===")
    print("e    a=2^e   black_run(a-1)   W(a)   d1_at_row_a   lag_<=12")
    for e in range(1, 16):
        a = 1 << e
        rm1 = rows_edge[a - 1]
        br = 0
        while (rm1 >> br) & 1:
            br += 1
        ra = rows_edge[a]
        w = 0
        while not ((ra >> (1 + w)) & 1):
            w += 1
        d1 = br  # walk left br-1 steps to depth br-1, then down to depth br at row a!
        print(f"{e:2d}   {a:5d}   {br:14d}   {w:4d}   {d1:11d}   {lags.get(a)}")

if __name__ == "__main__":
    main()
