"""Aggregate forced_sat.py stream files (claudeCloud, K136).

usage: aggregate_forced.py OUT_PROFILE_TSV FILE...
Prints, per horizon L: rows, mean forced count F(L), its standard error, the per-tick increment
from the previous horizon, rates at chosen depths, the deepest forced depth seen, the largest
binomial tail P(Bin(L,1/2) <= L-j) at the deepest forced depth (a forced bit needs its single flip to
arrive, so HealingRecord gives rate(j) <= that tail), and the mean seconds per row.
Writes the full per-depth rates to OUT_PROFILE_TSV.
"""
import sys, math
from collections import defaultdict

def binom_tail(L, k):
    # P(Bin(L,1/2) <= k)
    if k < 0:
        return 0.0
    return sum(math.comb(L, i) for i in range(0, min(k, L) + 1)) / 2 ** L

rows = defaultdict(list)
for path in sys.argv[2:]:
    for line in open(path):
        p = line.rstrip('\n').split('\t')
        if len(p) != 6:
            continue
        L, seed, k, f, flags, sec = int(p[0]), int(p[1]), int(p[2]), int(p[3]), p[4], float(p[5])
        assert len(flags) == L and flags.count('1') == f
        rows[L].append((seed, k, f, flags, sec))
prev = None
with open(sys.argv[1], 'w') as out:
    out.write("L\tj\trate\tbinomial_tail\n")
    print("L\trows\tF\tse\tincrement_per_tick\tf1\tf2\tf4\tf8\tf16\tf32\tdeepest_forced\ttail_at_deepest\tsec_per_row")
    for L in sorted(rows):
        R = rows[L]; n = len(R)
        assert len({(s, k) for s, k, *_ in R}) == n
        F = [r[2] for r in R]
        m = sum(F) / n
        se = math.sqrt(sum((x - m) ** 2 for x in F) / (n - 1) / n) if n > 1 else float('nan')
        rate = [sum(int(r[3][j]) for r in R) / n for j in range(L)]
        for j in range(L):
            out.write(f"{L}\t{j+1}\t{rate[j]:.6f}\t{binom_tail(L, L - (j + 1)):.3e}\n")
        forced_depths = [j + 1 for j in range(L) if rate[j] > 0]
        deepest = max(forced_depths) if forced_depths else 0
        maxtail = binom_tail(L, L - deepest) if forced_depths else 1.0
        inc = (m - prev[1]) / (L - prev[0]) if prev else float('nan')
        pick = [rate[j - 1] if j <= L else float('nan') for j in (1, 2, 4, 8, 16, 32)]
        print(f"{L}\t{n}\t{m:.4f}\t{se:.4f}\t{inc:.5f}\t" + "\t".join(f"{x:.4f}" for x in pick) +
              f"\t{deepest}\t{maxtail:.2e}\t{sum(r[4] for r in R)/n:.1f}")
        prev = (L, m)
