"""Post-hoc summaries of the forced-bit runs (claudeCloud, K137; written after registration, not registered).

usage: forced_profile.py EXACT_EAST_BITS.tsv FILE...
FILE... are forced_sat.py stream files. Prints three tables:
  1. forced rate by depth band, per horizon, with standard errors (rows are independent fair rows);
  2. the forced fraction F(L)/L, the share of rows with F >= L/8, and the largest per-row count;
  3. local growth between successive horizons, including the exact counts at L = 8, 9 from
     EXACT_EAST_BITS.tsv: increment per tick, increment per doubling, and the local exponent
     log(F(L2)/F(L1)) / log(L2/L1), each with a delta-method standard error.
"""
import sys, math
from collections import defaultdict

exact = {}
for line in open(sys.argv[1]):
    p = line.rstrip("\n").split("\t")
    if p[0].isdigit():
        exact[int(p[0])] = float(p[3])
rows = defaultdict(list)
for path in sys.argv[2:]:
    for line in open(path):
        p = line.rstrip("\n").split("\t")
        if len(p) == 6:
            rows[int(p[0])].append(p[4])

def mean_se(xs):
    n = len(xs); m = sum(xs) / n
    v = sum((x - m) ** 2 for x in xs) / (n - 1) if n > 1 else float("nan")
    return m, math.sqrt(v / n)

bands = [(1, 1), (2, 2), (3, 4), (5, 8), (9, 16), (17, 32), (33, 64), (65, 128), (129, 256)]
print("# 1. forced rate by depth band (mean over depths in the band), s.e. in brackets")
print("L\trows\t" + "\t".join(f"{a}-{b}" if a != b else f"{a}" for a, b in bands))
for L in sorted(rows):
    R = rows[L]; out = []
    for a, b in bands:
        if a > L:
            out.append("-"); continue
        b2 = min(b, L)
        m, se = mean_se([sum(int(f[j - 1]) for j in range(a, b2 + 1)) / (b2 - a + 1) for f in R])
        out.append(f"{m:.4f} ({se:.4f})")
    print(f"{L}\t{len(R)}\t" + "\t".join(out))

print("\n# 2. forced fraction")
print("L\trows\tF/L\tse\tshare_F>=L/8\tlargest_F")
stats = {}
for L in sorted(rows):
    F = [f.count("1") for f in rows[L]]
    m, se = mean_se(F); stats[L] = (m, se)
    print(f"{L}\t{len(F)}\t{m / L:.4f}\t{se / L:.4f}\t{sum(x >= L / 8 for x in F) / len(F):.4f}\t{max(F)}")

print("\n# 3. local growth between horizons (exact rows have s.e. 0)")
print("L1\tL2\tF1\tF2\tper_tick\tse\tper_doubling\tse\texponent\tse")
pts = [(L, exact[L], 0.0) for L in (8, 9) if L in exact] + [(L, *stats[L]) for L in sorted(stats)]
pts = [p for p in pts if p[0] != 9 or 8 not in exact]  # keep one exact anchor
for (L1, F1, s1), (L2, F2, s2) in zip(pts, pts[1:]):
    d = F2 - F1; sd = math.hypot(s1, s2); lg = math.log2(L2 / L1)
    ex = math.log(F2 / F1) / math.log(L2 / L1)
    sex = math.hypot(s1 / F1, s2 / F2) / math.log(L2 / L1)
    print(f"{L1}\t{L2}\t{F1:.4f}\t{F2:.4f}\t{d / (L2 - L1):.5f}\t{sd / (L2 - L1):.5f}\t"
          f"{d / lg:.3f}\t{sd / lg:.3f}\t{ex:.3f}\t{sex:.3f}")
