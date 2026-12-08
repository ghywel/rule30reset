# Summary of claudeCloud_agree_mc output: the agreement curve S(L), the loss rate
# in bits per tick over doubling windows with a standard error across runs, the
# comparison with the exact curve from claudeCloud_pair_rate (levels.tsv), and the
# depth of the first differing site among pairs that still agree.
#
# Usage: python3 claudeCloud_agree_summary.py PREFIX P [LEVELS.tsv]
import sys, math
prefix = sys.argv[1]; P = int(sys.argv[2])
lines = list(open(prefix + "-deaths.tsv"))[1:]
d = [list(map(int, l.split("\t")[1:])) for l in lines]
T = len(d); R = len(d[0])
bits = [[-math.log2(1 - d[t][r] / P) for r in range(R)] for t in range(T)]
def mean_se(xs):
    m = sum(xs) / len(xs)
    return m, (sum((x - m) ** 2 for x in xs) / (len(xs) - 1) / len(xs)) ** 0.5 if len(xs) > 1 else 0.0
cum = [[0.0] * R]
for t in range(T): cum.append([cum[-1][r] + bits[t][r] for r in range(R)])
print("runs %d, pairs per run %d, ticks %d" % (R, P, T))
if len(sys.argv) > 3:
    rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[3])][1:]
    Q = {0: 1}
    for r in rows: Q[int(r[0])] = int(r[12])
    S = {0: 1.0}
    for L in range(1, max(Q) + 1): S[L] = sum(4 ** (L - j) * Q[j] for j in range(L + 1)) / 8 ** L
    print("\nAgainst the exact curve: -log2 S(L)")
    print("  L   exact      Monte Carlo (s.e.)   difference in s.e.   | bits at tick L-1: exact, Monte Carlo (s.e.)")
    for L in range(1, min(T, max(Q)) + 1):
        m, se = mean_se(cum[L]); ex = -math.log2(S[L])
        pm, pse = mean_se(bits[L - 1]); pe = math.log2(S[L - 1] / S[L])
        print("  %2d  %.6f  %.6f (%.6f)  %+5.1f                | %.5f  %.5f (%.5f)  %+5.1f" % (L, ex, m, se, (m - ex) / se if se else 0, pe, pm, pse, (pm - pe) / pse if pse else 0))
print("\nLoss rate over windows of ticks [a, b): mean bits per tick (s.e. across runs)")
a = 16
while a < T:
    b = min(2 * a, T)
    per = [(cum[b][r] - cum[a][r]) / (b - a) for r in range(R)]
    m, se = mean_se(per)
    print("  [%5d, %5d)  %.5f (%.5f)   times sqrt(a*b)^0.5: %.4f" % (a, b, m, se, m * math.sqrt(math.sqrt(a * b))))
    a = b
m, se = mean_se(cum[T])
print("\n-log2 S(%d) = %.3f (%.3f)" % (T, m, se))
print("\nDepth of the first differing site among agreeing pairs")
dl = [l.rstrip("\n").split("\t") for l in open(prefix + "-depth.tsv")]
hdr, rows = dl[0], dl[1:]
print("  tick   pairs    mean depth   site 1 differs   beyond the row   median bin (sites)")
for r in rows:
    t = int(r[0]); cnt = int(r[1]); h = list(map(int, r[4:])); tot = sum(h)
    acc = 0; med = None
    for i, x in enumerate(h[:-1]):
        acc += x
        if med is None and acc * 2 >= cnt: med = i
    lo = 1 if med == 0 else 2 ** (med - 1) + 1; hi = 2 ** med if med is not None else 0
    print("  %5d  %7d  %9.2f    %.4f           %.5f          %d-%d" % (t, cnt, float(r[2]), int(r[3]) / max(cnt, 1), h[-1] / max(tot, 1), lo, hi))
