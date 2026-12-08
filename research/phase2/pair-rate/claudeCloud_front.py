# How fast, and how steadily, does a one-cell change spread west on a fair Rule 30 row?
#
# Rule 30: new(i) = old(i-1) XOR (old(i) OR old(i+1)).
# Two copies of a fair row that differ in one cell. The reach at tick t is how far
# west of that cell the westmost differing site lies. The row is 4T+8 cells wide
# with the changed cell in the middle, so that nothing from the two ends can meet
# the differing sites within T ticks.
#
# Prints mean and variance of the reach at t = T/16, T/8, T/4, T/2, T, the drift
# mu = mean reach(T)/T, the spread sigma^2 = Var(reach(T) - reach(T/4)) / (3T/4),
# and mu^2 / (2 sigma^2 ln 2), the cost in bits per tick of holding a walker with
# that drift and spread still.
#
# Usage: python3 claudeCloud_front.py T SAMPLES SEED
import sys, math
import numpy as np
T = int(sys.argv[1]); S = int(sys.argv[2]); seed = int(sys.argv[3])
rng = np.random.default_rng(seed)
W = 4 * T + 8; mid = 2 * T + 4
marks = [T // 16, T // 8, T // 4, T // 2, T]
reach = {}
CH = 500
for t in marks: reach[t] = []
for s0 in range(0, S, CH):
    n = min(CH, S - s0)
    A = rng.integers(0, 2, size=(n, W), dtype=np.uint8); B = A.copy(); B[:, mid] ^= 1
    for t in range(T + 1):
        if t in reach:
            lo, hi = mid - t, mid + t + 1
            reach[t].append(mid - (lo + (A[:, lo:hi] ^ B[:, lo:hi]).argmax(axis=1)))
        if t == T: break
        A[:, 1:-1] = A[:, :-2] ^ (A[:, 1:-1] | A[:, 2:]); B[:, 1:-1] = B[:, :-2] ^ (B[:, 1:-1] | B[:, 2:])
r = {t: np.concatenate(reach[t]).astype(float) for t in marks}
print("T %d samples %d seed %d" % (T, S, seed))
for t in marks:
    print("t %5d  mean reach %9.3f  speed %.5f  variance %9.2f  variance/t %.4f" % (t, r[t].mean(), r[t].mean() / t, r[t].var(ddof=1), r[t].var(ddof=1) / t))
mu = r[T].mean() / T; mu_se = r[T].std(ddof=1) / math.sqrt(S) / T
inc = r[T] - r[T // 4]; s2 = inc.var(ddof=1) / (3 * T / 4); s2_se = s2 * math.sqrt(2 / (S - 1))
cost = mu * mu / (2 * s2 * math.log(2))
cost_se = cost * math.sqrt((2 * mu_se / mu) ** 2 + (s2_se / s2) ** 2)
print("drift mu = %.5f +- %.5f cells per tick" % (mu, mu_se))
print("spread sigma^2 = %.4f +- %.4f cells^2 per tick" % (s2, s2_se))
print("mu^2 / (2 sigma^2 ln 2) = %.5f +- %.5f bits per tick" % (cost, cost_se))
