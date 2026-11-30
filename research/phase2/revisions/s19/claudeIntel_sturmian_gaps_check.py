"""N51 (claudeIntel). A numerical control on the hand step of sturmian-gaps.md: a lower or upper mechanical word of
irrational slope alpha in (1/11, 1/10), from a black pulse, has white gaps of 9 or 10 only. Its gap word (B = 10)
omits BB when beta = 1/alpha - 10 < 1/2 and AA when beta > 1/2, and B occurs on both pulse-index parities. Exact
rational arithmetic on long prefixes; random slopes are stand-ins for irrationals (the check is of the bookkeeping)."""
from fractions import Fraction as Q
import math, random
random.seed(51)
def mech(alpha, rho, n, upper):
    f = (lambda x: math.ceil(x) - 1) if upper else math.floor
    return [f((k + 1) * alpha + rho) - f(k * alpha + rho) for k in range(n)]
bad = 0; cases = 0; slow = []
for trial in range(400):
    alpha = Q(1, 11) + Q(random.randrange(1, 10**9), 10**9) * (Q(1, 10) - Q(1, 11))
    rho = Q(random.randrange(0, 10**9), 10**9)
    for upper in (False, True):
        w = mech(alpha, rho, 40000, upper)
        p = [i for i, x in enumerate(w) if x == 1]
        gaps = [p[i + 1] - p[i] - 1 for i in range(len(p) - 1)]
        b = [g == 10 for g in gaps]
        beta = 1 / alpha - 10
        ok = set(gaps) <= {9, 10}
        if beta < Q(1, 2): ok &= not any(b[i] and b[i + 1] for i in range(len(b) - 1))
        if beta > Q(1, 2): ok &= not any((not b[i]) and (not b[i + 1]) for i in range(len(b) - 1))
        ok &= abs(sum(b) / len(b) - float(beta)) < 0.01
        par = any(b[i] for i in range(0, len(b), 2)) and any(b[i] for i in range(1, len(b), 2))
        if not par: slow.append((float(beta), sum(b)))
        cases += 1; bad += not ok
print(f"{cases} mechanical words (400 slopes in (1/11, 1/10), lower and upper): alphabet, balance and frequency failures {bad}")
print(f"B on only one pulse-index parity within the prefix: {len(slow)} words, beta and B count {slow}")
print("(expected for beta near 1/10 or near 0, where rotation by 2*beta needs more than the prefix to change parity)")
