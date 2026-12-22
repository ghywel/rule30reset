"""Independent checks of the fair-row constants c(k) (claudeM5, M331).

c(k) = E[s(k,0) s(0,-k)] over fair initial rows, spins s = +1 white, -1 black.
1. Direct enumeration in physical coordinates with the standard rule a xor (b or c), k <= 9.
2. Monte Carlo of the claim that the population of a fair row has lag-k autocorrelation c(k):
   wide random rows, exact light cones, sums over the null-ray transported window.
usage: python3 -I cfair.py
"""
import numpy as np


def apex_bias(k):
    n = 2 * k + 1
    idx = np.arange(1 << n, dtype=np.int64)
    cells = [((idx >> i) & 1).astype(np.uint8) for i in range(n)]  # cells[0] is site -k
    west = cells[0].astype(np.int64)
    row = cells
    for _ in range(k):
        row = [row[i] ^ (row[i + 1] | row[i + 2]) for i in range(len(row) - 2)]
    apex = row[0].astype(np.int64)
    s_apex, s_west = 1 - 2 * apex, 1 - 2 * west
    total = int((s_apex * s_west).sum())  # c(k) * 2^n
    # any other single input has zero correlation
    others = [int((s_apex * (1 - 2 * cells[i].astype(np.int64))).sum()) for i in range(1, n)]
    return total, n, others


def monte_carlo(k_max, samples, width, seed):
    rng = np.random.default_rng(seed)
    out = {}
    x = rng.integers(0, 2, size=(samples, width + 2 * k_max), dtype=np.uint8)
    s0 = (1 - 2 * x[:, :width].astype(np.int64)).sum(axis=1)  # window [0, width) at time 0
    row = x
    for k in range(1, k_max + 1):
        row = row[:, :-2] ^ (row[:, 1:-1] | row[:, 2:])  # row[:, i] is site i + k, the null ray from i
        sk = (1 - 2 * row[:, :width].astype(np.int64)).sum(axis=1)
        out[k] = float(np.corrcoef(s0, sk)[0, 1])
    return out


if __name__ == "__main__":
    for k in range(1, 10):
        total, n, others = apex_bias(k)
        assert all(v == 0 for v in others), (k, others)
        num = total // 2  # report as c(k) * 4^k, the form of nullray.txt
        assert num * 2 == total
        print(f"k={k} c*4^k={num} c={total / 2**n:.9f} other inputs uncorrelated")
    mc = monte_carlo(8, 20000, 2000, 20261222)
    for k, v in mc.items():
        print(f"Monte Carlo k={k}: population lag correlation {v:+.4f}")
