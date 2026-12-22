"""Compare the single seed's population with the fair-row constants c(k) (claudeM5, M331).

usage: python3 -I analysis.py ROWS.bin NULLRAY.txt
ROWS.bin is written by disp_scan. Bands are (A, 2A]. The remainder is the row east of the exact 32-periodic
western prefix found at each tick. All figures are MEASURED and descriptive.
"""
import sys
import numpy as np

rec = np.fromfile(sys.argv[1], dtype="<u4").reshape(-1, 8).astype(np.int64)
t, B, C, Bw, KW, KB, R, H = rec.T
assert np.array_equal(t, np.arange(1, len(t) + 1))
# the two exact laws, again from the records
assert np.all(B[:-1] + B[1:] + KW[:-1] == 2 * t[:-1] + 3 + KB[:-1])
assert np.all(B[1:] == 3 * R[:-1] - 2 * H[:-1])

c = {}
for line in open(sys.argv[2]):
    if line.startswith("k="):
        k = int(line.split()[0][2:])
        num, den = line.split()[1][2:].split("/2^")
        c[k] = int(num) / 2 ** int(den)

W = 2 * t + 1
E = B - (t + 1)
Y = E / np.sqrt(W)                       # whole row
Wr = W - C
X = (B - Bw - Wr / 2) / np.sqrt(np.maximum(Wr, 1))  # remainder east of the periodic prefix


def lagcorr(z, k):
    a, b = z[:-k], z[k:]
    return float(np.corrcoef(a, b)[0, 1])


def blockratio(z, m):
    n = len(z) // m
    s = z[: n * m].reshape(n, m).sum(axis=1)
    return float(s.var() / (m * z.var()))


K = max(c)
print("fair c(k):", " ".join(f"{c[k]:+.4f}" for k in range(1, K + 1)))
for p in range(12, 20):
    A = 1 << p
    sel = (t > A) & (t <= 2 * A)
    if sel.sum() < A:
        continue
    y, x = Y[sel], X[sel]
    e = E[sel].astype(float)
    w = W[sel].astype(float)
    r = (R[sel] - w / 4) / np.sqrt(w)
    h = (H[sel] - w / 8) / np.sqrt(w)
    en = e / np.sqrt(w)
    sR = float(np.cov(r, en)[0, 1] / en.var())
    sH = float(np.cov(h, en)[0, 1] / en.var())
    print(f"\nband ({A}, {2*A}]  prefix share at end {C[sel][-1] / W[sel][-1]:.4f}")
    print(f"  std whole {y.std():.4f}  remainder {x.std():.4f}  corr(whole,remainder) {np.corrcoef(y, x)[0, 1]:+.4f}")
    print("  lag   fair c(k)   remainder   whole")
    for k in list(range(1, 17)) + [31, 32, 33, 64]:
        ck = f"{c[k]:+.4f}" if k in c else "   n/a "
        print(f"  {k:3d}   {ck}     {lagcorr(x, k):+.4f}    {lagcorr(y, k):+.4f}")
    print(f"  channels on whole rows: slope of runs on E {sR:+.4f}, of isolated whites {sH:+.4f}, "
          f"so 3R-2H gives {3*sR - 2*sH:+.4f}")
    print("  block-sum variance ratio, remainder: " +
          "  ".join(f"m={m}: {blockratio(x, m):.3f}" for m in (16, 64, 256)))
fair_block = {m: 1 + 2 * sum(c[k] * (1 - k / m) for k in c if k < m) for m in (16, 64, 256)}
print("\nfair block-sum ratios from c(k) alone:", "  ".join(f"m={m}: {v:.3f}" for m, v in fair_block.items()))
