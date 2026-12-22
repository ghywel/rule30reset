"""Where the triangle's steady black deficit sits (claudeM5, M332). Exploratory: not in the pushed predictions.

usage: python3 -I deficit.py ROWS.bin
ROWS.bin is written by disp_scan. For each row, the excess over half the width is split into the exact 32-periodic
western prefix (strip) and the rest (remainder). Means per row are reported by doubling band (A, 2A], with a
standard error for the remainder from means of 256-row blocks, which allows for the alternating correlations.
"""
import sys
import numpy as np

rec = np.fromfile(sys.argv[1], dtype="<u4").reshape(-1, 8).astype(np.int64)
t, B, C, Bw = rec[:, 0], rec[:, 1], rec[:, 2], rec[:, 3]
W = 2 * t + 1
whole = B - W / 2           # equals E + 1/2
strip = Bw - C / 2
rest = whole - strip
print(f"through t = {t[-1]}: total of t+1-B over all rows = {int((t + 1 - B).sum())}, "
      f"strip {-(strip.sum()):.1f}, remainder {-(rest.sum()):.1f} (deficits)")
print("band A, rows, mean excess per row: whole, strip, remainder (± s.e. from 256-row blocks), strip share of width")
for p in range(10, 20):
    A = 1 << p
    s = (t > A) & (t <= 2 * A)
    r = rest[s]
    m = len(r) // 256
    blocks = r[: m * 256].reshape(m, 256).mean(axis=1)
    se = blocks.std(ddof=1) / np.sqrt(m)
    print(f"2^{p:<3d} {s.sum():8d}  {whole[s].mean():9.2f} {strip[s].mean():9.2f} {r.mean():8.2f} ± {se:5.2f}"
          f"   {(C[s] / W[s]).mean():.4f}")
