"""Draw K136's two measured panels (claudeCloud, K136).

usage: draw_bounds.py OUT.png CERT_EXACT.tsv MULT_SAMPLED.tsv FORCED_SUMMARY.tsv HEALING.tsv EAST_BITS.tsv LEVELS.tsv
Left: lower bounds on twice the least next-colour error, exact (all cones, t <= 12) and sampled (t <= 2048),
with the touched fraction that caps every single-flip certificate. Sampled points are averaged in windows of
ticks [2^k, 2^(k+1)).  Right: forced eastern bits F(L) against the information G(L) and the mean record E R(L).
"""
import sys, math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

out, cert, mult, forced, heal, eastbits, levels = sys.argv[1:8]
def table(path, sep="\t"):
    rows = [l.rstrip("\n").split(sep) for l in open(path) if l.strip() and not l.startswith("#")]
    return rows[0], rows[1:]
h, r = table(cert)
ex = {k: np.array([float(x[h.index(k)]) for x in r]) for k in ("t", "S44_fixed", "mult", "adaptive", "endpoint", "2e", "touched")}
h, r = table(mult)
n = np.array([int(x[0]) for x in r]); ED = np.array([float(x[1]) for x in r]); ED2 = np.array([float(x[2]) for x in r])
ppos = np.array([float(x[3]) for x in r]); single = np.array([float(x[4]) for x in r])
def windows(y):
    xs, ys = [], []
    k = 4
    while 2 ** (k + 1) - 1 <= n.max():  # complete windows only
        m = (n >= 2 ** k) & (n < 2 ** (k + 1))
        xs.append(math.sqrt(2 ** k * (2 ** (k + 1) - 1))); ys.append(y[m].mean())
        k += 1
    return np.array(xs), np.array(ys)
mult_s = np.where(2 * ED2 - ED > 0, ED * ED / np.maximum(2 * ED2 - ED, 1e-300), 0)
surface, ink, muted = "#fcfcfb", "#0b0b0b", "#52514e"
blue, orange, aqua, violet = "#2a78d6", "#eb6834", "#1baf7a", "#6250d6"
fig, (a, b) = plt.subplots(1, 2, figsize=(11.5, 4.9), dpi=150, facecolor=surface)
for ax in (a, b):
    ax.set_facecolor(surface)
    for s in ax.spines.values(): s.set_color(muted)
    ax.tick_params(colors=muted)
    ax.grid(True, which="major", color="#e4e3df", lw=0.6)
a.set_xscale("log"); a.set_yscale("log")
a.plot(ex["t"], ex["2e"], color=ink, lw=2, marker="o", ms=3.5, label="twice the least error (truth, exact)")
a.plot(ex["t"], ex["endpoint"], color=blue, lw=2, label="endpoint certificate (exact)")
a.plot(ex["t"], ex["adaptive"], color=aqua, lw=2, label="adaptive source, I443 (exact)")
x, y = windows(mult_s)
a.plot(np.r_[ex["t"], x], np.r_[ex["mult"], y], color=orange, lw=2, label="all sources, K136 (exact, then sampled)")
x, y = windows(single)
a.plot(np.r_[ex["t"], x], np.r_[ex["S44_fixed"], y], color=violet, lw=2, label="one source, S44 (exact, then sampled)")
x, y = windows(ppos)
a.plot(np.r_[ex["t"], x], np.r_[ex["touched"], y], color=muted, lw=1.5, ls=(0, (4, 3)),
       label="touched by any arrival: caps every single-flip certificate")
a.set_ylim(3e-4, 0.8)  # room below the curves for the legend
a.set_xlabel("forecast tick t", color=ink); a.set_ylabel("probability", color=ink)
a.set_title("Single-flip certificates for the next centre colour", fontsize=10, color=ink, loc="left")
a.legend(fontsize=7.5, loc="lower left", frameon=True, framealpha=1, facecolor=surface, edgecolor=muted)
h, r = table(forced)
FL = np.array([int(x[0]) for x in r]); FF = np.array([float(x[2]) for x in r]); FS = np.array([float(x[3]) for x in r])
h, r = table(eastbits)
EL = np.array([int(x[0]) for x in r]); EF = np.array([float(x[3]) for x in r])
h, r = table(levels)
lev = np.array([int(x[0]) for x in r]); eta = np.array([float(x[h.index("eta_next")]) for x in r])
G = np.cumsum(eta)
h, r = table(heal)
HT = np.array([int(x[0]) for x in r]); HR = np.array([float(x[1]) for x in r])
m = (HT >= 1) & (HT <= 384)
b.set_xscale("log"); b.set_yscale("log")
b.plot([1, 384], [0.5, 192], color=muted, lw=1.2, ls=(0, (4, 3)), label="L/2, a proved ceiling on E R(L) (HealingRecord)")
b.plot(HT[m], HR[m], color=blue, lw=2, label="mean record E R(L), an upper bound for G (sampled)")
b.plot(lev, G, color=ink, lw=2, marker="o", ms=3, label="information G(L) (exact)")
# I439: G(384) >= -log2 S(384) > 21.513648 bits (one-sided 99%, ideal random source). G is concave (its
# increments, the next eastern bit's entropy given a longer past, decrease), so G lies above the chord.
G26, top = G[lev == 26][0], 21.513648
Lc = np.arange(26, 385)
b.plot(Lc, ((384 - Lc) * G26 + (Lc - 26) * top) / 358, color=ink, lw=1.5, ls=(0, (1.2, 2)),
       label="G(L) lies above this chord to I439's 21.51 bits (sampled, 99%)")
b.plot([384], [top], marker="^", color=ink, ms=6, ls="none")
b.plot(EL, EF, color=orange, lw=2, marker="o", ms=3, label="forced eastern bits F(L), a lower bound (exact)")
b.errorbar(FL, FF, yerr=2 * FS, color=orange, lw=2, marker="s", ms=4, capsize=3, ls="--",
           label="forced eastern bits F(L) (sampled, ±2 s.e.)")
b.set_xlabel("ticks observed L", color=ink); b.set_ylabel("bits (or cells)", color=ink)
b.set_title("Forced bits fall behind the information", fontsize=10, color=ink, loc="left")
b.legend(fontsize=7.5, loc="upper left", frameon=True, framealpha=1, facecolor=surface, edgecolor=muted)
fig.tight_layout(); fig.savefig(out, facecolor=surface)
print("drawn")
