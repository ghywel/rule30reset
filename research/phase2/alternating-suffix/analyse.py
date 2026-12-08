#!/usr/bin/env python3
"""K138/K139: analyse the alternating-suffix census written by stripes.cpp.

Usage:  python3 analyse.py RUNDIR [FIGDIR]

RUNDIR holds the outputs of stripes.cpp with these prefixes:
  S   the single cell:  S-census.tsv, S-records.tsv, S-lineage.tsv, S-centre-runs.tsv,
                        S-record-<L>.txt and S.log (the program's standard error)
  F<seed>  fair rows:   F<seed>-census.tsv, F<seed>-lineage.tsv and F<seed>.log, any number of seeds
It prints the tables of the note and, given FIGDIR, draws census.svg and record-stripe.svg there.
Only the standard library, numpy (figures) and matplotlib (figures) are used.
"""
import glob
import math
import os
import re
import sys

BANDS = [(10, 11), (12, 15), (16, 160)]
METRICS = ["birth/L", "lock share", "launch share"]       # the registered comparisons
FIRST = 600                                                 # stripes.cpp analyses runs from tick 600


# ---------- small statistics ----------
def gammq(a, x):
    """Upper regularised incomplete gamma Q(a, x) (series or continued fraction)."""
    if x <= 0:
        return 1.0
    gln = math.lgamma(a)
    if x < a + 1:
        ap, s, d = a, 1.0 / a, 1.0 / a
        for _ in range(10000):
            ap += 1
            d *= x / ap
            s += d
            if abs(d) < abs(s) * 1e-15:
                break
        return max(0.0, 1.0 - s * math.exp(-x + a * math.log(x) - gln))
    b = x + 1 - a
    c = 1e300
    d = 1.0 / b
    h = d
    for i in range(1, 10000):
        an = -i * (i - a)
        b += 2
        d = an * d + b
        d = 1e-300 if abs(d) < 1e-300 else d
        c = b + an / c
        c = 1e-300 if abs(c) < 1e-300 else c
        d = 1.0 / d
        de = d * c
        h *= de
        if abs(de - 1) < 1e-15:
            break
    return math.exp(-x + a * math.log(x) - gln) * h


def chi2_geometric(counts):
    """Run lengths against P(k) = 2^-k: chi-square with a tail bin, all expected counts >= 5."""
    R = sum(counts.values())
    K = 1
    while R * 2.0 ** -(K + 1) >= 5:
        K += 1
    chi = 0.0
    for k in range(1, K + 1):
        e = R * 2.0 ** -k
        chi += (counts.get(k, 0) - e) ** 2 / e
    tail_o = sum(v for k, v in counts.items() if k > K)
    tail_e = R * 2.0 ** -K
    chi += (tail_o - tail_e) ** 2 / tail_e
    return R, K, chi, K, gammq(K / 2.0, chi / 2.0)


def mean_se(vals):
    n = len(vals)
    if n == 0:
        return float("nan"), float("nan")
    m = sum(vals) / n
    if n < 2:
        return m, float("nan")
    v = sum((x - m) ** 2 for x in vals) / (n - 1)
    return m, math.sqrt(v / n)


def ratio_se(ys, xs):
    """Ratio of sums with its delta-method standard error over independent units."""
    X, Y = sum(xs), sum(ys)
    if X == 0:
        return float("nan"), float("nan")
    r = Y / X
    n = len(xs)
    if n < 2:
        return r, float("nan")
    s = sum((y - r * x) ** 2 for x, y in zip(xs, ys))
    return r, math.sqrt(s * n / (n - 1)) / X


# ---------- reading ----------
def read_tsv(path):
    with open(path) as f:
        head = f.readline().rstrip("\n").split("\t")
        rows = [dict(zip(head, ln.rstrip("\n").split("\t"))) for ln in f if ln.strip()]
    return rows


def read_log(path):
    out = {"done": None, "unexpected": 0}
    for ln in open(path):
        if "unexpected black-end step" in ln:
            out["unexpected"] += 1
        if "done:" in ln:
            out["done"] = ln.strip()
            for key, val in re.findall(r"(\w+)=(\d+)", ln):
                out[key] = int(val)
    return out


# ---------- sections ----------
def controls(rundir):
    print("## Controls (each must read zero)\n")
    print("| run | done line found | missing history | control failures | bad black-end steps | stderr step messages |")
    print("|---|---|---|---|---|---|")
    ok = True
    for path in sorted(glob.glob(os.path.join(rundir, "*.log"))):
        lg = read_log(path)
        name = os.path.basename(path)[:-4]
        vals = [lg.get("histMissing", -1), lg.get("controlFail", -1), lg.get("badStep", -1), lg["unexpected"]]
        ok &= lg["done"] is not None and all(v == 0 for v in vals)
        print(f"| {name} | {'yes' if lg['done'] else 'NO'} | " + " | ".join(str(v) for v in vals) + " |")
    print(f"\nAll controls zero: {'yes' if ok else 'NO'}\n")
    return ok


def singleton_census(rundir):
    rows = read_tsv(os.path.join(rundir, "S-census.tsv"))
    out = {}
    print("## The single cell's centre column: run lengths against the coin-toss law\n")
    print("| colour | runs | mean length | bins (last is a tail) | chi-square | degrees of freedom | p |")
    print("|---|---|---|---|---|---|---|")
    for col, key in (("black", "black_runs"), ("white", "white_runs")):
        counts = {int(r["length"]): int(r[key]) for r in rows if int(r[key])}
        R, K, chi, df, p = chi2_geometric(counts)
        mean = sum(k * v for k, v in counts.items()) / R
        out[col] = (counts, R, p)
        print(f"| {col} | {R:,} | {mean:.4f} | {K + 1} | {chi:.2f} | {df} | {p:.3f} |")
    print()
    counts = out["black"][0]
    R = out["black"][1]
    print("| length | black runs | coin-toss expectation | ratio |")
    print("|---|---|---|---|")
    for k in range(1, max(counts) + 1):
        e = R * 2.0 ** -k
        print(f"| {k} | {counts.get(k, 0):,} | {e:,.1f} | {counts.get(k, 0) / e:.3f} |")
    print()
    return out


def fair_census(rundir):
    seeds = sorted(glob.glob(os.path.join(rundir, "F*-census.tsv")))
    if not seeds:
        return
    print("## Fair rows: black runs against the exact law N(T-600-k)2^-(k+2) (a control)\n")
    ratios = {}
    for path in seeds:
        lg = read_log(path.replace("-census.tsv", ".log"))
        N, T = lg["N"], lg["T"]
        for r in read_tsv(path):
            k, c = int(r["length"]), int(r["black_runs"])
            if k > 160:
                continue
            e = N * (T - FIRST - k) * 2.0 ** -(k + 2)
            ratios.setdefault(k, []).append(c / e)
    print("| length | seeds | mean observed/expected | standard error | z |")
    print("|---|---|---|---|---|")
    worst = 0.0
    for k in sorted(ratios):
        if k > 20:
            break
        m, se = mean_se(ratios[k])
        z = (m - 1) / se if se and se == se and se > 0 else float("nan")
        if z == z:
            worst = max(worst, abs(z))
        print(f"| {k} | {len(ratios[k])} | {m:.5f} | {se:.5f} | {z:+.2f} |")
    print(f"\nLargest |z| over lengths 1-20: {worst:.2f}\n")


def records(rundir):
    rows = read_tsv(os.path.join(rundir, "S-records.tsv"))
    print("## Records at the centre (each run longer than every earlier run of its colour)\n")
    print("| colour | first tick | length | log2(first tick) - 1 |")
    print("|---|---|---|---|")
    for r in rows:
        a, L = int(r["start"]), int(r["length"])
        if L < 8:
            continue
        ref = math.log2(a) - 1 if a > 0 else float("nan")
        print(f"| {r['colour']} | {a:,} | {L} | {ref:.1f} |")
    print()
    blk = [r for r in rows if r["colour"] == "black"]
    return int(blk[-1]["start"]), int(blk[-1]["length"])


def band_of(L):
    for lo, hi in BANDS:
        if lo <= L <= hi:
            return (lo, hi)
    return None


def singleton_metrics(rundir):
    rows = read_tsv(os.path.join(rundir, "S-centre-runs.tsv"))
    res = {}
    for b in BANDS:
        rs = [r for r in rows if band_of(int(r["length"])) == b]
        L = [int(r["length"]) for r in rs]
        birth = [int(r["birth_delay"]) for r in rs]
        t0 = [int(r["ticks_0"]) for r in rs]
        t2 = [int(r["ticks_2"]) for r in rs]
        t4 = [int(r["ticks_4"]) for r in rs]
        tt = [a + c + d for a, c, d in zip(t0, t2, t4)]
        adv = [int(r["black_end_advance"]) for r in rs]
        launch = [int(r["launch_bit_plus1"]) for r in rs]
        res[b] = {
            "runs": len(rs),
            "birth/L": mean_se([s / l for s, l in zip(birth, L)]),
            "lock share": ratio_se(t4, tt),
            "two share": ratio_se(t2, tt),
            "launch share": mean_se(launch),
            "end speed": ratio_se(adv, tt),
        }
    return res


def agg_metrics(rows, launch=True):
    """Metrics from stripes.cpp's per-length aggregates (one fair seed, or the single cell's band,
    for which stripes.cpp does not record the launch bit)."""
    res = {}
    for b in BANDS:
        rs = [r for r in rows if band_of(int(r["length"])) == b]
        n = sum(int(r["runs"]) for r in rs)
        if n == 0:
            res[b] = None
            continue
        bl = sum(int(r["sum_birth"]) / int(r["length"]) for r in rs) / n
        t0 = sum(int(r["ticks_0"]) for r in rs)
        t2 = sum(int(r["ticks_2"]) for r in rs)
        t4 = sum(int(r["ticks_4"]) for r in rs)
        adv = sum(int(r["sum_adv"]) for r in rs)
        tt = t0 + t2 + t4
        res[b] = {"runs": n, "birth/L": bl, "lock share": t4 / tt, "two share": t2 / tt,
                  "launch share": sum(int(r["launch1"]) for r in rs) / n if launch else float("nan"),
                  "end speed": adv / tt}
    return res


def lineage(rundir):
    print("## Stripe lineages: the single cell's centre against fair rows\n")
    S = singleton_metrics(rundir)
    seeds = sorted(glob.glob(os.path.join(rundir, "F*-lineage.tsv")))
    F = [agg_metrics(read_tsv(p)) for p in seeds]
    band_rows = [r for r in read_tsv(os.path.join(rundir, "S-lineage.tsv")) if r["sample"] == "band"]
    B = agg_metrics(band_rows, launch=False)
    allpass = True
    tested = 0
    print("| lengths | quantity | centre runs | single cell, centre | fair rows (seeds) | z | single cell, columns -64..64 |")
    print("|---|---|---|---|---|---|---|")
    for b in BANDS:
        lab = f"{b[0]}-{b[1]}" if b[1] < 160 else f"{b[0]}+"
        for q in ["birth/L", "lock share", "two share", "launch share", "end speed"]:
            m, se = S[b][q]
            fv = [f[b][q] for f in F if f[b] is not None]
            fm, fse = mean_se(fv)
            z = (m - fm) / math.sqrt(se ** 2 + fse ** 2) if fv and se == se and fse == fse else float("nan")
            reg = q in METRICS and S[b]["runs"] >= 30
            if reg:
                tested += 1
                allpass &= z == z and abs(z) <= 3
            bv = B[b][q] if B[b] else float("nan")
            star = " (registered)" if reg else ""
            print(f"| {lab} | {q}{star} | {S[b]['runs']} | {m:.4f} ± {se:.4f} | {fm:.4f} ± {fse:.4f} ({len(fv)}) | "
                  f"{z:+.2f} | {bv:.4f} |")
    print(f"\nRegistered comparisons: {tested}; all |z| <= 3: {'yes' if allpass else 'NO'}\n")
    fair_runs = sum(f[b]["runs"] for f in F for b in BANDS if f[b])
    band_runs = sum(B[b]["runs"] for b in BANDS if B[b])
    print(f"Fair runs analysed: {fair_runs:,}; single-cell band runs analysed: {band_runs:,}\n")
    return allpass


# ---------- figures ----------
SURFACE, INK, INK2 = "#fcfcfb", "#0b0b0b", "#52514e"
BLUE, ORANGE = "#2a78d6", "#eb6834"


def blocks_back(grid, a, L, r0, off):
    """Rows and extents of the stripe lineage of the run starting at tick a (as stripes.cpp)."""
    def cellv(t, p):
        return grid[t - r0][p + off]

    def block(t, p):
        lo = hi = p
        while lo - 1 + off >= 0 and cellv(t, lo - 1) != cellv(t, lo):
            lo -= 1
        while hi + 1 + off < len(grid[0]) and cellv(t, hi + 1) != cellv(t, hi):
            hi += 1
        return lo, hi

    l0 = -(L - 1)
    ext = {}
    lo, hi = block(a, l0)
    assert lo == l0 and hi >= 0, "control: the run's first row must carry the full suffix"
    ext[a] = (lo, hi)
    s = 0
    while a - s - 1 >= r0:
        lo2, hi2 = block(a - s - 1, l0 - s - 1)
        if lo2 != l0 - s - 1 or hi2 < lo2 + 1:
            break
        ext[a - s - 1] = (lo2, hi2)
        s += 1
    for u in range(1, L):                    # the guaranteed part while the centre stays black
        lo, hi = block(a + u, l0 + u)
        ext[a + u] = (lo, hi)
    return ext, s


def figures(rundir, figdir, census, rec):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import numpy as np
    from matplotlib.colors import ListedColormap
    plt.rcParams.update({"svg.hashsalt": "k139", "font.size": 10, "axes.edgecolor": INK2,
                         "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2,
                         "figure.facecolor": SURFACE, "axes.facecolor": SURFACE})
    os.makedirs(figdir, exist_ok=True)

    # census: observed run counts against R 2^-k, one series per colour
    fig, ax = plt.subplots(figsize=(7.6, 4.4))
    R = census["black"][1]
    kmax = max(max(census["black"][0]), max(census["white"][0]))
    kk = np.arange(1, kmax + 2)
    ax.plot(kk, R * 2.0 ** -kk, color=INK2, lw=1, alpha=0.6, label=f"coin-toss law R·2^-k, R = {R:,}")
    for col, colr, face in (("black", BLUE, BLUE), ("white", ORANGE, "none")):
        counts = census[col][0]
        ks = sorted(counts)
        ax.plot(ks, [counts[k] for k in ks], "o", ms=6, color=colr, mfc=face, mew=1.4,
                label=f"{col} runs (p = {census[col][2]:.2f}, chi-square)")
        ax.annotate(f"longest {col}: {ks[-1]}", (ks[-1], counts[ks[-1]]), xytext=(0, 9),
                    textcoords="offset points", color=INK2, ha="center", fontsize=8)
    ax.set_yscale("log")
    ax.set_xlabel("run length at the centre (ticks)")
    ax.set_ylabel("number of maximal runs")
    ax.grid(True, which="major", color="#e4e3df", lw=0.6)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    ax.legend(frameon=False, loc="upper right")
    ax.set_title("The single cell's centre column: runs of each length, with the coin-toss law",
                 loc="left", color=INK, fontsize=11)
    fig.text(0.01, 0.01, "stripes.cpp singleton, then analyse.py (alternating-suffix/)", color=INK2,
             fontsize=7)
    fig.tight_layout(rect=(0, 0.03, 1, 1))
    fig.savefig(os.path.join(figdir, "census.svg"), metadata={"Date": None})
    plt.close(fig)

    # the record black run and the stripe that makes it
    a, L = rec
    path = os.path.join(rundir, f"S-record-{L}.txt")
    lines = open(path).read().split("\n")
    m = re.match(r"# rows (\d+)\.\.(\d+), columns (-?\d+)\.\.(-?\d+)", lines[0])
    r0, r1, c0 = int(m.group(1)), int(m.group(2)), int(m.group(3))
    grid = [[1 if ch == "#" else 0 for ch in ln] for ln in lines[1:1 + r1 - r0 + 1]]
    off = -c0
    ext, sstar = blocks_back(grid, a, L, r0, off)
    top, bot = max(r0, a - sstar - 4), min(r1, a + L + 1)
    lft = -(L - 1) - sstar - 6
    rgt = max(h for (_, h) in ext.values()) + 6
    img = np.zeros((bot - top + 1, rgt - lft + 1), dtype=int)
    for t in range(top, bot + 1):
        for p in range(lft, rgt + 1):
            v = grid[t - r0][p + off]
            inside = t in ext and ext[t][0] <= p <= ext[t][1]
            img[t - top, p - lft] = v + (2 if inside else 0)
    cmap = ListedColormap(["#f0efec", "#3a3a37", "#cde2fb", "#184f95"])
    w = max(7.6, (rgt - lft + 1) * 0.11 + 1.6)
    h = (bot - top + 1) * 0.11 + 1.8
    fig, ax = plt.subplots(figsize=(w, h))
    ax.imshow(img, cmap=cmap, vmin=0, vmax=3, interpolation="nearest",
              extent=(lft - 0.5, rgt + 0.5, bot + 0.5, top - 0.5), aspect="equal")
    ax.axvline(-0.5, color=ORANGE, lw=0.8)
    ax.axvline(0.5, color=ORANGE, lw=0.8)
    ax.axhline(a - 0.5, color=INK2, lw=0.6, ls=(0, (2, 2)))
    ax.ticklabel_format(useOffset=False, style="plain")
    ax.set_xlabel("column (0 is the centre)")
    ax.set_ylabel("tick")
    ax.set_title(f"The longest black run at the centre: {L} ticks from tick {a:,}\n"
                 f"Blue: the stripe that carries it, traced back {sstar} ticks to its birth",
                 loc="left", color=INK, fontsize=10)
    fig.text(0.01, 0.005, f"stripes.cpp singleton (S-record-{L}.txt), then analyse.py. Dark cells are black.\n"
             "Orange lines bound column 0; the dashed line is the run's first tick.",
             color=INK2, fontsize=7)
    fig.tight_layout(rect=(0, 0.05, 1, 1))
    fig.savefig(os.path.join(figdir, "record-stripe.svg"), metadata={"Date": None})
    plt.close(fig)
    print(f"Figures written: census.svg, record-stripe.svg (record run lineage {sstar} ticks)\n")


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(1)
    rundir = sys.argv[1]
    ok = controls(rundir)
    census = singleton_census(rundir)
    fair_census(rundir)
    rec = records(rundir)
    passed = lineage(rundir)
    if len(sys.argv) > 2:
        figures(rundir, sys.argv[2], census, rec)
    print(f"Summary: controls {'pass' if ok else 'FAIL'}; registered lineage comparisons "
          f"{'pass' if passed else 'FAIL'}")


if __name__ == "__main__":
    main()
